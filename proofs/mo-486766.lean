import OMAStatements.S_mo_486766
open Finset renaming mem_insert_of_mem → 𝒜,mem_insert_self → 𝒞,mem_singleton_self → 𝒢,coe_singleton → 𝒩,coe_insert → 𝒪,mem_union_left → 𝒬,mem_image → 𝒯,mem_union_right → 𝒱,mem_univ → 𝒷,univ → 𝒽,coe_union → 𝒿,mem_filter → 𝓂,mem_toList → 𝓊,mem_insert → 𝓔,mem_erase → 𝓗,subset_union_right → 𝓠,subset_union_left → 𝓢,mem_union → 𝔀,induction → 𝔁,disjoint_filter → 𝔂,coe_erase → 𝔃,card_union_of_disjoint → 𝔄,card_fin → 𝔅,card_erase_of_mem → 𝔇
open Function renaming comp_apply → 𝒴,Bijective → 𝓨,bijective_iff_has_inverse → 𝓺
open Int renaming fract → 𝒰,fract_eq_self → 𝒲,fract_add_intCast → 𝒻,fract_eq_iff → 𝓆,fract_one → 𝓌,fract_nonneg → 𝓚,fract_lt_one → 𝓛,fract_zero → 𝓱
open List renaming mem_product → 𝓎,mem_iff_get → 𝓏
open Nat renaming cast_sub → 𝒾,cast_ne_zero → 𝓅,cast_one → 𝓑,mod_eq_of_lt → 𝓙,div_add_mod → 𝓜,mod_lt → 𝓥,cast_zero → 𝓦,floor_le → 𝓩,lt_floor_add_one → 𝓬,cast → 𝓹
open Order renaming succ → 𝒸,le_succ → 𝓀,lt_succ → 𝓃,succ_le_of_lt → 𝓒,le_of_lt_succ → 𝓫,IsSuccLimit → 𝓭,succ_le_succ → 𝔉
open Rat renaming cast_natCast → 𝓯,cast_ofNat → 𝓰,cast_zero → 𝓳,cast_neg → 𝓴,cast_div → 𝓵
open Set renaming mem_insert_iff → 𝒥,mem_singleton_iff → 𝒦,mem_insert → 𝒶,mem_iUnion → 𝒹,mem_union → 𝓇,not_nonempty_iff_eq_empty → 𝓈,mem_sUnion → 𝓉,subset_insert → 𝓋,subset_sUnion_of_mem → 𝓍,mem_univ → 𝓐,union_subset → 𝓘,univ → 𝓣,range → 𝓧
open ZMod renaming val_natCast_of_lt → 𝒳,natCast_zmod_val → 𝒵,val_lt → 𝓁,val_zero → 𝓓,natCast_self → 𝓖,val_add → 𝓲,val_one → 𝔊,intCast_eq_intCast_iff → 𝔍


namespace OMA_mo_486766_Proof

open FirstOrder FirstOrder.Language OMA.S_mo_486766
open scoped Cardinal Ordinal

/-! ### Section 1: Quantifier-free stability of purely unary-function languages -/

/-- Two-color finite Ramsey numbers: any 2-coloring of ordered pairs `i < j` in `Fin (ramsey r s)`
admits either a strictly increasing `true`-clique of size `r` or a `false`-clique of size `s`. -/
def ramsey : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ + 1 => 1
  | _ + 1, 1 => 1
  | r + 2, s + 2 => ramsey (r + 1) (s + 2) + ramsey (r + 2) (s + 1)

lemma ramsey_pos : ∀ r s, 0 < r → 0 < s → 0 < ramsey r s
  | 0, _, hr, _ => absurd hr (by omega)
  | _, 0, _, hs => absurd hs (by omega)
  | 1, _ + 1, _, _ => by simp [ramsey]
  | _ + 2, 1, _, _ => by simp [ramsey]
  | r + 2, s + 2, _, _ => by
    simp only [ramsey]
    have h1 := ramsey_pos (r + 1) (s + 2) (by omega) (by omega)
    omega

lemma exists_mono_clique (r s : ℕ) (c : Fin (ramsey r s) → Fin (ramsey r s) → Bool) :
    (∃ f : Fin r → Fin (ramsey r s), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = true) ∨
    (∃ g : Fin s → Fin (ramsey r s), StrictMono g ∧ ∀ i j, i < j → c (g i) (g j) = false) := by
  induction hn : r + s generalizing r s with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    exact Or.inl ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    match r, s with
    | 0, _ => exact Or.inl ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | _, 0 => exact Or.inr ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | 1, s' + 1 =>
      refine Or.inl ⟨fun _ => ⟨0, by simp [ramsey]⟩, ?_, ?_⟩
      · intro i j hij; omega
      · intro i j hij; omega
    | r' + 2, 1 =>
      refine Or.inr ⟨fun _ => ⟨0, by simp [ramsey]⟩, ?_, ?_⟩
      · intro i j hij; omega
      · intro i j hij; omega
    | r' + 2, s' + 2 =>
      classical
      have hpos : 0 < ramsey (r' + 2) (s' + 2) :=
        ramsey_pos (r' + 2) (s' + 2) (by omega) (by omega)
      let v0 : Fin (ramsey (r' + 2) (s' + 2)) := ⟨0, hpos⟩
      let S_true : Finset (Fin (ramsey (r' + 2) (s' + 2))) :=
        𝒽.filter           fun w => v0 < w ∧ c v0 w = true
      let S_false : Finset (Fin (ramsey (r' + 2) (s' + 2))) :=
        𝒽.filter           fun w => v0 < w ∧ c v0 w = false
      have hcard_sum : S_true.card + S_false.card = ramsey (r' + 2) (s' + 2) - 1 := by
        have hdisj : Disjoint S_true S_false := by
          rw [𝔂                     ]
          intro w _ h1 h2
          rw [h1.2] at h2
          exact Bool.noConfusion h2.2
        rw [← 𝔄                             hdisj]
        have hunion : S_true ∪ S_false = 𝒽.erase           v0 := by
          ext w
          simp only [𝔀               , 𝓂                , 𝒷              , true_and,
            𝓗               , and_true, S_true, S_false]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact ne_of_gt h
          · intro hne
            have hlt : v0 < w := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le w.val)) (Ne.symm hne)
            cases hc : c v0 w
            · exact Or.inr ⟨hlt, rfl⟩
            · exact Or.inl ⟨hlt, rfl⟩
        rw [hunion, 𝔇                        (𝒷               v0), 𝔅              ]
      have hram : ramsey (r' + 2) (s' + 2) =
          ramsey (r' + 1) (s' + 2) + ramsey (r' + 2) (s' + 1) := by
        simp [ramsey]
      have hcase : ramsey (r' + 1) (s' + 2) ≤ S_true.card ∨
          ramsey (r' + 2) (s' + 1) ≤ S_false.card := by
        omega
      rcases hcase with hT | hF
      · let e := S_true.orderEmbOfFin rfl
        let ι : Fin (ramsey (r' + 1) (s' + 2)) → Fin (ramsey (r' + 2) (s' + 2)) :=
          fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hT⟩
        have hι_mono : StrictMono ι := fun i j hij => e.strictMono (Fin.mk_lt_mk.mpr hij)
        have hι_mem : ∀ i, ι i ∈ S_true := fun i => S_true.orderEmbOfFin_mem rfl _
        rcases ih (r' + 1) (s' + 2) (fun i j => c (ι i) (ι j)) (by omega) with
          ⟨f, hf_mono, hf_col⟩ | ⟨g, hg_mono, hg_col⟩
        · refine Or.inl ⟨Fin.cons v0 (ι ∘ f), ?_, ?_⟩
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
              simp only [Fin.cons_zero, Fin.cons_succ, 𝒴                  ]
              exact (𝓂.mp                 (hι_mem (f j'))).2.1
            · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun j' hij => ?_) j
              simp only [Fin.cons_succ, 𝒴                  ]
              exact hι_mono (hf_mono (Fin.succ_lt_succ_iff.mp hij))
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
              simp only [Fin.cons_zero, Fin.cons_succ, 𝒴                  ]
              exact (𝓂.mp                 (hι_mem (f j'))).2.2
            · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun j' hij => ?_) j
              simp only [Fin.cons_succ, 𝒴                  ]
              exact hf_col i' j' (Fin.succ_lt_succ_iff.mp hij)
        · exact Or.inr ⟨ι ∘ g, hι_mono.comp hg_mono, hg_col⟩
      · let e := S_false.orderEmbOfFin rfl
        let ι : Fin (ramsey (r' + 2) (s' + 1)) → Fin (ramsey (r' + 2) (s' + 2)) :=
          fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hF⟩
        have hι_mono : StrictMono ι := fun i j hij => e.strictMono (Fin.mk_lt_mk.mpr hij)
        have hι_mem : ∀ i, ι i ∈ S_false := fun i => S_false.orderEmbOfFin_mem rfl _
        rcases ih (r' + 2) (s' + 1) (fun i j => c (ι i) (ι j)) (by omega) with
          ⟨f, hf_mono, hf_col⟩ | ⟨g, hg_mono, hg_col⟩
        · exact Or.inl ⟨ι ∘ f, hι_mono.comp hf_mono, hf_col⟩
        · refine Or.inr ⟨Fin.cons v0 (ι ∘ g), ?_, ?_⟩
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
              simp only [Fin.cons_zero, Fin.cons_succ, 𝒴                  ]
              exact (𝓂.mp                 (hι_mem (g j'))).2.1
            · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun j' hij => ?_) j
              simp only [Fin.cons_succ, 𝒴                  ]
              exact hι_mono (hg_mono (Fin.succ_lt_succ_iff.mp hij))
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
              simp only [Fin.cons_zero, Fin.cons_succ, 𝒴                  ]
              exact (𝓂.mp                 (hι_mem (g j'))).2.2
            · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun j' hij => ?_) j
              simp only [Fin.cons_succ, 𝒴                  ]
              exact hg_col i' j' (Fin.succ_lt_succ_iff.mp hij)

lemma isStableFormula_of_rel {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    {m n : ℕ} {φ ψ : L.Formula (Fin m ⊕ Fin n)}
    (h : ∀ (x : Fin m → U) (y : Fin n → U),
      φ.Realize (Sum.elim x y) ↔ ψ.Realize (Sum.elim x y))
    (hψ : IsStableFormula L U ψ) : IsStableFormula L U φ := by
  rcases hψ with ⟨k, hk⟩
  refine ⟨k, fun ⟨a, b, hab⟩ => hk ⟨a, b, fun i j => ?_⟩⟩
  rw [← h, hab]

lemma isStableFormula_not {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)} (hφ : IsStableFormula L U φ) :
    IsStableFormula L U φ.not := by
  rcases hφ with ⟨k, hk⟩
  refine ⟨k + 1, fun ⟨a, b, hab⟩ => hk ⟨fun i => a ⟨k - i.val, by omega⟩,
    fun j => b ⟨k - 1 - j.val, by omega⟩, fun i j => ?_⟩⟩
  have h1 := hab ⟨k - i.val, by omega⟩ ⟨k - 1 - j.val, by omega⟩
  simp only [Formula.realize_not, Fin.mk_le_mk] at h1
  constructor
  · intro hreal
    by_contra hlt
    have : k - i.val ≤ k - 1 - j.val := by omega
    exact (h1.mpr this) hreal
  · intro hle
    by_contra hnot
    have := h1.mp hnot
    omega

lemma isStableFormula_sup {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    {m n : ℕ} {φ₁ φ₂ : L.Formula (Fin m ⊕ Fin n)}
    (h₁ : IsStableFormula L U φ₁) (h₂ : IsStableFormula L U φ₂) :
    IsStableFormula L U (φ₁ ⊔ φ₂) := by
  classical
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨ramsey (2 * k₁) (2 * k₂), fun ⟨a, b, hab⟩ => ?_⟩
  let col : Fin (ramsey (2 * k₁) (2 * k₂)) → Fin (ramsey (2 * k₁) (2 * k₂)) → Bool :=
    fun i j => decide (φ₁.Realize (Sum.elim (a i) (b j)))
  rcases exists_mono_clique (2 * k₁) (2 * k₂) col with
    ⟨f, hf_mono, hf_col⟩ | ⟨g, hg_mono, hg_col⟩
  · refine hk₁ ⟨fun u => a (f ⟨2 * u.val, by omega⟩),
      fun v => b (f ⟨2 * v.val + 1, by omega⟩), fun u v => ?_⟩
    constructor
    · intro hreal
      by_contra hlt
      have hgt : (⟨2 * v.val + 1, by omega⟩ : Fin (2 * k₁)) < ⟨2 * u.val, by omega⟩ := by
        simp only [Fin.mk_lt_mk]; omega
      have hnot : ¬ (f ⟨2 * u.val, by omega⟩ ≤ f ⟨2 * v.val + 1, by omega⟩) :=
        not_le_of_gt (hf_mono hgt)
      have hsup := (hab (f ⟨2 * u.val, by omega⟩) (f ⟨2 * v.val + 1, by omega⟩)).mp
      simp only [Formula.realize_sup] at hsup
      exact hnot (hsup (Or.inl hreal))
    · intro hle
      have hlt : (⟨2 * u.val, by omega⟩ : Fin (2 * k₁)) < ⟨2 * v.val + 1, by omega⟩ := by
        simp only [Fin.mk_lt_mk]; omega
      have hc := hf_col ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩ hlt
      simpa [col] using hc
  · refine hk₂ ⟨fun u => a (g ⟨2 * u.val, by omega⟩),
      fun v => b (g ⟨2 * v.val + 1, by omega⟩), fun u v => ?_⟩
    constructor
    · intro hreal
      by_contra hlt
      have hgt : (⟨2 * v.val + 1, by omega⟩ : Fin (2 * k₂)) < ⟨2 * u.val, by omega⟩ := by
        simp only [Fin.mk_lt_mk]; omega
      have hnot : ¬ (g ⟨2 * u.val, by omega⟩ ≤ g ⟨2 * v.val + 1, by omega⟩) :=
        not_le_of_gt (hg_mono hgt)
      have hsup := (hab (g ⟨2 * u.val, by omega⟩) (g ⟨2 * v.val + 1, by omega⟩)).mp
      simp only [Formula.realize_sup] at hsup
      exact hnot (hsup (Or.inr hreal))
    · intro hle
      have hlt : (⟨2 * u.val, by omega⟩ : Fin (2 * k₂)) < ⟨2 * v.val + 1, by omega⟩ := by
        simp only [Fin.mk_lt_mk]; omega
      have hc := hg_col ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩ hlt
      have hnot1 : ¬ φ₁.Realize (Sum.elim (a (g ⟨2 * u.val, by omega⟩))
          (b (g ⟨2 * v.val + 1, by omega⟩))) := by
        simpa [col] using hc
      have hsup := (hab (g ⟨2 * u.val, by omega⟩) (g ⟨2 * v.val + 1, by omega⟩)).mpr
        (le_of_lt (hg_mono hlt))
      simp only [Formula.realize_sup] at hsup
      exact hsup.resolve_left hnot1

lemma isStableFormula_imp {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    {m n : ℕ} {φ₁ φ₂ : L.Formula (Fin m ⊕ Fin n)}
    (h₁ : IsStableFormula L U φ₁) (h₂ : IsStableFormula L U φ₂) :
    IsStableFormula L U (φ₁.imp φ₂) := by
  refine isStableFormula_of_rel (ψ := φ₁.not ⊔ φ₂) (fun x y => ?_)
    (isStableFormula_sup (isStableFormula_not h₁) h₂)
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, imp_iff_not_or]

lemma isStableFormula_bot {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    {m n : ℕ} : IsStableFormula L U (⊥ : L.Formula (Fin m ⊕ Fin n)) := by
  refine ⟨1, fun ⟨a, b, hab⟩ => ?_⟩
  have h := (hab 0 0).mpr le_rfl
  simp only [Formula.realize_bot] at h

/-- In a purely unary-function language, every term depends on at most one variable. -/
lemma term_realize_unary {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    (hfun : ∀ k, k ≠ 1 → IsEmpty (L.Functions k)) {α : Type*} (t : L.Term α) :
    ∃ (v : α) (f : U → U), ∀ x : α → U, t.realize x = f (x v) := by
  induction t with
  | var a => exact ⟨a, id, fun _ => rfl⟩
  | @func k fn ts ih =>
    by_cases hk : k = 1
    · subst hk
      rcases ih 0 with ⟨v, f, hf⟩
      refine ⟨v, fun u => Structure.funMap fn (fun _ : Fin 1 => f u), fun x => ?_⟩
      simp only [Term.realize]
      congr 1
      ext i
      rw [Fin.eq_zero i, hf x]
    · exact (hfun k hk).elim fn

lemma isQFStable_of_unary {L : FirstOrder.Language.{0, 0}} {U : Type 0} [L.Structure U]
    (hfun : ∀ k, k ≠ 1 → IsEmpty (L.Functions k))
    (hrel : ∀ k, IsEmpty (L.Relations k)) :
    IsQFStable L U := by
  intro m n φ hqf
  induction hqf with
  | falsum => exact isStableFormula_bot
  | @of_isAtomic φ hat =>
    cases hat with
    | equal t₁ t₂ =>
      rcases term_realize_unary (U := U) hfun t₁ with ⟨v₁, f₁, hf₁⟩
      rcases term_realize_unary (U := U) hfun t₂ with ⟨v₂, f₂, hf₂⟩
      refine ⟨2, fun ⟨a, b, hab⟩ => ?_⟩
      have hreal : ∀ i j : Fin 2,
          f₁ (Sum.elim (Sum.elim (a i) (b j)) default v₁) =
          f₂ (Sum.elim (Sum.elim (a i) (b j)) default v₂) ↔ i ≤ j := by
        intro i j
        have h := hab i j
        simp only [Formula.Realize, BoundedFormula.realize_bdEqual, hf₁, hf₂] at h
        exact h
      have h00 := (hreal 0 0).mpr (by decide)
      have h01 := (hreal 0 1).mpr (by decide)
      have h11 := (hreal 1 1).mpr (by decide)
      have h10 : f₁ (Sum.elim (Sum.elim (a 1) (b 0)) default v₁) ≠
          f₂ (Sum.elim (Sum.elim (a 1) (b 0)) default v₂) := by
        intro heq
        have := (hreal 1 0).mp heq
        exact absurd this (by decide)
      rcases v₁ with (i₁ | j₁) | e₁
      · rcases v₂ with (i₂ | j₂) | e₂
        · simp only [Sum.elim_inl] at h11 h10
          exact h10 h11
        · simp only [Sum.elim_inl, Sum.elim_inr] at h00 h01 h11 h10
          exact h10 (h11.trans (h01.symm.trans h00))
        · exact e₂.elim0
      · rcases v₂ with (i₂ | j₂) | e₂
        · simp only [Sum.elim_inl, Sum.elim_inr] at h00 h01 h11 h10
          exact h10 (h00.trans (h01.symm.trans h11))
        · simp only [Sum.elim_inl, Sum.elim_inr] at h00 h10
          exact h10 h00
        · exact e₂.elim0
      · exact e₁.elim0
    | rel R _ => exact (hrel _).elim R
  | imp _ _ ih₁ ih₂ => exact isStableFormula_imp ih₁ ih₂

/-! ### Section 2: Hausdorff/Conway cut-complete special DLO `LStar` -/

/-- The monster saturation cardinal `κ = (2^ℵ₀)^+`. -/
noncomputable def kappa : Cardinal.{0} := 𝒸          (ℶ_ 1)

lemma kappa_isRegular : kappa.IsRegular :=
  Cardinal.isRegular_succ (Cardinal.aleph0_le_beth 1)

lemma aleph0_lt_kappa : ℵ₀ < kappa := by
  calc ℵ₀ = ℶ_ 0 := Cardinal.beth_zero.symm
    _ < ℶ_ 1 := Cardinal.beth_lt_beth.mpr (by norm_num)
    _ < 𝒸          (ℶ_ 1) := 𝓃             (ℶ_ 1)

lemma beth1_lt_kappa : ℶ_ 1 < kappa := 𝓃             (ℶ_ 1)

lemma kappa_le_beth2 : kappa ≤ ℶ_ 2 := by
  have h1 : (2 : Ordinal) = 1 + 1 := by norm_num
  rw [h1, Cardinal.beth_add_one]
  exact 𝓒                   (Cardinal.cantor (ℶ_ 1))

lemma kappa_ord_isSuccLimit : 𝓭                 kappa.ord :=
  Cardinal.isSuccLimit_ord (le_of_lt aleph0_lt_kappa)

/-- The ordinal height `Θ = (ℶ_{κ.ord}).ord` of the Conway binary tree `LStar`. -/
noncomputable def Theta : Ordinal.{0} := (ℶ_ kappa.ord).ord

/-- The index well-order in `Type 0` of order type `Θ`. -/
abbrev TIdx : Type 0 := Theta.ToType

lemma ord_add_lt_kappa_ord {α β : Ordinal.{0}} (hα : α < kappa.ord) (hβ : β < kappa.ord) :
    α + β < kappa.ord := by
  rw [Cardinal.lt_ord, Ordinal.card_add]
  exact Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa)
    (Cardinal.lt_ord.mp hα) (Cardinal.lt_ord.mp hβ)

/-- For `α < κ.ord`, `2 + α < κ.ord`. -/
lemma two_add_lt_kappa_ord {α : Ordinal.{0}} (hα : α < kappa.ord) : 2 + α < kappa.ord := by
  have hω : ω < kappa.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_lt_ord.mpr aleph0_lt_kappa
  exact ord_add_lt_kappa_ord (lt_trans (Ordinal.natCast_lt_omega0 2) hω) hα

lemma beth_two_add_succ_lt : ∀ {α : Ordinal.{0}}, α < kappa.ord →
    𝒸          (ℶ_ (2 + α)) < ℶ_ kappa.ord := by
  intro α hα
  have hlt1 : 2 + α + 1 < kappa.ord :=
    kappa_ord_isSuccLimit.succ_lt (two_add_lt_kappa_ord hα)
  calc 𝒸          (ℶ_ (2 + α))
      ≤ 2 ^ (ℶ_ (2 + α)) := 𝓒                   (Cardinal.cantor _)
    _ = ℶ_ (2 + α + 1) := (Cardinal.beth_add_one _).symm
    _ < ℶ_ kappa.ord := Cardinal.beth_lt_beth.mpr hlt1

/-- The ordinal cutoff `(succ (ℶ_{2 + α})).ord` inside `TIdx` for `α < κ.ord`. -/
noncomputable def levelBound (α : Ordinal.{0}) (hα : α < kappa.ord) : TIdx :=
  Ordinal.ToType.mk ⟨(𝒸          (ℶ_ (2 + α))).ord,
    Cardinal.ord_lt_ord.mpr (beth_two_add_succ_lt hα)⟩

/-- Helper relating `Ordinal.typein` on `TIdx` and `Ordinal.ToType.mk`. -/
lemma typein_toType_mk (o : Ordinal.{0}) (ho : o < Theta) :
    Ordinal.typein (α := TIdx) (· < ·) (Ordinal.ToType.mk ⟨o, ho⟩) = o := by
  change Ordinal.typein (α := TIdx) (· < ·) (Ordinal.enum (α := TIdx) (· < ·) ⟨o, _⟩) = o
  exact Ordinal.typein_enum (· < ·) _

lemma toType_mk_typein (x : TIdx) :
    Ordinal.ToType.mk ⟨Ordinal.typein (α := TIdx) (· < ·) x, Ordinal.typein_lt_self x⟩ = x := by
  change Ordinal.enum (α := TIdx) (· < ·) ⟨Ordinal.typein (α := TIdx) (· < ·) x, _⟩ = x
  exact Ordinal.enum_typein (· < ·) x

lemma lt_levelBound_iff {α : Ordinal.{0}} (hα : α < kappa.ord) (x : TIdx) :
    x < levelBound α hα ↔
      Ordinal.typein (α := TIdx) (· < ·) x < (𝒸          (ℶ_ (2 + α))).ord := by
  have hx := toType_mk_typein x
  constructor
  · intro h
    rw [← hx, levelBound] at h
    exact Subtype.mk_lt_mk.mp ((Ordinal.ToType.mk (o := Theta)).lt_iff_lt.mp h)
  · intro h
    rw [← hx, levelBound]
    exact (Ordinal.ToType.mk (o := Theta)).lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr h)

/-- Elements of `LStar` are binary sequences of length `< Θ` (Conway sign expansions). -/
structure LStar : Type 0 where
  len : TIdx
  bits : {ξ : TIdx // ξ < len} → Bool

/-- Ternary encoding of `LStar` elements into `TIdx → Fin 3`:
`false ↦ 0`, `none (past length) ↦ 1`, `true ↦ 2`. -/
noncomputable def lstarVal (u : LStar) (ξ : TIdx) : Fin 3 :=
  if h : ξ < u.len then if u.bits ⟨ξ, h⟩ then 2 else 0 else 1

lemma lstarVal_eq_one_iff (u : LStar) (ξ : TIdx) : lstarVal u ξ = 1 ↔ ¬ ξ < u.len := by
  unfold lstarVal
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma lstarVal_injective : Function.Injective lstarVal := by
  intro u v huv
  have hlen : u.len = v.len := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : lstarVal u u.len = 1 := (lstarVal_eq_one_iff u u.len).mpr (lt_irrefl _)
      have h2 : lstarVal v u.len ≠ 1 := fun h => ((lstarVal_eq_one_iff v u.len).mp h) hlt
      exact h2 (by rw [← huv]; exact h1)
    · have h1 : lstarVal v v.len = 1 := (lstarVal_eq_one_iff v v.len).mpr (lt_irrefl _)
      have h2 : lstarVal u v.len ≠ 1 := fun h => ((lstarVal_eq_one_iff u v.len).mp h) hgt
      exact h2 (by rw [huv]; exact h1)
  cases u with | mk γ₁ f₁ =>
  cases v with | mk γ₂ f₂ =>
  dsimp at hlen
  subst hlen
  congr 1
  funext ⟨ξ, hξ⟩
  have h := congr_fun huv ξ
  simp only [lstarVal, hξ, ↓reduceDIte] at h
  cases hf1 : f₁ ⟨ξ, hξ⟩ <;> cases hf2 : f₂ ⟨ξ, hξ⟩ <;> simp_all

/-- Conway lexicographic strict order on `LStar`. -/
def lstarLT (u v : LStar) : Prop :=
  ∃ ξ : TIdx, (∀ η < ξ, lstarVal u η = lstarVal v η) ∧ lstarVal u ξ < lstarVal v ξ

lemma lstarLT_irrefl (u : LStar) : ¬ lstarLT u u := by
  rintro ⟨ξ, _, hlt⟩; exact lt_irrefl _ hlt

lemma lstarLT_trans {u v w : LStar} (huv : lstarLT u v) (hvw : lstarLT v w) : lstarLT u w := by
  rcases huv with ⟨ξ₁, h₁, hlt₁⟩
  rcases hvw with ⟨ξ₂, h₂, hlt₂⟩
  rcases lt_trichotomy ξ₁ ξ₂ with h | rfl | h
  · refine ⟨ξ₁, fun η hη => (h₁ η hη).trans (h₂ η (lt_trans hη h)), ?_⟩
    rwa [← h₂ ξ₁ h]
  · refine ⟨ξ₁, fun η hη => (h₁ η hη).trans (h₂ η hη), lt_trans hlt₁ hlt₂⟩
  · refine ⟨ξ₂, fun η hη => (h₁ η (lt_trans hη h)).trans (h₂ η hη), ?_⟩
    rwa [h₁ ξ₂ h]

lemma lstarLT_trichotomy (u v : LStar) : lstarLT u v ∨ u = v ∨ lstarLT v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · let Dset : Set TIdx := {ξ | lstarVal u ξ ≠ lstarVal v ξ}
    have hne : Dset.Nonempty := by
      by_contra hall
      rw [𝓈                            ] at hall
      apply heq
      apply lstarVal_injective
      funext ξ
      by_contra hdiff
      have : ξ ∈ Dset := hdiff
      rw [hall] at this
      exact this
    let ξ := wellFounded_lt.min Dset hne
    have hξ_ne : lstarVal u ξ ≠ lstarVal v ξ := wellFounded_lt.min_mem Dset hne
    have hprev : ∀ η < ξ, lstarVal u η = lstarVal v η := by
      intro η hη
      by_contra h
      exact wellFounded_lt.not_lt_min Dset h hη
    rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
    · exact Or.inl ⟨ξ, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨ξ, fun η hη => (hprev η hη).symm, hgt⟩)

noncomputable instance : LinearOrder LStar := by
  classical
  exact
    { le := fun u v => lstarLT u v ∨ u = v
      lt := lstarLT
      le_refl := fun _ => Or.inr rfl
      le_trans := fun _ _ _ h1 h2 => by
        rcases h1 with h1 | rfl
        · rcases h2 with h2 | rfl
          · exact Or.inl (lstarLT_trans h1 h2)
          · exact Or.inl h1
        · exact h2
      lt_iff_le_not_ge := fun u v => by
        constructor
        · intro h
          refine ⟨Or.inl h, ?_⟩
          rintro (h' | rfl)
          · exact lstarLT_irrefl u (lstarLT_trans h h')
          · exact lstarLT_irrefl v h
        · rintro ⟨h | rfl, hnot⟩
          · exact h
          · exact absurd (Or.inr rfl) hnot
      le_antisymm := fun u v h1 h2 => by
        rcases h1 with h1 | rfl
        · rcases h2 with h2 | rfl
          · exact absurd (lstarLT_trans h1 h2) (lstarLT_irrefl u)
          · rfl
        · rfl
      le_total := fun u v => by
        rcases lstarLT_trichotomy u v with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
      toDecidableLE := Classical.decRel _ }

lemma lstar_lt_iff (u v : LStar) : u < v ↔ lstarLT u v := Iff.rfl

/-- Level `α` of the specializing chain for `LStar`. -/
def LLevel (α : Ordinal.{0}) (hα : α < kappa.ord) : Set LStar :=
  {u : LStar | u.len < levelBound α hα}

/-- Cut-completeness of `LLevel α`: any two subsets `X < Y` of `LLevel α` of cardinality
`≤ ℶ_{2 + α}` are separated by an element of `LLevel α`. -/
lemma llevel_cut_complete {α : Ordinal.{0}} (hα : α < kappa.ord)
    (X Y : Set LStar)
    (hXsub : X ⊆ LLevel α hα) (hYsub : Y ⊆ LLevel α hα)
    (hXcard : #X ≤ ℶ_ (2 + α)) (hYcard : #Y ≤ ℶ_ (2 + α))
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) :
    ∃ z ∈ LLevel α hα, (∀ x ∈ X, x < z) ∧ (∀ y ∈ Y, z < y) := by
  classical
  -- Step 1: Bound the lengths of all elements of X ∪ Y strictly below levelBound α hα
  let c : Cardinal.{0} := 𝒸          (ℶ_ (2 + α))
  have hc_reg : c.IsRegular := Cardinal.isRegular_succ (Cardinal.aleph0_le_beth _)
  have hc_ord_lt : c.ord < Theta := Cardinal.ord_lt_ord.mpr (beth_two_add_succ_lt hα)
  let S : Set LStar := X ∪ Y
  have hScard : #S < c := by
    have hle : #S ≤ #X + #Y := Cardinal.mk_union_le X Y
    have hsum : #X + #Y ≤ ℶ_ (2 + α) := by
      calc #X + #Y ≤ ℶ_ (2 + α) + ℶ_ (2 + α) := add_le_add hXcard hYcard
        _ = ℶ_ (2 + α) := Cardinal.add_eq_self (Cardinal.aleph0_le_beth _)
    exact lt_of_le_of_lt (le_trans hle hsum) (𝓃             _)
  let lenOrd : S → Ordinal.{0} := fun s => Ordinal.typein (α := TIdx) (· < ·) s.1.len
  have hlen_lt : ∀ s : S, lenOrd s < c.ord := by
    intro s
    have hs : s.1 ∈ LLevel α hα := by
      rcases s.2 with hx | hy
      · exact hXsub hx
      · exact hYsub hy
    exact (lt_levelBound_iff hα s.1.len).mp hs
  have hsup_lt : (⨆ s : S, lenOrd s + 1) < c.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by rw [hc_reg.cof_ord]; exact hScard) hlen_lt
  let γ0_ord : Ordinal.{0} := ⨆ s : S, lenOrd s + 1
  have hγ0_succ_lt : γ0_ord + 1 < c.ord :=
    (Cardinal.isSuccLimit_ord (le_trans (Cardinal.aleph0_le_beth _) (𝓀             _))).succ_lt
      hsup_lt
  let γ0 : TIdx := Ordinal.ToType.mk ⟨γ0_ord, lt_trans hsup_lt hc_ord_lt⟩
  let γ1 : TIdx := Ordinal.ToType.mk ⟨γ0_ord + 1, lt_trans hγ0_succ_lt hc_ord_lt⟩
  have hγ1_lt_bound : γ1 < levelBound α hα := by
    rw [lt_levelBound_iff, typein_toType_mk]
    exact hγ0_succ_lt
  have hlen_lt_γ0 : ∀ u ∈ S, u.len < γ0 := by
    intro u hu
    have hle : lenOrd ⟨u, hu⟩ + 1 ≤ γ0_ord :=
      Ordinal.le_iSup (fun s : S => lenOrd s + 1) ⟨u, hu⟩
    have hlt : lenOrd ⟨u, hu⟩ < γ0_ord := lt_of_lt_of_le (𝓃             _) hle
    rw [← toType_mk_typein u.len]
    exact (Ordinal.ToType.mk (o := Theta)).strictMono (Subtype.mk_lt_mk.mpr hlt)
  -- Step 2: Construct the Conway ternary sequence h : TIdx → Fin 3 by transfinite recursion
  let stepF : ∀ ξ : TIdx, (∀ η : TIdx, η < ξ → Fin 3) → Fin 3 := fun ξ rec =>
    if ∃ η : TIdx, ∃ hη : η < ξ, rec η hη = 1 then 1
    else if ∃ x ∈ X, (∀ η : TIdx, ∀ hη : η < ξ, lstarVal x η = rec η hη) ∧ 1 ≤ lstarVal x ξ then 2
    else if ∃ y ∈ Y, (∀ η : TIdx, ∀ hη : η < ξ, lstarVal y η = rec η hη) ∧ lstarVal y ξ ≤ 1 then 0
    else 1
  let h : TIdx → Fin 3 := wellFounded_lt.fix stepF
  have h_eq : ∀ ξ : TIdx, h ξ =
      if ∃ η : TIdx, η < ξ ∧ h η = 1 then 1
      else if ∃ x ∈ X, (∀ η < ξ, lstarVal x η = h η) ∧ 1 ≤ lstarVal x ξ then 2
      else if ∃ y ∈ Y, (∀ η < ξ, lstarVal y η = h η) ∧ lstarVal y ξ ≤ 1 then 0
      else 1 := by
    intro ξ
    change wellFounded_lt.fix stepF ξ = _
    rw [WellFounded.fix_eq]
    dsimp only [stepF]
    simp only [exists_prop]
    rfl
  -- Helper: no element of X and element of Y can agree up to ξ and violate order at ξ
  have hcompat : ∀ ξ, ∀ x ∈ X, ∀ y ∈ Y,
      (∀ η < ξ, lstarVal x η = h η) → (∀ η < ξ, lstarVal y η = h η) →
      lstarVal x ξ ≤ lstarVal y ξ ∧ (lstarVal x ξ = 1 → lstarVal y ξ ≠ 1) := by
    intro ξ x hx y hy hxp hyp
    have hxy : lstarLT x y := (lstar_lt_iff x y).mp (hXY x hx y hy)
    rcases hxy with ⟨δ, hδ_eq, hδ_lt⟩
    have hδ_ge : ξ ≤ δ := by
      by_contra hlt
      push Not at hlt
      have heq := (hxp δ hlt).trans (hyp δ hlt).symm
      exact ne_of_lt hδ_lt heq
    rcases eq_or_lt_of_le hδ_ge with rfl | hlt
    · exact ⟨le_of_lt hδ_lt, fun h1 => ne_of_gt (h1 ▸ hδ_lt)⟩
    · have heq := hδ_eq ξ hlt
      refine ⟨le_of_eq heq, fun h1 => ?_⟩
      exfalso
      have h1x : ¬ ξ < x.len := (lstarVal_eq_one_iff x ξ).mp h1
      have h1y : ¬ ξ < y.len := (lstarVal_eq_one_iff y ξ).mp (heq.symm.trans h1)
      have hδx : lstarVal x δ = 1 := (lstarVal_eq_one_iff x δ).mpr (fun h' => h1x (lt_trans hlt h'))
      have hδy : lstarVal y δ = 1 := (lstarVal_eq_one_iff y δ).mpr (fun h' => h1y (lt_trans hlt h'))
      rw [hδx, hδy] at hδ_lt
      exact lt_irrefl _ hδ_lt
  -- Step 3: Show h γ1 = 1
  have hγ1_eq_one : h γ1 = 1 := by
    rw [h_eq γ1]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      rcases h2 with ⟨x, hx, hxp, _⟩
      have hx_lt : x.len < γ0 := hlen_lt_γ0 x (Or.inl hx)
      have hγ0_lt : γ0 < γ1 :=
        (Ordinal.ToType.mk (o := Theta)).strictMono (Subtype.mk_lt_mk.mpr (𝓃             _))
      have hxγ0 : lstarVal x γ0 = 1 := (lstarVal_eq_one_iff x γ0).mpr (not_lt_of_gt hx_lt)
      have hhγ0 : h γ0 = 1 := (hxp γ0 hγ0_lt).symm.trans hxγ0
      exact h1 ⟨γ0, hγ0_lt, hhγ0⟩
    · exfalso
      rcases h3 with ⟨y, hy, hyp, _⟩
      have hy_lt : y.len < γ0 := hlen_lt_γ0 y (Or.inr hy)
      have hγ0_lt : γ0 < γ1 :=
        (Ordinal.ToType.mk (o := Theta)).strictMono (Subtype.mk_lt_mk.mpr (𝓃             _))
      have hyγ0 : lstarVal y γ0 = 1 := (lstarVal_eq_one_iff y γ0).mpr (not_lt_of_gt hy_lt)
      have hhγ0 : h γ0 = 1 := (hyp γ0 hγ0_lt).symm.trans hyγ0
      exact h1 ⟨γ0, hγ0_lt, hhγ0⟩
    · rfl
  -- Step 4: Let γ_stop be the least ξ with h ξ = 1
  let StopSet : Set TIdx := {ξ | h ξ = 1}
  have hex1 : StopSet.Nonempty := ⟨γ1, hγ1_eq_one⟩
  let γ_stop : TIdx := wellFounded_lt.min StopSet hex1
  have hstop_eq : h γ_stop = 1 := wellFounded_lt.min_mem StopSet hex1
  have hstop_le : γ_stop ≤ γ1 :=
    not_lt.mp (wellFounded_lt.not_lt_min StopSet hγ1_eq_one)
  have hbefore_ne_one : ∀ ξ < γ_stop, h ξ ≠ 1 :=
    fun ξ hξ heq => wellFounded_lt.not_lt_min StopSet heq hξ
  have hafter_eq_one : ∀ ξ, γ_stop ≤ ξ → h ξ = 1 := by
    intro ξ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hstop_eq
    · rw [h_eq ξ]
      have hex : ∃ η : TIdx, η < ξ ∧ h η = 1 := ⟨γ_stop, hlt, hstop_eq⟩
      simp [hex]
  -- Define z : LStar
  let z : LStar := ⟨γ_stop, fun ⟨ξ, _⟩ => decide (h ξ = 2)⟩
  have hz_mem : z ∈ LLevel α hα := lt_of_le_of_lt hstop_le hγ1_lt_bound
  have hz_val : ∀ ξ : TIdx, lstarVal z ξ = h ξ := by
    intro ξ
    by_cases hlt : ξ < γ_stop
    · have hne1 := hbefore_ne_one ξ hlt
      simp only [lstarVal, z, hlt, ↓reduceDIte]
      have hfin : h ξ = 0 ∨ h ξ = 1 ∨ h ξ = 2 := by omega
      rcases hfin with h0 | h1 | h2
      · simp [h0]
      · exact absurd h1 hne1
      · simp [h2]
    · simp only [lstarVal, z, hlt, ↓reduceDIte]
      exact (hafter_eq_one ξ (not_lt.mp hlt)).symm
  refine ⟨z, hz_mem, ?_, ?_⟩
  · -- Prove ∀ x ∈ X, x < z
    intro x hx
    rw [lstar_lt_iff]
    let DiffX : Set TIdx := {ξ | lstarVal x ξ ≠ h ξ}
    have hne : DiffX.Nonempty := by
      by_contra hall
      rw [𝓈                            ] at hall
      have h_all : ∀ ξ, lstarVal x ξ = h ξ := fun ξ => by
        by_contra hd; have : ξ ∈ DiffX := hd; rw [hall] at this; exact this
      have hstop_x : lstarVal x γ_stop = 1 := (h_all γ_stop).trans hstop_eq
      have hstep := h_eq γ_stop
      rw [hstop_eq] at hstep
      have hno1 : ¬ ∃ η : TIdx, η < γ_stop ∧ h η = 1 := by
        rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η hη heq
      have hexX : ∃ x' ∈ X, (∀ η < γ_stop, lstarVal x' η = h η) ∧ 1 ≤ lstarVal x' γ_stop :=
        ⟨x, hx, fun η _ => h_all η, le_of_eq hstop_x.symm⟩
      simp only [hno1, ↓reduceIte, hexX] at hstep
      exact absurd hstep (by decide)
    let ξ := wellFounded_lt.min DiffX hne
    have hξ_ne : lstarVal x ξ ≠ h ξ := wellFounded_lt.min_mem DiffX hne
    have hprev : ∀ η < ξ, lstarVal x η = h η := by
      intro η hη
      by_contra h'
      exact wellFounded_lt.not_lt_min DiffX h' hη
    refine ⟨ξ, fun η hη => (hprev η hη).trans (hz_val η).symm, ?_⟩
    rw [hz_val ξ]
    have hξ_le : ξ ≤ γ_stop := by
      by_contra hgt
      push Not at hgt
      have hstop_x : lstarVal x γ_stop = 1 := (hprev γ_stop hgt).trans hstop_eq
      have hno1 : ¬ ∃ η : TIdx, η < γ_stop ∧ h η = 1 := by
        rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η hη heq
      have hexX : ∃ x' ∈ X, (∀ η < γ_stop, lstarVal x' η = h η) ∧ 1 ≤ lstarVal x' γ_stop :=
        ⟨x, hx, fun η hη => hprev η (lt_trans hη hgt), le_of_eq hstop_x.symm⟩
      have hstep := h_eq γ_stop
      rw [hstop_eq] at hstep
      simp only [hno1, ↓reduceIte, hexX] at hstep
      exact absurd hstep (by decide)
    have hno1 : ¬ ∃ η : TIdx, η < ξ ∧ h η = 1 := by
      rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η (lt_of_lt_of_le hη hξ_le) heq
    have hstep := h_eq ξ
    simp only [hno1, ↓reduceIte] at hstep
    by_cases hx1 : 1 ≤ lstarVal x ξ
    · have hexX : ∃ x' ∈ X, (∀ η < ξ, lstarVal x' η = h η) ∧ 1 ≤ lstarVal x' ξ :=
        ⟨x, hx, hprev, hx1⟩
      simp only [hexX, ↓reduceIte] at hstep
      rw [hstep] at hξ_ne ⊢
      omega
    · have hx0 : lstarVal x ξ = 0 := by omega
      rw [hx0] at hξ_ne ⊢
      omega
  · -- Prove ∀ y ∈ Y, z < y
    intro y hy
    rw [lstar_lt_iff]
    let DiffY : Set TIdx := {ξ | h ξ ≠ lstarVal y ξ}
    have hne : DiffY.Nonempty := by
      by_contra hall
      rw [𝓈                            ] at hall
      have h_all : ∀ ξ, h ξ = lstarVal y ξ := fun ξ => by
        by_contra hd; have : ξ ∈ DiffY := hd; rw [hall] at this; exact this
      have hstop_y : lstarVal y γ_stop = 1 := (h_all γ_stop).symm.trans hstop_eq
      have hno1 : ¬ ∃ η : TIdx, η < γ_stop ∧ h η = 1 := by
        rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η hη heq
      have hexY : ∃ y' ∈ Y, (∀ η < γ_stop, lstarVal y' η = h η) ∧ lstarVal y' γ_stop ≤ 1 :=
        ⟨y, hy, fun η _ => (h_all η).symm, le_of_eq hstop_y⟩
      have hstep := h_eq γ_stop
      rw [hstop_eq] at hstep
      simp only [hno1, hexY, ↓reduceIte] at hstep
      split_ifs at hstep <;> exact absurd hstep (by decide)
    let ξ := wellFounded_lt.min DiffY hne
    have hξ_ne : h ξ ≠ lstarVal y ξ := wellFounded_lt.min_mem DiffY hne
    have hprev : ∀ η < ξ, h η = lstarVal y η := by
      intro η hη
      by_contra h'
      exact wellFounded_lt.not_lt_min DiffY h' hη
    refine ⟨ξ, fun η hη => (hz_val η).trans (hprev η hη), ?_⟩
    rw [hz_val ξ]
    have hξ_le : ξ ≤ γ_stop := by
      by_contra hgt
      push Not at hgt
      have hstop_y : lstarVal y γ_stop = 1 := (hprev γ_stop hgt).symm.trans hstop_eq
      have hno1 : ¬ ∃ η : TIdx, η < γ_stop ∧ h η = 1 := by
        rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η hη heq
      have hexY : ∃ y' ∈ Y, (∀ η < γ_stop, lstarVal y' η = h η) ∧ lstarVal y' γ_stop ≤ 1 :=
        ⟨y, hy, fun η hη => (hprev η (lt_trans hη hgt)).symm, le_of_eq hstop_y⟩
      have hstep := h_eq γ_stop
      rw [hstop_eq] at hstep
      simp only [hno1, hexY, ↓reduceIte] at hstep
      split_ifs at hstep <;> exact absurd hstep (by decide)
    have hno1 : ¬ ∃ η : TIdx, η < ξ ∧ h η = 1 := by
      rintro ⟨η, hη, heq⟩; exact hbefore_ne_one η (lt_of_lt_of_le hη hξ_le) heq
    have hstep := h_eq ξ
    simp only [hno1, ↓reduceIte] at hstep
    by_cases hy1 : lstarVal y ξ ≤ 1
    · have hnoX : ¬ ∃ x ∈ X, (∀ η < ξ, lstarVal x η = h η) ∧ 1 ≤ lstarVal x ξ := by
        rintro ⟨x, hx, hxp, hx1⟩
        have ⟨hle, hne1⟩ := hcompat ξ x hx y hy hxp (fun η hη => (hprev η hη).symm)
        have h1 : lstarVal x ξ = 1 := by omega
        have h2 : lstarVal y ξ = 1 := by omega
        exact hne1 h1 h2
      have hexY : ∃ y' ∈ Y, (∀ η < ξ, lstarVal y' η = h η) ∧ lstarVal y' ξ ≤ 1 :=
        ⟨y, hy, fun η hη => (hprev η hη).symm, hy1⟩
      simp only [hnoX, hexY, ↓reduceIte] at hstep
      rw [hstep] at hξ_ne ⊢
      omega
    · have hy2 : lstarVal y ξ = 2 := by omega
      rw [hy2] at hξ_ne ⊢
      omega

lemma llevel_mono {α β : Ordinal.{0}} (hα : α < kappa.ord) (hβ : β < kappa.ord) (hle : α ≤ β) :
    LLevel α hα ⊆ LLevel β hβ := by
  intro u hu
  change u.len < levelBound β hβ
  have hu' : u.len < levelBound α hα := hu
  refine lt_of_lt_of_le hu' ?_
  change Ordinal.ToType.mk ⟨(𝒸          (ℶ_ (2 + α))).ord, _⟩ ≤
    Ordinal.ToType.mk ⟨(𝒸          (ℶ_ (2 + β))).ord, _⟩
  exact (Ordinal.ToType.mk (o := Theta)).monotone
    (Subtype.mk_le_mk.mpr (Cardinal.ord_le_ord.mpr
      (𝔉                  (Cardinal.beth_mono (add_le_add_right hle 2)))))

lemma lstar_exists_level (u : LStar) :
    ∃ (α : Ordinal.{0}) (hα : α < kappa.ord), u ∈ LLevel α hα := by
  have hu_lt : Ordinal.typein (α := TIdx) (· < ·) u.len < (ℶ_ kappa.ord).ord :=
    Ordinal.typein_lt_self u.len
  have hcard_lt : (Ordinal.typein (α := TIdx) (· < ·) u.len).card < ℶ_ kappa.ord :=
    Cardinal.lt_ord.mp hu_lt
  rw [Cardinal.beth_limit kappa_ord_isSuccLimit] at hcard_lt
  have hbdd : BddAbove (𝓧         (fun a : Set.Iio kappa.ord => ℶ_ a.1)) :=
    ⟨ℶ_ kappa.ord, by rintro _ ⟨a, rfl⟩; exact Cardinal.beth_mono (le_of_lt a.2)⟩
  have : Nonempty (Set.Iio kappa.ord) := ⟨⟨0, kappa_isRegular.ord_pos⟩⟩
  rcases (lt_ciSup_iff hbdd).mp hcard_lt with ⟨⟨α, hα⟩, hlt⟩
  have hα' : α < kappa.ord := hα
  refine ⟨α, hα', ?_⟩
  change u.len < levelBound α hα'
  rw [lt_levelBound_iff hα', Cardinal.lt_ord]
  have hle2 : α ≤ 2 + α := calc α = 0 + α := (zero_add α).symm
    _ ≤ 2 + α := add_le_add_left zero_le α
  exact lt_of_lt_of_le hlt (le_trans (Cardinal.beth_mono hle2) (𝓀             _))

lemma mk_Iio_toType_eq (o : Ordinal.{0}) (ho : o < Theta) :
    #(Set.Iio (Ordinal.ToType.mk ⟨o, ho⟩ : TIdx)) = o.card := by
  have he : Set.Iio (Ordinal.ToType.mk ⟨o, ho⟩ : TIdx) ≃ o.ToType :=
    { toFun := fun ⟨x, hx⟩ =>
        Ordinal.ToType.mk ⟨Ordinal.typein (α := TIdx) (· < ·) x, by
          have h2 : Ordinal.typein (α := TIdx) (· < ·) x <
              Ordinal.typein (α := TIdx) (· < ·) (Ordinal.ToType.mk ⟨o, ho⟩) :=
            (Ordinal.typein_lt_typein (· < ·)).mpr hx
          rwa [typein_toType_mk] at h2⟩
      invFun := fun y =>
        ⟨Ordinal.ToType.mk ⟨Ordinal.typein (α := o.ToType) (· < ·) y,
            lt_trans (Ordinal.typein_lt_self y) ho⟩,
          (Ordinal.ToType.mk (o := Theta)).strictMono
            (Subtype.mk_lt_mk.mpr (Ordinal.typein_lt_self y))⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext
        have hlt : Ordinal.typein (α := TIdx) (· < ·) x < o := by
          have h2 : Ordinal.typein (α := TIdx) (· < ·) x <
              Ordinal.typein (α := TIdx) (· < ·) (Ordinal.ToType.mk ⟨o, ho⟩) :=
            (Ordinal.typein_lt_typein (· < ·)).mpr hx
          rwa [typein_toType_mk] at h2
        have h1 : Ordinal.typein (α := o.ToType) (· < ·) (Ordinal.ToType.mk ⟨Ordinal.typein (α := TIdx) (· < ·) x, hlt⟩) =
            Ordinal.typein (α := TIdx) (· < ·) x := by
          change Ordinal.typein (α := o.ToType) (· < ·) (Ordinal.enum (α := o.ToType) (· < ·) ⟨_, _⟩) = _
          exact Ordinal.typein_enum (· < ·) _
        simpa only [h1] using toType_mk_typein x
      right_inv := fun y => by
        have h1 : Ordinal.typein (α := TIdx) (· < ·)
            (Ordinal.ToType.mk ⟨Ordinal.typein (α := o.ToType) (· < ·) y,
              lt_trans (Ordinal.typein_lt_self y) ho⟩) =
            Ordinal.typein (α := o.ToType) (· < ·) y :=
          typein_toType_mk _ _
        change Ordinal.enum (α := o.ToType) (· < ·) ⟨_, _⟩ = y
        simp only [h1]
        exact Ordinal.enum_typein (· < ·) y }
  rw [Cardinal.mk_congr he, Cardinal.mk_toType]

lemma llevel_card_le {α : Ordinal.{0}} (hα : α < kappa.ord) :
    #(LLevel α hα) ≤ ℶ_ (2 + α + 1) := by
  let B := Set.Iio (levelBound α hα)
  have heq : #(LLevel α hα) = #(Σ γ : B, ({ξ : TIdx // ξ < γ.1} → Bool)) := by
    apply Cardinal.mk_congr
    exact
      { toFun := fun ⟨⟨γ, f⟩, hγ⟩ => ⟨⟨γ, hγ⟩, f⟩
        invFun := fun ⟨⟨γ, hγ⟩, f⟩ => ⟨⟨γ, f⟩, hγ⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Cardinal.mk_sigma]
  have hB : #B = 𝒸          (ℶ_ (2 + α)) := by
    have hlt : (𝒸          (ℶ_ (2 + α))).ord < Theta :=
      Cardinal.ord_lt_ord.mpr (beth_two_add_succ_lt hα)
    have hBeq : B = Set.Iio (Ordinal.ToType.mk ⟨(𝒸          (ℶ_ (2 + α))).ord, hlt⟩ : TIdx) := rfl
    rw [hBeq, mk_Iio_toType_eq, Cardinal.card_ord]
  have hterm : ∀ γ : B, #({ξ : TIdx // ξ < γ.1} → Bool) ≤ ℶ_ (2 + α + 1) := by
    intro γ
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id]
    have hbool : #Bool = 2 := by simp
    rw [hbool, Cardinal.beth_add_one]
    apply Cardinal.power_le_power_left (by norm_num)
    have hlt_ord : Ordinal.typein (α := TIdx) (· < ·) γ.1 < (𝒸          (ℶ_ (2 + α))).ord :=
      (lt_levelBound_iff hα γ.1).mp γ.2
    have hcard_eq : #({ξ : TIdx // ξ < γ.1}) = (Ordinal.typein (α := TIdx) (· < ·) γ.1).card := by
      have hset : ({ξ : TIdx // ξ < γ.1}) = Set.Iio γ.1 := rfl
      rw [hset]
      have hmk := toType_mk_typein γ.1
      conv_lhs => rw [← hmk]
      exact mk_Iio_toType_eq _ (Ordinal.typein_lt_self γ.1)
    rw [hcard_eq]
    simpa only [Cardinal.lift_id] using 𝓫                   (Cardinal.lt_ord.mp hlt_ord)
  calc Cardinal.sum (fun γ : B => #({ξ : TIdx // ξ < γ.1} → Bool))
      ≤ Cardinal.sum (fun _ : B => ℶ_ (2 + α + 1)) := Cardinal.sum_le_sum _ _ hterm
    _ = #B * ℶ_ (2 + α + 1) := by simp
    _ = 𝒸          (ℶ_ (2 + α)) * ℶ_ (2 + α + 1) := by rw [hB]
    _ ≤ ℶ_ (2 + α + 1) * ℶ_ (2 + α + 1) := by
        gcongr
        rw [Cardinal.beth_add_one]
        exact 𝓒                   (Cardinal.cantor _)
    _ = ℶ_ (2 + α + 1) := Cardinal.mul_eq_self (Cardinal.aleph0_le_beth _)

/-! #### General back-and-forth extension for `κ`-special linear orders -/

/-- A `κ`-specializing filtration of a linear order `D`: an increasing chain `D_α` (`α < κ.ord`)
covering `D` such that `#(D_α) ≤ ℶ_{2 + α + 1}` and `D_α` realizes all cuts of size `≤ ℶ_{2 + α}`. -/
structure SpecialFiltration (D : Type 0) [LinearOrder D] where
  level : ∀ α : Ordinal.{0}, α < kappa.ord → Set D
  mono : ∀ {α β} (hα : α < kappa.ord) (hβ : β < kappa.ord), α ≤ β → level α hα ⊆ level β hβ
  cover : ∀ d : D, ∃ (α : Ordinal.{0}) (hα : α < kappa.ord), d ∈ level α hα
  card_le : ∀ {α} (hα : α < kappa.ord), #(level α hα) ≤ ℶ_ (2 + α + 1)
  cut_complete : ∀ {α} (hα : α < kappa.ord) (X Y : Set D),
    X ⊆ level α hα → Y ⊆ level α hα →
    #X ≤ ℶ_ (2 + α) → #Y ≤ ℶ_ (2 + α) →
    (∀ x ∈ X, ∀ y ∈ Y, x < y) →
    ∃ z ∈ level α hα, (∀ x ∈ X, x < z) ∧ (∀ y ∈ Y, z < y)

/-- A partial order-isomorphism on `D`, represented by its graph `R ⊆ D × D`. -/
def IsPartialOrderIso {D : Type 0} [LinearOrder D] (R : Set (D × D)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, (p.1 < q.1 ↔ p.2 < q.2) ∧ (p.1 = q.1 ↔ p.2 = q.2)

/-- Single-stage Zorn extension: extend a partial order-iso `R` inside `D_{α+1}` to include
all of `S ⊆ D_{α+1}` (with `#S ≤ ℶ_{2 + α + 1}` and `#dom(R) ≤ ℶ_{2 + α + 1}`) in its domain. -/
lemma special_extend_dom {D : Type 0} [LinearOrder D] (F : SpecialFiltration D)
    {α : Ordinal.{0}} (hα : α < kappa.ord)
    (R : Set (D × D)) (hR : IsPartialOrderIso R)
    (hRran : Prod.snd '' R ⊆ F.level (α + 1) (kappa_ord_isSuccLimit.succ_lt hα))
    (hRcard : #(Prod.fst '' R) ≤ ℶ_ (2 + α + 1))
    (S : Set D)
    (hScard : #S ≤ ℶ_ (2 + α + 1)) :
    ∃ R' : Set (D × D), R ⊆ R' ∧ IsPartialOrderIso R' ∧
      S ⊆ Prod.fst '' R' ∧
      Prod.fst '' R' ⊆ Prod.fst '' R ∪ S ∧
      Prod.snd '' R' ⊆ F.level (α + 1) (kappa_ord_isSuccLimit.succ_lt hα) := by
  classical
  have hα1 : α + 1 < kappa.ord := kappa_ord_isSuccLimit.succ_lt hα
  let DomBound : Set D := Prod.fst '' R ∪ S
  let Good : Set (Set (D × D)) :=
    {Q | R ⊆ Q ∧ IsPartialOrderIso Q ∧ Prod.fst '' Q ⊆ DomBound ∧
      Prod.snd '' Q ⊆ F.level (α + 1) hα1}
  have hR_good : R ∈ Good := ⟨Set.Subset.rfl, hR, Set.subset_union_left, hRran⟩
  have hchain : ∀ c ⊆ Good, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Good, ∀ Q ∈ c, Q ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun Q hQ => 𝓍                        hQ⟩
    · rcases hne with ⟨Q, hQ⟩
      exact (hc hQ).1.trans (𝓍                        hQ)
    · intro p hp q hq
      rcases 𝓉.mp              hp with ⟨Q₁, hQ₁, hp₁⟩
      rcases 𝓉.mp              hq with ⟨Q₂, hQ₂, hq₂⟩
      rcases hch.total hQ₁ hQ₂ with h12 | h21
      · exact (hc hQ₂).2.1 p (h12 hp₁) q hq₂
      · exact (hc hQ₁).2.1 p hp₁ q (h21 hq₂)
    · rintro x ⟨p, hp, rfl⟩
      rcases 𝓉.mp              hp with ⟨Q, hQ, hpQ⟩
      exact (hc hQ).2.2.1 ⟨p, hpQ, rfl⟩
    · rintro y ⟨p, hp, rfl⟩
      rcases 𝓉.mp              hp with ⟨Q, hQ, hpQ⟩
      exact (hc hQ).2.2.2 ⟨p, hpQ, rfl⟩
  obtain ⟨M, hMR, hM_max⟩ := zorn_subset_nonempty Good hchain R hR_good
  have hM_good : M ∈ Good := hM_max.prop
  refine ⟨M, hMR, hM_good.2.1, ?_, hM_good.2.2.1, hM_good.2.2.2⟩
  intro x hx
  by_contra hxnot
  let X : Set D := {y | ∃ p ∈ M, p.1 < x ∧ p.2 = y}
  let Y : Set D := {y | ∃ p ∈ M, x < p.1 ∧ p.2 = y}
  have hXsub : X ⊆ F.level (α + 1) hα1 := by
    rintro y ⟨p, hp, _, rfl⟩; exact hM_good.2.2.2 ⟨p, hp, rfl⟩
  have hYsub : Y ⊆ F.level (α + 1) hα1 := by
    rintro y ⟨p, hp, _, rfl⟩; exact hM_good.2.2.2 ⟨p, hp, rfl⟩
  have hDomCard : #DomBound ≤ ℶ_ (2 + α + 1) := by
    calc #DomBound ≤ #(Prod.fst '' R) + #S := Cardinal.mk_union_le _ _
      _ ≤ ℶ_ (2 + α + 1) + ℶ_ (2 + α + 1) := add_le_add hRcard hScard
      _ = ℶ_ (2 + α + 1) := Cardinal.add_eq_self (Cardinal.aleph0_le_beth _)
  have hMcard : #M ≤ ℶ_ (2 + α + 1) := by
    have hinj : Function.Injective (fun p : M => (⟨p.1.1, hM_good.2.2.1 ⟨p.1, p.2, rfl⟩⟩ : DomBound)) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ heq
      have h1 : p.1 = q.1 := congr_arg Subtype.val heq
      have h2 : p.2 = q.2 := (hM_good.2.1 p hp q hq).2.mp h1
      exact Subtype.ext (Prod.ext h1 h2)
    exact le_trans (Cardinal.mk_le_of_injective hinj) hDomCard
  have hXcard : #X ≤ ℶ_ (2 + (α + 1)) := by
    have hsurj : #X ≤ #M := by
      have : X ⊆ Prod.snd '' M := by rintro y ⟨p, hp, _, rfl⟩; exact ⟨p, hp, rfl⟩
      exact le_trans (Cardinal.mk_le_mk_of_subset this) Cardinal.mk_image_le
    rw [← add_assoc]
    exact le_trans hsurj hMcard
  have hYcard : #Y ≤ ℶ_ (2 + (α + 1)) := by
    have hsurj : #Y ≤ #M := by
      have : Y ⊆ Prod.snd '' M := by rintro y ⟨p, hp, _, rfl⟩; exact ⟨p, hp, rfl⟩
      exact le_trans (Cardinal.mk_le_mk_of_subset this) Cardinal.mk_image_le
    rw [← add_assoc]
    exact le_trans hsurj hMcard
  have hXY : ∀ a ∈ X, ∀ b ∈ Y, a < b := by
    rintro a ⟨p, hp, hpx, rfl⟩ b ⟨q, hq, hxq, rfl⟩
    exact (hM_good.2.1 p hp q hq).1.mp (lt_trans hpx hxq)
  obtain ⟨z, hz_mem, hXz, hzY⟩ := F.cut_complete hα1 X Y hXsub hYsub hXcard hYcard hXY
  let M' := insert (x, z) M
  have hM'_good : M' ∈ Good := by
    refine ⟨hMR.trans (𝓋                 _ _), ?_, ?_, ?_⟩
    · intro p hp q hq
      rcases 𝒥.mp                  hp with rfl | hpM <;>
      rcases 𝒥.mp                  hq with rfl | hqM
      · simp
      · refine ⟨⟨fun hlt => hzY q.2 ⟨q, hqM, hlt, rfl⟩, fun hlt => ?_⟩,
          ⟨fun heq => by exfalso; exact hxnot ⟨q, hqM, heq.symm⟩, fun heq => ?_⟩⟩
        · rcases lt_trichotomy x q.1 with h1 | h1 | h1
          · exact h1
          · exfalso; exact hxnot ⟨q, hqM, h1.symm⟩
          · exact absurd (lt_trans hlt (hXz q.2 ⟨q, hqM, h1, rfl⟩)) (lt_irrefl _)
        · have heq' : z = q.2 := heq
          rcases lt_trichotomy x q.1 with h1 | h1 | h1
          · exact absurd (hzY q.2 ⟨q, hqM, h1, rfl⟩) (by rw [heq']; exact lt_irrefl _)
          · exact h1
          · exact absurd (hXz q.2 ⟨q, hqM, h1, rfl⟩) (by rw [heq']; exact lt_irrefl _)
      · refine ⟨⟨fun hlt => hXz p.2 ⟨p, hpM, hlt, rfl⟩, fun hlt => ?_⟩,
          ⟨fun heq => by exfalso; exact hxnot ⟨p, hpM, heq⟩, fun heq => ?_⟩⟩
        · rcases lt_trichotomy p.1 x with h1 | h1 | h1
          · exact h1
          · exfalso; exact hxnot ⟨p, hpM, h1⟩
          · exact absurd (lt_trans (hzY p.2 ⟨p, hpM, h1, rfl⟩) hlt) (lt_irrefl _)
        · have heq' : p.2 = z := heq
          rcases lt_trichotomy p.1 x with h1 | h1 | h1
          · exact absurd (hXz p.2 ⟨p, hpM, h1, rfl⟩) (by rw [heq']; exact lt_irrefl _)
          · exact h1
          · exact absurd (hzY p.2 ⟨p, hpM, h1, rfl⟩) (by rw [heq']; exact lt_irrefl _)
      · exact hM_good.2.1 p hpM q hqM
    · rintro a ⟨p, hp, rfl⟩
      rcases 𝒥.mp                  hp with rfl | hpM
      · exact Or.inr hx
      · exact hM_good.2.2.1 ⟨p, hpM, rfl⟩
    · rintro b ⟨p, hp, rfl⟩
      rcases 𝒥.mp                  hp with rfl | hpM
      · exact hz_mem
      · exact hM_good.2.2.2 ⟨p, hpM, rfl⟩
  have heqM : M' = M := (hM_max.eq_of_subset hM'_good (𝓋                 _ _)).symm
  have hmem : (x, z) ∈ M := heqM ▸ 𝒶              (x, z) M
  exact hxnot ⟨(x, z), hmem, rfl⟩

/-- Strong `κ`-homogeneity for any linear order with a `SpecialFiltration`. -/
lemma special_exists_orderIso_extend {D : Type 0} [LinearOrder D] (F : SpecialFiltration D)
    (A : Set D) (hA : #A < kappa) (f : A → D)
    (hf : ∀ a b : A, a.1 < b.1 ↔ f a < f b) :
    ∃ π : D ≃o D, ∀ a : A, π a.1 = f a := by
  classical
  -- Find α₀ < κ.ord such that A ∪ f(A) ⊆ F.level α₀
  have hbound : ∃ (α₀ : Ordinal.{0}) (hα₀ : α₀ < kappa.ord),
      A ⊆ F.level α₀ hα₀ ∧ 𝓧         f ⊆ F.level α₀ hα₀ := by
    let idxA : A → Ordinal.{0} := fun a => (F.cover a.1).choose
    let idxF : A → Ordinal.{0} := fun a => (F.cover (f a)).choose
    have hidxA : ∀ a : A, idxA a < kappa.ord := fun a => (F.cover a.1).choose_spec.choose
    have hidxF : ∀ a : A, idxF a < kappa.ord := fun a => (F.cover (f a)).choose_spec.choose
    let g : A ⊕ A → Ordinal.{0} := Sum.elim idxA idxF
    have hg_lt : ∀ s, g s < kappa.ord := fun s => Sum.casesOn s hidxA hidxF
    have hsum_card : #(A ⊕ A) < kappa := by
      rw [Cardinal.mk_sum]
      simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa) hA hA
    have hsup : (⨆ s, g s) < kappa.ord :=
      Ordinal.iSup_lt_of_lt_cof (by rw [kappa_isRegular.cof_ord]; exact hsum_card) hg_lt
    refine ⟨⨆ s, g s, hsup, ?_, ?_⟩
    · intro x hx
      have h1 : x ∈ F.level (idxA ⟨x, hx⟩) (hidxA ⟨x, hx⟩) :=
        (F.cover x).choose_spec.choose_spec
      exact F.mono (hidxA ⟨x, hx⟩) hsup (Ordinal.le_iSup g (Sum.inl ⟨x, hx⟩)) h1
    · rintro y ⟨a, rfl⟩
      have h1 : f a ∈ F.level (idxF a) (hidxF a) :=
        (F.cover (f a)).choose_spec.choose_spec
      exact F.mono (hidxF a) hsup (Ordinal.le_iSup g (Sum.inr a)) h1
  obtain ⟨α₀, hα₀, hA_sub, hf_sub⟩ := hbound
  let R₀ : Set (D × D) := {p | ∃ a : A, p = (a.1, f a)}
  have hR₀_iso : IsPartialOrderIso R₀ := by
    rintro p ⟨a, rfl⟩ q ⟨b, rfl⟩
    refine ⟨hf a b, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have : a = b := Subtype.ext h
      subst this; rfl
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt ((hf a b).mp hlt) h
      · exact ne_of_gt ((hf b a).mp hgt) h
  let swapR (R : Set (D × D)) : Set (D × D) := Prod.swap '' R
  have hswap_iso : ∀ {R : Set (D × D)}, IsPartialOrderIso R → IsPartialOrderIso (swapR R) := by
    intro R hR p hp q hq
    rcases hp with ⟨p', hp', rfl⟩
    rcases hq with ⟨q', hq', rfl⟩
    exact ⟨(hR p' hp' q' hq').1.symm, (hR p' hp' q' hq').2.symm⟩
  let GoodAt (β : Ordinal.{0}) (R : Set (D × D)) : Prop :=
    IsPartialOrderIso R ∧
    (∀ hβ : α₀ + β < kappa.ord,
      Prod.fst '' R ⊆ F.level (α₀ + β) hβ ∧ Prod.snd '' R ⊆ F.level (α₀ + β) hβ)
  have hadd_lt : ∀ {β : Ordinal.{0}}, β < kappa.ord → α₀ + β < kappa.ord :=
    fun hβ => ord_add_lt_kappa_ord hα₀ hβ
  have hstep_exists : ∀ (β : Ordinal.{0}) (R : Set (D × D)),
      GoodAt β R →
      ∃ R' : Set (D × D), R ⊆ R' ∧ GoodAt (β + 1) R' ∧
        (∀ hβ : α₀ + β < kappa.ord,
          F.level (α₀ + β) hβ ⊆ Prod.fst '' R' ∧ F.level (α₀ + β) hβ ⊆ Prod.snd '' R') := by
    intro β R ⟨hRiso, hRsub⟩
    by_cases hβ : α₀ + β < kappa.ord
    · have hβ1' : α₀ + β + 1 < kappa.ord := kappa_ord_isSuccLimit.succ_lt hβ
      have hdom_sub : Prod.fst '' R ⊆ F.level (α₀ + β + 1) hβ1' :=
        (hRsub hβ).1.trans (F.mono hβ hβ1' (𝓀             _))
      have hran_sub : Prod.snd '' R ⊆ F.level (α₀ + β + 1) hβ1' :=
        (hRsub hβ).2.trans (F.mono hβ hβ1' (𝓀             _))
      have hdom_card : #(Prod.fst '' R) ≤ ℶ_ (2 + (α₀ + β) + 1) :=
        le_trans (Cardinal.mk_le_mk_of_subset (hRsub hβ).1) (F.card_le hβ)
      have hlev_sub : F.level (α₀ + β) hβ ⊆ F.level (α₀ + β + 1) hβ1' :=
        F.mono hβ hβ1' (𝓀             _)
      obtain ⟨R1, hRR1, hR1iso, hSdom1, hdom1_bound, hran1_sub⟩ :=
        special_extend_dom F hβ R hRiso hran_sub hdom_card
          (F.level (α₀ + β) hβ) (F.card_le hβ)
      have hR1dom_card : #(Prod.fst '' R1) ≤ ℶ_ (2 + (α₀ + β) + 1) := by
        calc #(Prod.fst '' R1) ≤ #(Prod.fst '' R ∪ F.level (α₀ + β) hβ : Set D) :=
              Cardinal.mk_le_mk_of_subset hdom1_bound
          _ ≤ #(Prod.fst '' R) + #(F.level (α₀ + β) hβ) := Cardinal.mk_union_le _ _
          _ ≤ ℶ_ (2 + (α₀ + β) + 1) + ℶ_ (2 + (α₀ + β) + 1) := add_le_add hdom_card (F.card_le hβ)
          _ = ℶ_ (2 + (α₀ + β) + 1) := Cardinal.add_eq_self (Cardinal.aleph0_le_beth _)
      have hswap_dom : Prod.fst '' (swapR R1) = Prod.snd '' R1 := by
        ext y; simp [swapR]
      have hswap_ran : Prod.snd '' (swapR R1) = Prod.fst '' R1 := by
        ext x; simp [swapR]
      have hR1ran_card : #(Prod.fst '' (swapR R1)) ≤ ℶ_ (2 + (α₀ + β) + 1) := by
        rw [hswap_dom]
        have heq_card : #(Prod.fst '' R1) = #(Prod.snd '' R1) := by
          have hbij : ∃ g : Prod.fst '' R1 → Prod.snd '' R1, 𝓨                  g := by
            refine ⟨fun ⟨x, hx⟩ => ⟨hx.choose.2, ⟨hx.choose, hx.choose_spec.1, rfl⟩⟩, ?_, ?_⟩
            · intro ⟨x1, hx1⟩ ⟨x2, hx2⟩ heq
              have h2 : hx1.choose.2 = hx2.choose.2 := congr_arg Subtype.val heq
              have h1 : hx1.choose.1 = hx2.choose.1 :=
                (hR1iso _ hx1.choose_spec.1 _ hx2.choose_spec.1).2.mpr h2
              exact Subtype.ext (hx1.choose_spec.2.symm.trans (h1.trans hx2.choose_spec.2))
            · rintro ⟨y, ⟨p, hp, rfl⟩⟩
              refine ⟨⟨p.1, ⟨p, hp, rfl⟩⟩, Subtype.ext ?_⟩
              have hspec := (⟨p, hp, rfl⟩ : p.1 ∈ Prod.fst '' R1).choose_spec
              exact (hR1iso _ hspec.1 p hp).2.mp hspec.2
          rcases hbij with ⟨g, hg⟩
          exact Cardinal.mk_congr (Equiv.ofBijective g hg)
        rw [← heq_card]
        exact hR1dom_card
      have hR1dom_sub : Prod.fst '' R1 ⊆ F.level (α₀ + β + 1) hβ1' :=
        hdom1_bound.trans (𝓘                hdom_sub hlev_sub)
      obtain ⟨Q2, hR1Q2, hQ2iso, hSdom2, hdom2_bound, hran2_sub⟩ :=
        special_extend_dom F hβ (swapR R1) (hswap_iso hR1iso)
          (hswap_ran.symm ▸ hR1dom_sub) hR1ran_card
          (F.level (α₀ + β) hβ) (F.card_le hβ)
      let R2 := swapR Q2
      have hR1R2 : R1 ⊆ R2 := by
        intro p hp
        exact ⟨p.swap, hR1Q2 ⟨p, hp, rfl⟩, Prod.swap_swap p⟩
      have hR2dom : Prod.fst '' R2 = Prod.snd '' Q2 := by ext x; simp [R2, swapR]
      have hR2ran : Prod.snd '' R2 = Prod.fst '' Q2 := by ext y; simp [R2, swapR]
      refine ⟨R2, hRR1.trans hR1R2, ⟨hswap_iso hQ2iso, fun hβ1'' => ?_⟩, fun hβ' => ?_⟩
      · have hlev_eq : F.level (α₀ + (β + 1)) hβ1'' = F.level (α₀ + β + 1) hβ1' := by
          congr 1; exact (add_assoc α₀ β 1).symm
        rw [hlev_eq, hR2dom, hR2ran]
        refine ⟨hran2_sub, hdom2_bound.trans (𝓘                ?_ hlev_sub)⟩
        rw [hswap_dom]; exact hran1_sub
      · refine ⟨hSdom1.trans (Set.image_mono hR1R2), ?_⟩
        rw [hR2ran]; exact hSdom2
    · refine ⟨R, Set.Subset.rfl, ⟨hRiso, fun h => ?_⟩, fun h => absurd h hβ⟩
      exfalso
      have hle : α₀ + β ≤ α₀ + (β + 1) := add_le_add_right (𝓀             β) α₀
      exact hβ (lt_of_le_of_lt hle h)
  let chain : Ordinal.{0} → Set (D × D) := fun o =>
    Ordinal.limitRecOn o
      R₀
      (fun β R => if h : GoodAt β R then (hstep_exists β R h).choose else R)
      (fun o' _ f => ⋃ (β : Set.Iio o'), f β.1 β.2)
  have hchain_zero : chain 0 = R₀ := Ordinal.limitRecOn_zero _ _ _
  have hchain_succ : ∀ β, chain (β + 1) =
      if h : GoodAt β (chain β) then (hstep_exists β (chain β) h).choose else chain β := by
    intro β; exact Ordinal.limitRecOn_add_one _ _ _ _
  have hchain_limit : ∀ o' (ho' : 𝓭                 o'),
      chain o' = ⋃ (β : Set.Iio o'), chain β.1 :=
    fun o' ho' => Ordinal.limitRecOn_limit _ _ _ _ ho'
  have hchain_prop : ∀ β : Ordinal.{0}, GoodAt β (chain β) ∧ ∀ γ ≤ β, chain γ ⊆ chain β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      rw [hchain_zero]
      refine ⟨⟨hR₀_iso, fun h0 => ?_⟩, fun γ hγ => ?_⟩
      · have hlev_eq : F.level (α₀ + 0) h0 = F.level α₀ hα₀ := by congr 1; exact add_zero α₀
        rw [hlev_eq]
        constructor
        · rintro x ⟨_, ⟨a, rfl⟩, rfl⟩; exact hA_sub a.2
        · rintro y ⟨_, ⟨a, rfl⟩, rfl⟩; exact hf_sub ⟨a, rfl⟩
      · have hγ0 : γ = 0 := le_antisymm hγ zero_le
        subst hγ0; rw [hchain_zero]
    | add_one β ih =>
      rw [hchain_succ β]
      simp only [ih.1, ↓reduceDIte]
      have hspec := (hstep_exists β (chain β) ih.1).choose_spec
      refine ⟨hspec.2.1, fun γ hγ => ?_⟩
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rw [hchain_succ β]; simp [ih.1]
      · exact (ih.2 γ (𝓫                   hlt)).trans hspec.1
    | limit o' ho' ih =>
      rw [hchain_limit o' ho']
      have hmono_below : ∀ {γ₁ γ₂ : Ordinal.{0}}, γ₁ ≤ γ₂ → γ₂ < o' → chain γ₁ ⊆ chain γ₂ :=
        fun h12 h2 => (ih _ h2).2 _ h12
      refine ⟨⟨?_, ?_⟩, fun γ hγ => ?_⟩
      · intro p hp q hq
        rcases 𝒹.mp              hp with ⟨⟨γ₁, hγ₁⟩, hp₁⟩
        rcases 𝒹.mp              hq with ⟨⟨γ₂, hγ₂⟩, hq₂⟩
        rcases le_total γ₁ γ₂ with h12 | h21
        · exact (ih γ₂ hγ₂).1.1 p (hmono_below h12 hγ₂ hp₁) q hq₂
        · exact (ih γ₁ hγ₁).1.1 p hp₁ q (hmono_below h21 hγ₁ hq₂)
      · intro ho'_lt
        constructor
        · rintro x ⟨p, hp, rfl⟩
          rcases 𝒹.mp              hp with ⟨⟨γ, hγ⟩, hpγ⟩
          have hγ_lt : α₀ + γ < kappa.ord :=
            lt_of_lt_of_le (add_lt_add_right hγ α₀) (le_of_lt ho'_lt)
          exact F.mono hγ_lt ho'_lt (add_le_add_right (le_of_lt hγ) α₀)
            (((ih γ hγ).1.2 hγ_lt).1 ⟨p, hpγ, rfl⟩)
        · rintro y ⟨p, hp, rfl⟩
          rcases 𝒹.mp              hp with ⟨⟨γ, hγ⟩, hpγ⟩
          have hγ_lt : α₀ + γ < kappa.ord :=
            lt_of_lt_of_le (add_lt_add_right hγ α₀) (le_of_lt ho'_lt)
          exact F.mono hγ_lt ho'_lt (add_le_add_right (le_of_lt hγ) α₀)
            (((ih γ hγ).1.2 hγ_lt).2 ⟨p, hpγ, rfl⟩)
      · rcases eq_or_lt_of_le hγ with rfl | hlt
        · rw [hchain_limit γ ho']
        · exact Set.subset_iUnion (fun β : Set.Iio o' => chain β.1) ⟨γ, hlt⟩
  let R_all : Set (D × D) := ⋃ (β : Set.Iio kappa.ord), chain β.1
  have hR_all_iso : IsPartialOrderIso R_all := by
    intro p hp q hq
    rcases 𝒹.mp              hp with ⟨⟨γ₁, hγ₁⟩, hp₁⟩
    rcases 𝒹.mp              hq with ⟨⟨γ₂, hγ₂⟩, hq₂⟩
    rcases le_total γ₁ γ₂ with h12 | h21
    · exact (hchain_prop γ₂).1.1 p ((hchain_prop γ₂).2 γ₁ h12 hp₁) q hq₂
    · exact (hchain_prop γ₁).1.1 p hp₁ q ((hchain_prop γ₁).2 γ₂ h21 hq₂)
  have hR_all_dom : ∀ x : D, ∃ y : D, (x, y) ∈ R_all := by
    intro x
    obtain ⟨β, hβ, hx⟩ := F.cover x
    have hle : β ≤ α₀ + β := calc β = 0 + β := (zero_add β).symm
      _ ≤ α₀ + β := add_le_add_left zero_le β
    have hαβ : α₀ + β < kappa.ord := hadd_lt hβ
    have hx' : x ∈ F.level (α₀ + β) hαβ := F.mono hβ hαβ hle hx
    have hsucc_lt : β + 1 < kappa.ord := kappa_ord_isSuccLimit.succ_lt hβ
    have hspec := (hstep_exists β (chain β) (hchain_prop β).1).choose_spec
    have hxdom : x ∈ Prod.fst '' chain (β + 1) := by
      rw [hchain_succ β]
      simp only [(hchain_prop β).1, ↓reduceDIte]
      exact (hspec.2.2 hαβ).1 hx'
    rcases hxdom with ⟨⟨x', y⟩, hmem, rfl⟩
    exact ⟨y, 𝒹.mpr              ⟨⟨β + 1, hsucc_lt⟩, hmem⟩⟩
  have hR_all_ran : ∀ y : D, ∃ x : D, (x, y) ∈ R_all := by
    intro y
    obtain ⟨β, hβ, hy⟩ := F.cover y
    have hle : β ≤ α₀ + β := calc β = 0 + β := (zero_add β).symm
      _ ≤ α₀ + β := add_le_add_left zero_le β
    have hαβ : α₀ + β < kappa.ord := hadd_lt hβ
    have hy' : y ∈ F.level (α₀ + β) hαβ := F.mono hβ hαβ hle hy
    have hsucc_lt : β + 1 < kappa.ord := kappa_ord_isSuccLimit.succ_lt hβ
    have hspec := (hstep_exists β (chain β) (hchain_prop β).1).choose_spec
    have hyran : y ∈ Prod.snd '' chain (β + 1) := by
      rw [hchain_succ β]
      simp only [(hchain_prop β).1, ↓reduceDIte]
      exact (hspec.2.2 hαβ).2 hy'
    rcases hyran with ⟨⟨x, y'⟩, hmem, rfl⟩
    exact ⟨x, 𝒹.mpr              ⟨⟨β + 1, hsucc_lt⟩, hmem⟩⟩
  let toF : D → D := fun x => (hR_all_dom x).choose
  let invF : D → D := fun y => (hR_all_ran y).choose
  have htoF_mem : ∀ x, (x, toF x) ∈ R_all := fun x => (hR_all_dom x).choose_spec
  have hinvF_mem : ∀ y, (invF y, y) ∈ R_all := fun y => (hR_all_ran y).choose_spec
  let π : D ≃o D :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => (hR_all_iso _ (hinvF_mem (toF x)) _ (htoF_mem x)).2.mpr rfl
      right_inv := fun y => (hR_all_iso _ (htoF_mem (invF y)) _ (hinvF_mem y)).2.mp rfl
      map_rel_iff' := by
        intro x y
        change toF x ≤ toF y ↔ x ≤ y
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact le_of_eq ((hR_all_iso _ (htoF_mem x) _ (htoF_mem y)).2.mpr heq)
          · exact le_of_lt ((hR_all_iso _ (htoF_mem x) _ (htoF_mem y)).1.mpr hlt)
        · intro hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact le_of_lt ((hR_all_iso _ (htoF_mem x) _ (htoF_mem y)).1.mp hlt) }
  refine ⟨π, fun a => ?_⟩
  have hmem0 : (a.1, f a) ∈ R_all :=
    𝒹.mpr              ⟨⟨0, kappa_isRegular.ord_pos⟩, hchain_zero.symm ▸ ⟨a, rfl⟩⟩
  exact (hR_all_iso _ (htoF_mem a.1) _ hmem0).2.mp rfl

/-- The canonical `SpecialFiltration` on `LStar`. -/
noncomputable def lstarFiltration : SpecialFiltration LStar where
  level := LLevel
  mono := llevel_mono
  cover := lstar_exists_level
  card_le := llevel_card_le
  cut_complete := llevel_cut_complete

/-- `LStar` is `κ`-cut-complete. -/
lemma lstar_cut_complete (X Y : Set LStar) (hX : #X < kappa) (hY : #Y < kappa)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) :
    ∃ z : LStar, (∀ x ∈ X, x < z) ∧ (∀ y ∈ Y, z < y) := by
  classical
  let g : X ⊕ Y → Ordinal.{0} :=
    Sum.elim (fun x => (lstar_exists_level x.1).choose) (fun y => (lstar_exists_level y.1).choose)
  have hg_lt : ∀ s, g s < kappa.ord := fun s =>
    Sum.casesOn s (fun x => (lstar_exists_level x.1).choose_spec.choose)
      (fun y => (lstar_exists_level y.1).choose_spec.choose)
  have hsum : #(X ⊕ Y) < kappa := by
    rw [Cardinal.mk_sum]
    simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa) hX hY
  have hsup : (⨆ s, g s) < kappa.ord :=
    Ordinal.iSup_lt_of_lt_cof (by rw [kappa_isRegular.cof_ord]; exact hsum) hg_lt
  have hXsub : X ⊆ LLevel (⨆ s, g s) hsup := by
    intro x hx
    exact llevel_mono _ hsup (Ordinal.le_iSup g (Sum.inl ⟨x, hx⟩))
      (lstar_exists_level x).choose_spec.choose_spec
  have hYsub : Y ⊆ LLevel (⨆ s, g s) hsup := by
    intro y hy
    exact llevel_mono _ hsup (Ordinal.le_iSup g (Sum.inr ⟨y, hy⟩))
      (lstar_exists_level y).choose_spec.choose_spec
  have hle_b : kappa ≤ ℶ_ (2 + ⨆ s, g s) :=
    le_trans kappa_le_beth2 (Cardinal.beth_mono (le_add_of_nonneg_right zero_le))
  obtain ⟨z, _, h1, h2⟩ := llevel_cut_complete hsup X Y hXsub hYsub
    (le_trans (le_of_lt hX) hle_b) (le_trans (le_of_lt hY) hle_b) hXY
  exact ⟨z, h1, h2⟩

/-- `LStar` is nonempty. -/
noncomputable def lstarDefault : LStar :=
  ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.beth_pos _)⟩,
    fun ⟨ξ, hξ⟩ => absurd hξ (not_lt_of_ge (Ordinal.enum_zero_le' (Cardinal.ord_pos.mpr (Cardinal.beth_pos _)) ξ))⟩

/-! ### Section 3: The circle structure `VType = Circle × LStar` and its unary-function encoding -/

/-- The unit circle represented as `[0, 1) ⊆ ℝ`. -/
abbrev Circle : Type 0 := {r : ℝ // 0 ≤ r ∧ r < 1}

noncomputable def cZero : Circle := ⟨0, le_rfl, zero_lt_one⟩

noncomputable def cadd (a b : Circle) : Circle :=
  if h : a.1 + b.1 < 1 then
    ⟨a.1 + b.1, by linarith [a.2.1, b.2.1], h⟩
  else
    ⟨a.1 + b.1 - 1, by linarith [a.2.2, b.2.2], by linarith [a.2.2, b.2.2]⟩

noncomputable def csub (a b : Circle) : Circle :=
  if h : b.1 ≤ a.1 then
    ⟨a.1 - b.1, by linarith, by linarith [a.2.2, b.2.1]⟩
  else
    ⟨a.1 - b.1 + 1, by linarith [a.2.1, b.2.2], by linarith⟩

lemma cadd_val (a b : Circle) :
    (cadd a b).1 = if a.1 + b.1 < 1 then a.1 + b.1 else a.1 + b.1 - 1 := by
  unfold cadd; split_ifs <;> rfl

lemma csub_val (a b : Circle) :
    (csub a b).1 = if b.1 ≤ a.1 then a.1 - b.1 else a.1 - b.1 + 1 := by
  unfold csub; split_ifs <;> rfl

noncomputable def cOfReal (x : ℝ) : Circle :=
  ⟨𝒰         x, 𝓚                x, 𝓛                x⟩

noncomputable def cOfRat (q : ℚ) : Circle := cOfReal (q : ℝ)

lemma cOfReal_zero : cOfReal 0 = cZero := by
  ext; simp [cOfReal, cZero]

lemma cOfReal_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : (cOfReal x).1 = x :=
  𝒲.mpr                 ⟨h0, h1⟩

lemma cadd_cOfReal (x y : ℝ) : cadd (cOfReal x) (cOfReal y) = cOfReal (x + y) := by
  apply Subtype.ext
  rw [cadd_val]
  change (if 𝒰         x + 𝒰         y < 1 then 𝒰         x + 𝒰         y
    else 𝒰         x + 𝒰         y - 1) = 𝒰         (x + y)
  split_ifs with h
  · symm
    rw [𝓆               ]
    refine ⟨by linarith [𝓚                x, 𝓚                y], h, ⟨⌊x⌋ + ⌊y⌋, ?_⟩⟩
    push_cast
    simp only [𝒰        ]
    ring
  · symm
    rw [𝓆               ]
    refine ⟨by linarith, by linarith [𝓛                x, 𝓛                y], ⟨⌊x⌋ + ⌊y⌋ + 1, ?_⟩⟩
    push_cast
    simp only [𝒰        ]
    ring

lemma cadd_cOfRat (p q : ℚ) : cadd (cOfRat p) (cOfRat q) = cOfRat (p + q) := by
  simp only [cOfRat, Rat.cast_add, cadd_cOfReal]

lemma cadd_zero (a : Circle) : cadd a cZero = a := by
  apply Subtype.ext; rw [cadd_val]; change (if a.1 + 0 < 1 then a.1 + 0 else a.1 + 0 - 1) = a.1
  split_ifs <;> linarith [a.2.1, a.2.2]

lemma cadd_comm (a b : Circle) : cadd a b = cadd b a := by
  apply Subtype.ext; simp only [cadd_val]; split_ifs <;> linarith

lemma cadd_assoc (a b c : Circle) : cadd (cadd a b) c = cadd a (cadd b c) := by
  apply Subtype.ext; simp only [cadd_val]; split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2]

lemma csub_cadd_right (a b c : Circle) : csub (cadd a c) (cadd b c) = csub a b := by
  apply Subtype.ext; simp only [cadd_val, csub_val]; split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2]

lemma cadd_csub (a b : Circle) : cadd b (csub a b) = a := by
  apply Subtype.ext; simp only [cadd_val, csub_val]; split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]

lemma csub_cadd (a b : Circle) : csub (cadd a b) b = a := by
  apply Subtype.ext; simp only [cadd_val, csub_val]; split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]

lemma csub_self (a : Circle) : csub a a = cZero := by
  apply Subtype.ext; rw [csub_val]; simp [cZero]

lemma csub_eq_zero_iff (a b : Circle) : (csub a b).1 = 0 ↔ a = b := by
  constructor
  · intro h
    have h0 : csub a b = cZero := Subtype.ext h
    have := cadd_csub a b
    rw [h0, cadd_zero] at this
    exact this.symm
  · rintro rfl; rw [csub_self]; rfl

lemma csub_cadd_left (a b c : Circle) : csub a (cadd b c) = csub (csub a b) c := by
  apply Subtype.ext; simp only [cadd_val, csub_val]; split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2]

/-- Geodesic distance on `Circle`. -/
noncomputable def cdist (a b : Circle) : ℝ := min (csub a b).1 (csub b a).1

lemma cdist_nonneg (a b : Circle) : 0 ≤ cdist a b :=
  le_min (csub a b).2.1 (csub b a).2.1

lemma cdist_comm (a b : Circle) : cdist a b = cdist b a := min_comm _ _

lemma cdist_eq_zero_iff (a b : Circle) : cdist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [cdist, min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (csub_eq_zero_iff a b).mp h1
    · exact ((csub_eq_zero_iff b a).mp h2).symm
  · rintro rfl; simp [cdist, csub_val]

lemma cdist_cadd_right (a b c : Circle) : cdist (cadd a c) (cadd b c) = cdist a b := by
  simp only [cdist, csub_cadd_right]

lemma cdist_zero_right (a : Circle) : cdist a cZero = min a.1 (1 - a.1) := by
  simp only [cdist, csub_val, show cZero.1 = 0 from rfl]
  split_ifs with h1 h2
  · have h0 : a.1 = 0 := le_antisymm h2 h1
    simp [h0]
  · simp only [sub_zero, zero_sub]
    congr 1; linarith
  · linarith [a.2.1]
  · linarith [a.2.1]

lemma cdist_le_abs (a b : Circle) : cdist a b ≤ |a.1 - b.1| := by
  simp only [cdist, csub_val]
  by_cases h : b.1 ≤ a.1
  · rw [if_pos h, abs_of_nonneg (by linarith)]
    exact min_le_left _ _
  · rw [if_pos (le_of_not_ge h), abs_of_neg (by linarith)]
    exact le_trans (min_le_right _ _) (by linarith)

lemma cdist_le_one_sub_abs (a b : Circle) : cdist a b ≤ 1 - |a.1 - b.1| := by
  simp only [cdist, csub_val]
  by_cases h : b.1 ≤ a.1
  · rw [if_pos h, abs_of_nonneg (by linarith)]
    by_cases h' : a.1 ≤ b.1
    · rw [if_pos h']
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [if_neg h']
      exact le_trans (min_le_right _ _) (by linarith)
  · rw [if_neg h, if_pos (le_of_not_ge h), abs_of_neg (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)

lemma cdist_triangle (a b c : Circle) : cdist a c ≤ cdist a b + cdist b c := by
  let a' := csub a b
  let c' := csub c b
  have ha : cadd a' b = a := by rw [cadd_comm]; exact cadd_csub a b
  have hc : cadd c' b = c := by rw [cadd_comm]; exact cadd_csub c b
  have hb : cadd cZero b = b := by rw [cadd_comm]; exact cadd_zero b
  have h1 : cdist a c = cdist a' c' := by
    calc cdist a c = cdist (cadd a' b) (cadd c' b) := by rw [ha, hc]
      _ = cdist a' c' := cdist_cadd_right a' c' b
  have h2 : cdist a b = cdist a' cZero := by
    calc cdist a b = cdist (cadd a' b) (cadd cZero b) := by rw [ha, hb]
      _ = cdist a' cZero := cdist_cadd_right a' cZero b
  have h3 : cdist b c = cdist c' cZero := by
    calc cdist b c = cdist c b := cdist_comm b c
      _ = cdist (cadd c' b) (cadd cZero b) := by rw [hc, hb]
      _ = cdist c' cZero := cdist_cadd_right c' cZero b
  rw [h1, h2, h3, cdist_zero_right, cdist_zero_right]
  have habs := cdist_le_abs a' c'
  have h1abs := cdist_le_one_sub_abs a' c'
  rcases le_total a'.1 (1 / 2) with ha | ha <;> rcases le_total c'.1 (1 / 2) with hc | hc
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    exact le_trans habs (by rw [abs_le]; constructor <;> linarith [a'.2.1, c'.2.1])
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]
    exact le_trans h1abs (by rw [abs_of_nonpos (by linarith)]; linarith)
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    exact le_trans h1abs (by rw [abs_of_nonneg (by linarith)]; linarith)
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    exact le_trans habs (by rw [abs_le]; constructor <;> linarith [a'.2.2, c'.2.2])

/-- The vertex sort `Circle × LStar`. -/
abbrev VType : Type 0 := Circle × LStar

/-- Rational shift on `VType`. -/
noncomputable def vshift (q : ℚ) (x : VType) : VType := (cadd x.1 (cOfRat q), x.2)

lemma vshift_vshift (p q : ℚ) (x : VType) : vshift p (vshift q x) = vshift (q + p) x := by
  ext
  · simp [vshift, cadd_assoc, cadd_cOfRat]
  · rfl

lemma vshift_zero (x : VType) : vshift 0 x = x := by
  ext
  · simp [vshift, cOfRat, cOfReal_zero, cadd_zero]
  · rfl

/-- The oriented semicircle relation on `VType = Circle × LStar`. -/
def relA (x y : VType) : Prop :=
  let d := (csub y.1 x.1).1
  (0 < d ∧ d < 1 / 2) ∨ (d = 0 ∧ x.2 < y.2) ∨ (d = 1 / 2 ∧ y.2 < x.2)

lemma relA_cadd (α : Circle) (x y : VType) :
    relA (cadd x.1 α, x.2) (cadd y.1 α, y.2) ↔ relA x y := by
  simp only [relA, csub_cadd_right]

lemma relA_vshift (q : ℚ) (x y : VType) : relA (vshift q x) (vshift q y) ↔ relA x y :=
  relA_cadd (cOfRat q) x y

lemma cOfRat_half : (cOfRat (1 / 2 : ℚ)).1 = 1 / 2 := by
  simp only [cOfRat, 𝓵           , Rat.cast_one, 𝓰             ]
  exact cOfReal_of_mem (by norm_num) (by norm_num)

lemma csub_vshift_half (a b : Circle) :
    (csub a (cadd b (cOfRat (1 / 2 : ℚ)))).1 =
      if (csub b a).1 ≤ 1 / 2 then 1 / 2 - (csub b a).1 else 3 / 2 - (csub b a).1 := by
  have hh := cOfRat_half
  simp only [cadd_val, csub_val]
  split_ifs <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, hh]

lemma relA_swap (x y : VType) : relA x y ↔ relA (vshift (1 / 2) y) x := by
  simp only [relA, vshift]
  rw [csub_vshift_half x.1 y.1]
  set d := (csub y.1 x.1).1
  have hd0 : 0 ≤ d := (csub y.1 x.1).2.1
  have hd1 : d < 1 := (csub y.1 x.1).2.2
  split_ifs with h
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  · constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith

lemma relA_irrefl (x : VType) : ¬ relA x x := by
  simp only [relA, csub_self, cZero]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
  · linarith
  · exact lt_irrefl _ h
  · norm_num at h

/-- Exhaustive 4-way partition of `VType` relative to a basepoint `x`. -/
lemma relA_four_way (x y : VType) :
    y = x ∨ y = vshift (1 / 2) x ∨ relA x y ∨ relA (vshift (1 / 2) x) y := by
  set d := (csub y.1 x.1).1
  have hd0 : 0 ≤ d := (csub y.1 x.1).2.1
  have hd1 : d < 1 := (csub y.1 x.1).2.2
  have hh := cOfRat_half
  have hsub2 : (csub y.1 (cadd x.1 (cOfRat (1 / 2 : ℚ)))).1 =
      if 1 / 2 ≤ d then d - 1 / 2 else d + 1 / 2 := by
    simp only [d, csub_val, cadd_val]
    split_ifs <;> linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hh]
  by_cases hd_eq0 : d = 0
  · have hfst : y.1 = x.1 := (csub_eq_zero_iff y.1 x.1).mp hd_eq0
    rcases lt_trichotomy x.2 y.2 with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨hd_eq0, hlt⟩))))
    · exact Or.inl (Prod.ext hfst heq.symm)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hgt⟩))))
      simp only [vshift, hsub2, hd_eq0]
      norm_num
  · by_cases hd_lt : d < 1 / 2
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨lt_of_le_of_ne hd0 (Ne.symm hd_eq0), hd_lt⟩)))
    · by_cases hd_eqh : d = 1 / 2
      · have hfst : y.1 = cadd x.1 (cOfRat (1 / 2 : ℚ)) := by
          have hc : csub y.1 x.1 = cOfRat (1 / 2 : ℚ) := Subtype.ext (hd_eqh.trans hh.symm)
          rw [← hc, cadd_csub]
        rcases lt_trichotomy y.2 x.2 with hlt | heq | hgt
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨hd_eqh, hlt⟩))))
        · exact Or.inr (Or.inl (Prod.ext hfst heq))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hgt⟩))))
          simp only [vshift, hsub2, hd_eqh]
          norm_num
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp only [vshift, hsub2]
        rw [if_pos (le_of_not_gt hd_lt)]
        exact ⟨by linarith [lt_of_le_of_ne (le_of_not_gt hd_lt) (Ne.symm hd_eqh)], by linarith⟩

/-- Unary function symbols of our quantifier-free stable language `ULang`. -/
inductive UFunc : Type 0
  | shift (q : ℚ)
  | pi1
  | pi2

instance : Countable UFunc := by
  have he : UFunc ≃ Option (Option ℚ) :=
    { toFun := fun f => match f with
        | UFunc.shift q => some (some q)
        | UFunc.pi1 => some none
        | UFunc.pi2 => none
      invFun := fun o => match o with
        | some (some q) => UFunc.shift q
        | some none => UFunc.pi1
        | none => UFunc.pi2
      left_inv := fun f => by cases f <;> rfl
      right_inv := fun o => by rcases o with _ | (_ | q) <;> rfl }
  exact Function.Injective.countable (f := he) he.injective

/-- The purely unary-function language `ULang`. -/
def ULang : FirstOrder.Language.{0, 0} where
  Functions
    | 1 => UFunc
    | _ => PEmpty
  Relations _ := PEmpty

lemma ULang_card_lt_kappa : max ULang.card ℵ₀ < kappa := by
  have hcard : ULang.card ≤ ℵ₀ := by
    rw [FirstOrder.Language.card, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hrel : #(Σ l, ULang.Relations l) = 0 := by
      rw [Cardinal.mk_eq_zero_iff]
      exact ⟨fun ⟨_, r⟩ => r.elim⟩
    rw [hrel, add_zero]
    have hfun : #(Σ n, ULang.Functions n) = #UFunc := by
      apply Cardinal.mk_congr
      exact
        { toFun := fun ⟨n, f⟩ => match n, f with
            | 1, f => f
            | 0, f => f.elim
            | _ + 2, f => f.elim
          invFun := fun f => ⟨1, f⟩
          left_inv := fun ⟨n, f⟩ => by
            match n, f with
            | 1, _ => rfl
            | 0, f => exact f.elim
            | _ + 2, f => exact f.elim
          right_inv := fun _ => rfl }
    rw [hfun]
    exact Cardinal.mk_le_aleph0
  exact max_lt (lt_of_le_of_lt hcard aleph0_lt_kappa) aleph0_lt_kappa

/-- The carrier of our counterexample monster model: vertices `VType` plus directed edges `E`. -/
abbrev EType : Type 0 := {p : VType × VType // relA p.1 p.2}

abbrev UCarrier : Type 0 := VType ⊕ EType

noncomputable instance : ULang.Structure UCarrier where
  funMap {n} fn x :=
    match n, fn with
    | 1, UFunc.shift q =>
        match x 0 with
        | Sum.inl v => Sum.inl (vshift q v)
        | Sum.inr e => Sum.inr e
    | 1, UFunc.pi1 =>
        match x 0 with
        | Sum.inl v => Sum.inl v
        | Sum.inr e => Sum.inl e.1.1
    | 1, UFunc.pi2 =>
        match x 0 with
        | Sum.inl v => Sum.inl v
        | Sum.inr e => Sum.inl e.1.2
    | 0, f => f.elim
    | _ + 2, f => f.elim
  RelMap {_} r _ := r.elim

lemma isQFStable_UCarrier : IsQFStable ULang UCarrier := by
  refine isQFStable_of_unary (fun k hk => ?_) (fun k => ⟨fun r => r.elim⟩)
  match k with
  | 0 => exact ⟨fun f => f.elim⟩
  | 1 => exact absurd rfl hk
  | _ + 2 => exact ⟨fun f => f.elim⟩

/-- Lift any bijection `e : VType ≃ VType` preserving `vshift` and `relA` to an automorphism
of `UCarrier`. -/
def liftAut (e : VType ≃ VType)
    (hshift : ∀ (q : ℚ) (v : VType), e (vshift q v) = vshift q (e v))
    (hrel : ∀ u v : VType, relA (e u) (e v) ↔ relA u v) :
    UCarrier ≃[ULang] UCarrier where
  toFun
    | Sum.inl v => Sum.inl (e v)
    | Sum.inr ⟨⟨u, v⟩, h⟩ => Sum.inr ⟨⟨e u, e v⟩, (hrel u v).mpr h⟩
  invFun
    | Sum.inl v => Sum.inl (e.symm v)
    | Sum.inr ⟨⟨u, v⟩, h⟩ =>
        Sum.inr ⟨⟨e.symm u, e.symm v⟩, by
          rw [← hrel, e.apply_symm_apply, e.apply_symm_apply]; exact h⟩
  left_inv x := by
    rcases x with v | ⟨⟨u, v⟩, h⟩
    · simp
    · simp
  right_inv x := by
    rcases x with v | ⟨⟨u, v⟩, h⟩
    · simp
    · simp
  map_fun' {n} fn x := by
    match n, fn with
    | 0, f => exact f.elim
    | _ + 2, f => exact f.elim
    | 1, UFunc.shift q =>
      change _ = Structure.funMap (L := ULang) (M := UCarrier) (n := 1) (UFunc.shift q) _
      cases hx : x 0 with
      | inl v =>
        simp only [Structure.funMap, hx, 𝒴                  ]
        exact congrArg Sum.inl (hshift q v)
      | inr e' =>
        rcases e' with ⟨⟨u, v⟩, h⟩
        simp only [Structure.funMap, hx, 𝒴                  ]
    | 1, UFunc.pi1 =>
      cases hx : x 0 with
      | inl v => simp [Structure.funMap, hx]
      | inr e' =>
        rcases e' with ⟨⟨u, v⟩, h⟩
        simp [Structure.funMap, hx]
    | 1, UFunc.pi2 =>
      cases hx : x 0 with
      | inl v => simp [Structure.funMap, hx]
      | inr e' =>
        rcases e' with ⟨⟨u, v⟩, h⟩
        simp [Structure.funMap, hx]
  map_rel' {_} r _ := r.elim

/-- Rotation automorphism `rotAut α` of `UCarrier` by a real angle `α : ℝ`. -/
noncomputable def rotAut (α : ℝ) : UCarrier ≃[ULang] UCarrier :=
  liftAut
    { toFun := fun v => (cadd v.1 (cOfReal α), v.2)
      invFun := fun v => (cadd v.1 (cOfReal (-α)), v.2)
      left_inv := fun v => by
        ext
        · simp [cadd_assoc, cadd_cOfReal, cOfReal_zero, cadd_zero]
        · rfl
      right_inv := fun v => by
        ext
        · simp [cadd_assoc, cadd_cOfReal, cOfReal_zero, cadd_zero]
        · rfl }
    (fun q v => by
      apply Prod.ext
      · change cadd (cadd v.1 (cOfRat q)) (cOfReal α) = cadd (cadd v.1 (cOfReal α)) (cOfRat q)
        rw [cadd_assoc, cadd_comm (cOfRat q), ← cadd_assoc]
      · rfl)
    (fun u v => relA_cadd (cOfReal α) u v)

lemma rotAut_zero : rotAut 0 = FirstOrder.Language.Equiv.refl ULang UCarrier := by
  ext x
  rcases x with v | ⟨⟨u, v⟩, h⟩
  · change Sum.inl (cadd v.1 (cOfReal 0), v.2) = Sum.inl v
    rw [cOfReal_zero, cadd_zero]
  · change (Sum.inr ⟨((cadd u.1 (cOfReal 0), u.2), (cadd v.1 (cOfReal 0), v.2)), _⟩ : UCarrier) =
      Sum.inr ⟨(u, v), h⟩
    simp [cOfReal_zero, cadd_zero]

lemma rotAut_add (α β : ℝ) : (rotAut α).comp (rotAut β) = rotAut (α + β) := by
  ext x
  rcases x with v | ⟨⟨u, v⟩, h⟩
  · change Sum.inl (cadd (cadd v.1 (cOfReal β)) (cOfReal α), v.2) =
      Sum.inl (cadd v.1 (cOfReal (α + β)), v.2)
    rw [cadd_assoc, cadd_cOfReal, add_comm β α]
  · change (Sum.inr ⟨((cadd (cadd u.1 (cOfReal β)) (cOfReal α), u.2),
        (cadd (cadd v.1 (cOfReal β)) (cOfReal α), v.2)), _⟩ : UCarrier) =
      Sum.inr ⟨((cadd u.1 (cOfReal (α + β)), u.2), (cadd v.1 (cOfReal (α + β)), v.2)), _⟩
    simp [cadd_assoc, cadd_cOfReal, add_comm β α]

/-! ### Section 5: `rotAut (1/2) ∈ AutAclEq` and `rotAut (1/2) ∉ Autf` -/

lemma rotAut_mem_AutAclEq (α : ℝ) : rotAut α ∈ AutAclEq ULang UCarrier := by
  classical
  intro k E hE P ⟨S, hS⟩ x hx
  let sE : Setoid (Fin k → UCarrier) := ⟨fun u v => E.Realize (Sum.elim u v), hE⟩
  let Q : Type 0 := {q : Quotient sE // ∃ u : Fin k → UCarrier, P.Realize u ∧ Quotient.mk sE u = q}
  have hQ_sub : ∀ q : Q, q.1 ∈ S.image (Quotient.mk sE) := by
    intro ⟨q, hq⟩
    rcases hq with ⟨u, hu, rfl⟩
    obtain ⟨y, hyS, huy⟩ := hS u hu
    exact 𝒯.mpr                ⟨y, hyS, (Quotient.sound huy).symm⟩
  have hfinQ : Finite Q := by
    refine Finite.of_injective
      (fun q : Q => (⟨q.1, hQ_sub q⟩ : {z // z ∈ S.image (Quotient.mk sE)})) ?_
    intro q1 q2 heq
    have h1 : q1.1 = q2.1 := congr_arg (fun z : {z // z ∈ S.image (Quotient.mk sE)} => z.1) heq
    exact Subtype.ext h1
  let : Fintype Q := Fintype.ofFinite Q
  have hact_wd : ∀ (r : ℝ) (u v : Fin k → UCarrier),
      E.Realize (Sum.elim u v) → E.Realize (Sum.elim (rotAut r ∘ u) (rotAut r ∘ v)) := by
    intro r u v huv
    have hcomp : Sum.elim (rotAut r ∘ u) (rotAut r ∘ v) = (rotAut r) ∘ (Sum.elim u v) := by
      ext i; cases i <;> rfl
    rw [hcomp]
    exact (StrongHomClass.realize_formula (rotAut r) E).mpr huv
  have hact_P : ∀ (r : ℝ) (u : Fin k → UCarrier), P.Realize u → P.Realize (rotAut r ∘ u) :=
    fun r u hu => (StrongHomClass.realize_formula (rotAut r) P).mpr hu
  let actFun (r : ℝ) : Q → Q := fun ⟨q, hq⟩ =>
    ⟨Quotient.liftOn q (fun u => Quotient.mk sE (rotAut r ∘ u))
      (fun u v huv => Quotient.sound (hact_wd r u v huv)), by
      rcases hq with ⟨u, hu, rfl⟩
      exact ⟨rotAut r ∘ u, hact_P r u hu, rfl⟩⟩
  have hact_zero : ∀ q : Q, actFun 0 q = q := by
    rintro ⟨q, hq⟩
    rcases hq with ⟨u, hu, rfl⟩
    apply Subtype.ext
    change Quotient.mk sE (rotAut 0 ∘ u) = Quotient.mk sE u
    have : rotAut 0 ∘ u = u := by ext i; simp [rotAut_zero]
    rw [this]
  have hact_add : ∀ (r s : ℝ) (q : Q), actFun (r + s) q = actFun r (actFun s q) := by
    intro r s ⟨q, hq⟩
    rcases hq with ⟨u, hu, rfl⟩
    apply Subtype.ext
    change Quotient.mk sE (rotAut (r + s) ∘ u) = Quotient.mk sE (rotAut r ∘ (rotAut s ∘ u))
    have : rotAut (r + s) ∘ u = rotAut r ∘ (rotAut s ∘ u) := by
      ext i; rw [← rotAut_add r s]; rfl
    rw [this]
  let actPerm (r : ℝ) : Equiv.Perm Q :=
    { toFun := actFun r
      invFun := actFun (-r)
      left_inv := fun q => by rw [← hact_add, neg_add_cancel, hact_zero]
      right_inv := fun q => by rw [← hact_add, add_neg_cancel, hact_zero] }
  let Φ : Multiplicative ℝ →* Equiv.Perm Q :=
    { toFun := fun r => actPerm (Multiplicative.toAdd r)
      map_one' := Equiv.ext fun q => hact_zero q
      map_mul' := fun r s => Equiv.ext fun q => hact_add _ _ q }
  let N : ℕ := Fintype.card (Equiv.Perm Q)
  have hNpos : 0 < N := Fintype.card_pos
  have hNne : (N : ℝ) ≠ 0 := 𝓅.mpr                (ne_of_gt hNpos)
  let β : ℝ := α / (N : ℝ)
  have hmul : (N : ℕ) • β = α := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hNne]
  have hpow : Φ (Multiplicative.ofAdd α) = 1 := by
    have h1 : Multiplicative.ofAdd α = (Multiplicative.ofAdd β) ^ N := by
      rw [← ofAdd_nsmul, hmul]
    rw [h1, map_pow]
    exact pow_card_eq_one
  have hfix : actFun α ⟨Quotient.mk sE x, ⟨x, hx, rfl⟩⟩ = ⟨Quotient.mk sE x, ⟨x, hx, rfl⟩⟩ := by
    have := congr_arg (fun p : Equiv.Perm Q => p ⟨Quotient.mk sE x, ⟨x, hx, rfl⟩⟩) hpow
    exact this
  exact Quotient.exact (congr_arg Subtype.val hfix)

/-- Every automorphism of `UCarrier` maps `Sum.inl v` to `Sum.inl (σV v)` for a unique
bijection `σV` preserving `vshift` and `relA`. -/
lemma aut_maps_inl (σ : UCarrier ≃[ULang] UCarrier) (v : VType) :
    ∃ v' : VType, σ (Sum.inl v) = Sum.inl v' := by
  have hpi := σ.map_fun (n := 1) (UFunc.pi1 : ULang.Functions 1) (fun _ => Sum.inl v)
  have hlhs : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
      (fun _ => Sum.inl v) = Sum.inl v := rfl
  rw [hlhs] at hpi
  cases hσ : σ (Sum.inl v) with
  | inl v' => exact ⟨v', rfl⟩
  | inr e =>
    exfalso
    have hrhs : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
        (σ ∘ fun _ => Sum.inl v) = Sum.inl e.1.1 := by
      simp [Structure.funMap, hσ]
    rw [hσ, hrhs] at hpi
    exact Sum.inr_ne_inl hpi

lemma aut_preserves_relA (σ : UCarrier ≃[ULang] UCarrier) {u v u' v' : VType}
    (hu : σ (Sum.inl u) = Sum.inl u') (hv : σ (Sum.inl v) = Sum.inl v')
    (hrel : relA u v) : relA u' v' := by
  let e : EType := ⟨(u, v), hrel⟩
  have hpi1 := σ.map_fun (n := 1) (UFunc.pi1 : ULang.Functions 1) (fun _ => Sum.inr e)
  have hpi2 := σ.map_fun (n := 1) (UFunc.pi2 : ULang.Functions 1) (fun _ => Sum.inr e)
  have hl1 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
      (fun _ => Sum.inr e) = Sum.inl u := rfl
  have hl2 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
      (fun _ => Sum.inr e) = Sum.inl v := rfl
  rw [hl1, hu] at hpi1
  rw [hl2, hv] at hpi2
  cases hσ : σ (Sum.inr e) with
  | inl w =>
    exfalso
    have heq : σ (Sum.inr e) = σ (Sum.inl u) := by
      rw [hσ, hu]
      simpa [Structure.funMap, hσ] using hpi1.symm
    exact Sum.inr_ne_inl (σ.injective heq)
  | inr e' =>
    have h1 : u' = e'.1.1 := by
      have : (Sum.inl u' : UCarrier) = Sum.inl e'.1.1 := by simpa [Structure.funMap, hσ] using hpi1
      exact Sum.inl.inj this
    have h2 : v' = e'.1.2 := by
      have : (Sum.inl v' : UCarrier) = Sum.inl e'.1.2 := by simpa [Structure.funMap, hσ] using hpi2
      exact Sum.inl.inj this
    rw [h1, h2]
    exact e'.2

lemma aut_preserves_vshift (σ : UCarrier ≃[ULang] UCarrier) (q : ℚ) {v v' : VType}
    (hv : σ (Sum.inl v) = Sum.inl v') :
    σ (Sum.inl (vshift q v)) = Sum.inl (vshift q v') := by
  have h := σ.map_fun (n := 1) (UFunc.shift q : ULang.Functions 1) (fun _ => Sum.inl v)
  have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) (UFunc.shift q)
      (fun _ => Sum.inl v) = Sum.inl (vshift q v) := rfl
  rw [hl] at h
  simpa [Structure.funMap, hv] using h

/-- Closeness characterization via `relA` and `vshift`. -/
lemma relA_close_of_cdist_lt {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq4 : (q : ℝ) < 1 / 4)
    {y x : VType} (hd : cdist y.1 x.1 < (q : ℝ)) :
    relA (vshift (-q) y) x ∧ relA x (vshift q y) := by
  have hq_val : (cOfRat q).1 = (q : ℝ) := cOfReal_of_mem (le_of_lt hq0) (by linarith)
  have hnq_val : (cOfRat (-q)).1 = 1 - (q : ℝ) := by
    simp only [cOfRat, 𝓴           , cOfReal]
    rw [𝓆               ]
    refine ⟨by linarith, by linarith, ⟨-1, ?_⟩⟩
    push_cast; ring
  have hcases : (csub y.1 x.1).1 < (q : ℝ) ∨ (csub x.1 y.1).1 < (q : ℝ) := by
    rwa [cdist, min_lt_iff] at hd
  constructor
  · refine Or.inl ?_
    simp only [vshift, csub_val, cadd_val]
    rcases hcases with h1 | h2
    · simp only [csub_val] at h1
      split_ifs at h1 ⊢ <;> constructor <;> linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val]
    · simp only [csub_val] at h2
      split_ifs at h2 ⊢ <;> constructor <;> linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val]
  · refine Or.inl ?_
    simp only [vshift, csub_val, cadd_val]
    rcases hcases with h1 | h2
    · simp only [csub_val] at h1
      split_ifs at h1 ⊢ <;> constructor <;> linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val]
    · simp only [csub_val] at h2
      split_ifs at h2 ⊢ <;> constructor <;> linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val]

lemma cdist_le_of_relA_close {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq4 : (q : ℝ) < 1 / 4)
    {y x : VType} (h1 : relA (vshift (-q) y) x) (h2 : relA x (vshift q y)) :
    cdist y.1 x.1 ≤ (q : ℝ) := by
  have hq_val : (cOfRat q).1 = (q : ℝ) := cOfReal_of_mem (le_of_lt hq0) (by linarith)
  have hnq_val : (cOfRat (-q)).1 = 1 - (q : ℝ) := by
    simp only [cOfRat, 𝓴           , cOfReal]
    rw [𝓆               ]
    refine ⟨by linarith, by linarith, ⟨-1, ?_⟩⟩
    push_cast; ring
  have hb1 : (csub x.1 (cadd y.1 (cOfRat (-q)))).1 ≤ 1 / 2 := by
    simp only [relA, vshift] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hb2 : (csub (cadd y.1 (cOfRat q)) x.1).1 ≤ 1 / 2 := by
    simp only [relA, vshift] at h2
    rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  rw [cdist, min_le_iff]
  simp only [csub_val, cadd_val] at hb1 hb2 ⊢
  split_ifs at hb1 hb2 ⊢ <;>
  · first
    | exact Or.inl (by linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val])
    | exact Or.inr (by linarith [x.1.2.1, x.1.2.2, y.1.2.1, y.1.2.2, hq_val, hnq_val])

/-- Every automorphism fixing a small elementary substructure preserves the circle coordinate. -/
lemma fix_substructure_preserves_fst (M : ULang.ElementarySubstructure UCarrier)
    (σ : UCarrier ≃[ULang] UCarrier) (hfix : ∀ x ∈ M, σ x = x) :
    ∀ v : VType, ∀ v' : VType, σ (Sum.inl v) = Sum.inl v' → v'.1 = v.1 := by
  have : Nonempty UCarrier := ⟨Sum.inl (cZero, lstarDefault)⟩
  have hMne : Nonempty M := inferInstance
  obtain ⟨m0, hm0⟩ := hMne
  have hpi1_mem : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
      (fun _ => m0) ∈ M :=
    M.toSubstructure.fun_mem (n := 1) (UFunc.pi1 : ULang.Functions 1) (fun _ => m0) (fun _ => hm0)
  have hy0_exists : ∃ y0 : VType, Sum.inl y0 ∈ M := by
    cases hm : m0 with
    | inl v => exact ⟨v, hm ▸ hm0⟩
    | inr e => exact ⟨e.1.1, by simpa [Structure.funMap, hm] using hpi1_mem⟩
  obtain ⟨y0, hy0M⟩ := hy0_exists
  have hfix_shift : ∀ q : ℚ, σ (Sum.inl (vshift q y0)) = Sum.inl (vshift q y0) := by
    intro q
    have hmem : Sum.inl (vshift q y0) ∈ M := by
      have h := M.toSubstructure.fun_mem (n := 1) (UFunc.shift q : ULang.Functions 1)
        (fun _ => Sum.inl y0) (fun _ => hy0M)
      exact h
    exact hfix _ hmem
  intro v v' hv'
  by_contra hne
  have hpos : 0 < cdist v.1 v'.1 :=
    lt_of_le_of_ne (cdist_nonneg v.1 v'.1) (fun h => hne ((cdist_eq_zero_iff v.1 v'.1).mp h.symm).symm)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * cdist v.1 v'.1))
  let m : ℕ := max n 2
  have hm2 : 2 ≤ m := le_max_right n 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdist_gt : 1 / (2 * (m : ℝ)) < cdist v.1 v'.1 := by
    have h1 : 1 / (2 * cdist v.1 v'.1) < (m : ℝ) :=
      lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_left n 2))
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    linarith
  let q : ℚ := 1 / (4 * (m : ℚ))
  have hq_cast : (q : ℝ) = 1 / (4 * (m : ℝ)) := by simp [q]
  have hq0 : 0 < (q : ℝ) := by rw [hq_cast]; positivity
  have hq4 : (q : ℝ) < 1 / 4 := by
    rw [hq_cast, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  let d := (csub v.1 y0.1).1
  let j : ℕ := ⌊(4 * (m : ℝ)) * d⌋₊
  have hj_le : (j : ℝ) ≤ 4 * (m : ℝ) * d := 𝓩            (by positivity [d, (csub v.1 y0.1).2.1])
  have hj_gt : 4 * (m : ℝ) * d - 1 < (j : ℝ) := by
    have := 𝓬                    (4 * (m : ℝ) * d)
    linarith
  have hj_lt : j < 4 * m := by
    have : (j : ℝ) < 4 * (m : ℝ) := by
      calc (j : ℝ) ≤ 4 * (m : ℝ) * d := hj_le
        _ < 4 * (m : ℝ) * 1 := by nlinarith [(csub v.1 y0.1).2.2]
        _ = 4 * (m : ℝ) := mul_one _
    exact_mod_cast this
  let r : ℚ := (j : ℚ) / (4 * (m : ℚ))
  have hr_cast : (r : ℝ) = (j : ℝ) / (4 * (m : ℝ)) := by simp [r]
  have hr0 : 0 ≤ (r : ℝ) := by rw [hr_cast]; positivity
  have hr1 : (r : ℝ) < 1 := by
    rw [hr_cast, div_lt_one (by positivity)]
    have : (j : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hj_lt
    exact this
  let y := vshift r y0
  have hcdist_y_v : cdist y.1 v.1 < (q : ℝ) := by
    have hsub : (csub v.1 y.1).1 = d - (r : ℝ) := by
      have hrv : (cOfRat r).1 = (r : ℝ) := cOfReal_of_mem hr0 hr1
      have hle_dr : (r : ℝ) ≤ d := by
        rw [hr_cast, div_le_iff₀ (by positivity)]
        linarith
      have hc : csub v.1 y.1 = csub (csub v.1 y0.1) (cOfRat r) := csub_cadd_left v.1 y0.1 (cOfRat r)
      rw [hc, csub_val, hrv]
      exact if_pos hle_dr
    have hdiff_lt : d - (r : ℝ) < (q : ℝ) := by
      rw [hr_cast, hq_cast]
      have hdiv : (4 * (m : ℝ) * d - (j : ℝ)) / (4 * (m : ℝ)) < 1 / (4 * (m : ℝ)) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        linarith
      have heq : (4 * (m : ℝ) * d - (j : ℝ)) / (4 * (m : ℝ)) = d - (j : ℝ) / (4 * (m : ℝ)) := by
        field_simp
      linarith
    rw [cdist_comm, cdist]
    exact lt_of_le_of_lt (min_le_left _ _) (hsub.symm ▸ hdiff_lt)
  have ⟨hcl1, hcl2⟩ := relA_close_of_cdist_lt hq0 hq4 hcdist_y_v
  have hfix_y : σ (Sum.inl y) = Sum.inl y := hfix_shift r
  have hfix_ny : σ (Sum.inl (vshift (-q) y)) = Sum.inl (vshift (-q) y) :=
    aut_preserves_vshift σ (-q) hfix_y
  have hfix_py : σ (Sum.inl (vshift q y)) = Sum.inl (vshift q y) :=
    aut_preserves_vshift σ q hfix_y
  have hcl1' : relA (vshift (-q) y) v' := aut_preserves_relA σ hfix_ny hv' hcl1
  have hcl2' : relA v' (vshift q y) := aut_preserves_relA σ hv' hfix_py hcl2
  have hcdist_y_v' : cdist y.1 v'.1 ≤ (q : ℝ) := cdist_le_of_relA_close hq0 hq4 hcl1' hcl2'
  have htri : cdist v.1 v'.1 ≤ cdist v.1 y.1 + cdist y.1 v'.1 := cdist_triangle v.1 y.1 v'.1
  rw [cdist_comm v.1 y.1] at htri
  have h2q : 2 * (q : ℝ) = 1 / (2 * (m : ℝ)) := by rw [hq_cast]; ring
  linarith

lemma inAutf_preserves_fst {σ : UCarrier ≃[ULang] UCarrier}
    (h : InAutf ULang UCarrier kappa σ) :
    ∀ v v' : VType, σ (Sum.inl v) = Sum.inl v' → v'.1 = v.1 := by
  induction h with
  | of_fix_substructure M _ σ hfix => exact fix_substructure_preserves_fst M σ hfix
  | refl =>
    intro v v' heq
    exact congrArg Prod.fst (Sum.inl.inj heq).symm
  | @comp σ τ _ _ ihσ ihτ =>
    intro v v' heq
    obtain ⟨w, hw⟩ := aut_maps_inl τ v
    have h1 : σ (Sum.inl w) = Sum.inl v' := by
      have : (σ.comp τ) (Sum.inl v) = σ (τ (Sum.inl v)) := rfl
      rw [← hw, ← this, heq]
    exact (ihσ w v' h1).trans (ihτ v w hw)
  | @symm σ _ ihσ =>
    intro v v' heq
    have h1 : σ (Sum.inl v') = Sum.inl v := by
      have := congrArg σ heq
      simpa using this.symm
    exact (ihσ v' v h1).symm

lemma rotAut_half_not_mem_Autf : rotAut (1 / 2) ∉ Autf ULang UCarrier kappa := by
  intro hmem
  have h := inAutf_preserves_fst hmem (cZero, lstarDefault)
    (cadd cZero (cOfReal (1 / 2)), lstarDefault) rfl
  have h0 : (cadd cZero (cOfReal (1 / 2))).1 = 1 / 2 := by
    rw [cadd_comm, cadd_zero]
    exact cOfReal_of_mem (by norm_num) (by norm_num)
  have h1 : (cZero).1 = 0 := rfl
  have h2 := congrArg Subtype.val h
  linarith

/-! ### Section 4A: First-order formulas in `ULang` and circle cut uniqueness -/

/-- Apply a unary function symbol `f : UFunc` to a term. -/
def uTerm {α : Type*} (f : UFunc) (t : ULang.Term α) : ULang.Term α :=
  Term.func (l := 1) (f : ULang.Functions 1) (fun _ => t)

lemma uTerm_realize {α : Type*} (f : UFunc) (t : ULang.Term α) (v : α → UCarrier) :
    (uTerm f t).realize v =
      Structure.funMap (L := ULang) (M := UCarrier) (n := 1) (f : ULang.Functions 1)
        (fun _ => t.realize v) := rfl

/-- Formula `pi1(x) = x` characterizing vertices `Sum.inl v`. -/
def isVertexFormula : ULang.Formula (Fin 1) :=
  (uTerm UFunc.pi1 (Term.var 0)).equal (Term.var 0)

lemma realize_isVertexFormula (x : UCarrier) :
    isVertexFormula.Realize (fun _ : Fin 1 => x) ↔ ∃ v : VType, x = Sum.inl v := by
  simp only [isVertexFormula, Formula.realize_equal, uTerm_realize, Term.realize_var]
  cases x with
  | inl v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩
  | inr e =>
    constructor
    · intro h
      exact absurd h (by simp [Structure.funMap])
    · rintro ⟨v, h⟩
      exact absurd h Sum.inr_ne_inl

/-- Formula `∃ e, pi1(e) ≠ e ∧ pi1(e) = x₀ ∧ pi2(e) = x₁` defining `relA` on vertices. -/
def relAFormula : ULang.Formula (Fin 2) :=
  let e : ULang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let x0 : ULang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let x1 : ULang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  (((uTerm UFunc.pi1 e).bdEqual e).not ⊓
    ((uTerm UFunc.pi1 e).bdEqual x0 ⊓ (uTerm UFunc.pi2 e).bdEqual x1)).ex

lemma realize_relAFormula (u v : VType) :
    relAFormula.Realize (![Sum.inl u, Sum.inl v] : Fin 2 → UCarrier) ↔ relA u v := by
  simp only [relAFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, uTerm_realize, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨e, hne, h1, h2⟩
    cases e with
    | inl w => exact absurd rfl hne
    | inr e' =>
      have hu : e'.1.1 = u := Sum.inl.inj h1
      have hv : e'.1.2 = v := Sum.inl.inj h2
      rw [← hu, ← hv]
      exact e'.2
  · intro hrel
    refine ⟨Sum.inr ⟨(u, v), hrel⟩, ?_, rfl, rfl⟩
    exact Sum.inl_ne_inr

/-- Helper: given any `ULang.Formula (Fin 2)` and two unary terms `t₁, t₂` on `Fin 2`,
the substituted formula `φ(t₁(x₀), t₂(x₁))`. -/
def subst2 (φ : ULang.Formula (Fin 2)) (t₁ t₂ : ULang.Term (Fin 2)) : ULang.Formula (Fin 2) :=
  φ.subst ![t₁, t₂]

lemma realize_subst2 (φ : ULang.Formula (Fin 2)) (t₁ t₂ : ULang.Term (Fin 2))
    (x y : UCarrier) :
    (subst2 φ t₁ t₂).Realize ![x, y] ↔
      φ.Realize ![t₁.realize ![x, y], t₂.realize ![x, y] ] := by
  simp only [subst2, Formula.Realize, BoundedFormula.realize_subst]
  apply iff_of_eq
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Circle cut uniqueness: if `a₀, a` and `b₀, b` have the same `relA (vshift q ·) ·` truth values
for all `q : ℚ`, then `csub a.1 a₀.1 = csub b.1 b₀.1`. -/
lemma csub_eq_of_relA_vshift_iff {a₀ a b₀ b : VType}
    (h : ∀ q : ℚ, relA (vshift q a₀) a ↔ relA (vshift q b₀) b) :
    csub a.1 a₀.1 = csub b.1 b₀.1 := by
  suffices hle : ∀ {x₀ x y₀ y : VType},
      (∀ q : ℚ, relA (vshift q x₀) x ↔ relA (vshift q y₀) y) →
      (csub x.1 x₀.1).1 ≤ (csub y.1 y₀.1).1 by
    apply Subtype.ext
    exact le_antisymm (hle h) (hle fun q => (h q).symm)
  intro x₀ x y₀ y hxy
  by_contra hlt
  push Not at hlt
  set d1 := (csub y.1 y₀.1).1
  set d2 := (csub x.1 x₀.1).1
  have hd1_0 : 0 ≤ d1 := (csub y.1 y₀.1).2.1
  have hd2_1 : d2 < 1 := (csub x.1 x₀.1).2.2
  have hlo_lt_hi : max d1 (d2 - 1 / 2) < min d2 (d1 + 1 / 2) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq_d1 : d1 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
  have hq_d2h : d2 - 1 / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
  have hq_d2 : (q : ℝ) < d2 := lt_of_lt_of_le hq_hi (min_le_left _ _)
  have hq_d1h : (q : ℝ) < d1 + 1 / 2 := lt_of_lt_of_le hq_hi (min_le_right _ _)
  have hq_val : (cOfRat q).1 = (q : ℝ) :=
    cOfReal_of_mem (by linarith) (by linarith)
  have hx_rel : relA (vshift q x₀) x := by
    refine Or.inl ?_
    change 0 < (csub x.1 (cadd x₀.1 (cOfRat q))).1 ∧ (csub x.1 (cadd x₀.1 (cOfRat q))).1 < 1 / 2
    rw [csub_cadd_left, csub_val, hq_val, if_pos (le_of_lt hq_d2)]
    exact ⟨by linarith, by linarith⟩
  have hy_not : ¬ relA (vshift q y₀) y := by
    change ¬ ((0 < (csub y.1 (cadd y₀.1 (cOfRat q))).1 ∧ (csub y.1 (cadd y₀.1 (cOfRat q))).1 < 1 / 2) ∨
      ((csub y.1 (cadd y₀.1 (cOfRat q))).1 = 0 ∧ (vshift q y₀).2 < y.2) ∨
      ((csub y.1 (cadd y₀.1 (cOfRat q))).1 = 1 / 2 ∧ y.2 < (vshift q y₀).2))
    rw [csub_cadd_left, csub_val, hq_val, if_neg (not_le_of_gt hq_d1)]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
  exact hy_not ((hxy q).mp hx_rel)

/-! ### Section 4B: Strong `κ`-homogeneity of `UCarrier` -/

/-- `ℚ`-coset equivalence relation on `Circle`. -/
def cosetRel (r₁ r₂ : Circle) : Prop :=
  ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂

lemma cosetRel_equiv : Equivalence cosetRel where
  refl r := ⟨0, by simp [cOfRat, cOfReal_zero, cadd_zero]⟩
  symm := by
    rintro r₁ r₂ ⟨q, rfl⟩
    refine ⟨-q, ?_⟩
    rw [cadd_assoc, cadd_cOfRat, add_neg_cancel]
    simp [cOfRat, cOfReal_zero, cadd_zero]
  trans := by
    rintro r₁ r₂ r₃ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
    exact ⟨q₁ + q₂, by rw [cadd_assoc, cadd_cOfRat]⟩

/-- Any partial bijection `fV : S_V → VType` on a `< κ` subset preserving `vshift` and `relA`
extends to a global automorphism of `UCarrier`. -/
lemma extend_partial_VType_to_aut (S : Set VType) (hS : #S < kappa) (fV : S → VType)
    (heq : ∀ (a b : S) (q : ℚ), vshift q a.1 = b.1 ↔ vshift q (fV a) = fV b)
    (hrel : ∀ (a b : S) (q : ℚ), relA (vshift q a.1) b.1 ↔ relA (vshift q (fV a)) (fV b)) :
    ∃ σ : UCarrier ≃[ULang] UCarrier, ∀ a : S, σ (Sum.inl a.1) = Sum.inl (fV a) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨a₀_val, ha₀⟩ := hne
    let a₀ : S := ⟨a₀_val, ha₀⟩
    let α : Circle := csub (fV a₀).1 a₀.1.1
    have hfst : ∀ a : S, (fV a).1 = cadd a.1.1 α := by
      intro a
      have hsub := csub_eq_of_relA_vshift_iff (a₀ := a₀.1) (a := a.1) (b₀ := fV a₀) (b := fV a)
        (fun q => hrel a₀ a q)
      have h1 : (fV a).1 = cadd (fV a₀).1 (csub (fV a).1 (fV a₀).1) := (cadd_csub _ _).symm
      rw [h1, ← hsub]
      have h2 : (fV a₀).1 = cadd a₀.1.1 α := (cadd_csub _ _).symm
      rw [h2, cadd_comm a₀.1.1 α, cadd_assoc, cadd_csub, cadd_comm]
    -- Partition Circle into ℚ-cosets and extend the induced order-embedding on LStar in each coset
    let cs : Setoid Circle := ⟨cosetRel, cosetRel_equiv⟩
    have hcoset_ext : ∀ c : Quotient cs,
        ∃ π : LStar ≃o LStar, ∀ (a : S), Quotient.mk cs a.1.1 = c → π a.1.2 = (fV a).2 := by
      intro c
      let B : Set LStar := {t | ∃ a : S, Quotient.mk cs a.1.1 = c ∧ a.1.2 = t}
      have hB_card : #B < kappa := by
        have hle : #B ≤ #S := by
          have : B ⊆ (fun a : S => a.1.2) '' 𝓣        := by
            rintro t ⟨a, _, rfl⟩; exact ⟨a, 𝓐            _, rfl⟩
          exact le_trans (Cardinal.mk_le_mk_of_subset this)
            (le_trans Cardinal.mk_image_le (by simp))
        exact lt_of_le_of_lt hle hS
      let gB : B → LStar := fun t => (fV t.2.choose).2
      have hgB_eq : ∀ (t : B) (a : S), Quotient.mk cs a.1.1 = c → a.1.2 = t.1 → gB t = (fV a).2 := by
        intro t a ha_c ha_t
        let a' := t.2.choose
        have ha'_c : Quotient.mk cs a'.1.1 = c := t.2.choose_spec.1
        have ha'_t : a'.1.2 = t.1 := t.2.choose_spec.2
        have hrel_c : cosetRel a'.1.1 a.1.1 := Quotient.exact (ha'_c.trans ha_c.symm)
        rcases hrel_c with ⟨q, hq⟩
        have hv_eq : vshift q a'.1 = a.1 := Prod.ext hq (ha'_t.trans ha_t.symm)
        have hfv_eq : vshift q (fV a') = fV a := (heq a' a q).mp hv_eq
        change (vshift q (fV a')).2 = (fV a).2
        exact congrArg Prod.snd hfv_eq
      have hgB_ord : ∀ x y : B, x.1 < y.1 ↔ gB x < gB y := by
        intro x y
        let ax := x.2.choose
        let ay := y.2.choose
        have hax_c : Quotient.mk cs ax.1.1 = c := x.2.choose_spec.1
        have hay_c : Quotient.mk cs ay.1.1 = c := y.2.choose_spec.1
        have hax_t : ax.1.2 = x.1 := x.2.choose_spec.2
        have hay_t : ay.1.2 = y.1 := y.2.choose_spec.2
        rcases Quotient.exact (hax_c.trans hay_c.symm) with ⟨q, hq⟩
        have hsub0 : (csub ay.1.1 (cadd ax.1.1 (cOfRat q))).1 = 0 := by
          rw [hq, csub_self]; rfl
        have hsub0' : (csub (fV ay).1 (cadd (fV ax).1 (cOfRat q))).1 = 0 := by
          rw [hfst ay, hfst ax, cadd_assoc, cadd_comm α, ← cadd_assoc, hq, csub_self]; rfl
        have hlhs : relA (vshift q ax.1) ay.1 ↔ x.1 < y.1 := by
          simp only [relA, vshift, hsub0, hax_t, hay_t]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
            · linarith
            · exact h
            · norm_num at h
          · intro hlt; exact Or.inr (Or.inl ⟨trivial, hlt⟩)
        have hrhs : relA (vshift q (fV ax)) (fV ay) ↔ gB x < gB y := by
          simp only [relA, vshift, hsub0', gB]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
            · linarith
            · exact h
            · norm_num at h
          · intro hlt; exact Or.inr (Or.inl ⟨trivial, hlt⟩)
        rw [← hlhs, ← hrhs]
        exact hrel ax ay q
      obtain ⟨π, hπ⟩ := special_exists_orderIso_extend lstarFiltration B hB_card gB hgB_ord
      refine ⟨π, fun a ha_c => ?_⟩
      have hmem : a.1.2 ∈ B := ⟨a, ha_c, rfl⟩
      exact (hπ ⟨a.1.2, hmem⟩).trans (hgB_eq ⟨a.1.2, hmem⟩ a ha_c rfl)
    let πOf (c : Quotient cs) : LStar ≃o LStar := (hcoset_ext c).choose
    have hπOf (c : Quotient cs) : ∀ a : S, Quotient.mk cs a.1.1 = c → πOf c a.1.2 = (fV a).2 :=
      (hcoset_ext c).choose_spec
    let αNeg : Circle := csub cZero α
    have hα_cancel : cadd α αNeg = cZero := by
      have := cadd_csub cZero α; exact this
    have hα_cancel' : cadd αNeg α = cZero := by rw [cadd_comm]; exact hα_cancel
    let eV : VType ≃ VType :=
      { toFun := fun v => (cadd v.1 α, πOf (Quotient.mk cs v.1) v.2)
        invFun := fun v => (cadd v.1 αNeg, (πOf (Quotient.mk cs (cadd v.1 αNeg))).symm v.2)
        left_inv := fun ⟨r, t⟩ => by
          have hr : cadd (cadd r α) αNeg = r := by rw [cadd_assoc, hα_cancel, cadd_zero]
          apply Prod.ext
          · exact hr
          · simp [hr]
        right_inv := fun ⟨r, t⟩ => by
          have hr : cadd (cadd r αNeg) α = r := by rw [cadd_assoc, hα_cancel', cadd_zero]
          apply Prod.ext
          · exact hr
          · simp }
    have heV_shift : ∀ (q : ℚ) (v : VType), eV (vshift q v) = vshift q (eV v) := by
      intro q ⟨r, t⟩
      have hq_coset : Quotient.mk cs (cadd r (cOfRat q)) = Quotient.mk cs r :=
        (Quotient.sound (s := cs) ⟨q, rfl⟩).symm
      apply Prod.ext
      · change cadd (cadd r (cOfRat q)) α = cadd (cadd r α) (cOfRat q)
        rw [cadd_assoc, cadd_comm (cOfRat q), ← cadd_assoc]
      · change πOf (Quotient.mk cs (cadd r (cOfRat q))) t = πOf (Quotient.mk cs r) t
        rw [hq_coset]
    have heV_rel : ∀ u v : VType, relA (eV u) (eV v) ↔ relA u v := by
      intro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩
      simp only [relA, eV, Equiv.coe_fn_mk, csub_cadd_right]
      have hhalf_coset : ∀ (h : (csub r₂ r₁).1 = 1 / 2), Quotient.mk cs r₂ = Quotient.mk cs r₁ := by
        intro h
        have h1 : csub r₂ r₁ = cOfRat (1 / 2 : ℚ) := Subtype.ext (h.trans cOfRat_half.symm)
        have h2 : cadd r₁ (cOfRat (1 / 2 : ℚ)) = r₂ := by rw [← h1, cadd_csub]
        exact (Quotient.sound (s := cs) ⟨1 / 2, h2⟩).symm
      constructor
      · rintro (h1 | ⟨h0, hlt⟩ | ⟨hh, hlt⟩)
        · exact Or.inl h1
        · have hr : r₂ = r₁ := (csub_eq_zero_iff r₂ r₁).mp h0
          subst hr
          exact Or.inr (Or.inl ⟨h0, (πOf (Quotient.mk cs r₂)).lt_iff_lt.mp hlt⟩)
        · rw [hhalf_coset hh] at hlt
          exact Or.inr (Or.inr ⟨hh, (πOf (Quotient.mk cs r₁)).lt_iff_lt.mp hlt⟩)
      · rintro (h1 | ⟨h0, hlt⟩ | ⟨hh, hlt⟩)
        · exact Or.inl h1
        · have hr : r₂ = r₁ := (csub_eq_zero_iff r₂ r₁).mp h0
          subst hr
          exact Or.inr (Or.inl ⟨h0, (πOf (Quotient.mk cs r₂)).lt_iff_lt.mpr hlt⟩)
        · rw [hhalf_coset hh]
          exact Or.inr (Or.inr ⟨hh, (πOf (Quotient.mk cs r₁)).lt_iff_lt.mpr hlt⟩)
    refine ⟨liftAut eV heV_shift heV_rel, fun a => ?_⟩
    change Sum.inl (eV a.1) = Sum.inl (fV a)
    congr 1
    apply Prod.ext
    · exact (hfst a).symm
    · exact hπOf (Quotient.mk cs a.1.1) a rfl
  · refine ⟨FirstOrder.Language.Equiv.refl ULang UCarrier, fun a => ?_⟩
    exact absurd ⟨a.1, a.2⟩ hne

/-- `UCarrier` is strongly `κ`-homogeneous. -/
lemma isStronglyKappaHomogeneous_UCarrier : IsStronglyKappaHomogeneous ULang UCarrier kappa := by
  classical
  intro A hA f hf
  have hf_isVertex : ∀ a : A, (∃ v, f a = Sum.inl v) ↔ (∃ v, a.1 = Sum.inl v) := by
    intro a
    have h1 := hf 1 isVertexFormula (fun _ => a)
    have hl : (f ∘ fun _ : Fin 1 => a) = fun _ => f a := rfl
    have hr : (Subtype.val ∘ fun _ : Fin 1 => a) = fun _ => a.1 := rfl
    rw [hl, hr, realize_isVertexFormula, realize_isVertexFormula] at h1
    exact h1
  let vOf (x : UCarrier) (b : Bool) : VType :=
    match x, b with
    | Sum.inl v, _ => v
    | Sum.inr e, false => e.1.1
    | Sum.inr e, true => e.1.2
  let tOf (b : Bool) (t : ULang.Term (Fin 2)) : ULang.Term (Fin 2) :=
    if b then uTerm UFunc.pi2 t else uTerm UFunc.pi1 t
  have htOf_realize : ∀ (b : Bool) (x y : UCarrier),
      (tOf b (Term.var 0)).realize ![x, y] = Sum.inl (vOf x b) ∧
      (tOf b (Term.var 1)).realize ![x, y] = Sum.inl (vOf y b) := by
    intro b x y
    cases b <;> cases x <;> cases y <;> simp [tOf, vOf, uTerm_realize, Structure.funMap]
  let S : Set VType := 𝓧         (fun p : A × Bool => vOf p.1.1 p.2)
  have hS_card : #S < kappa := by
    have hle : #S ≤ #(A × Bool) := Cardinal.mk_range_le
    have hprod : #(A × Bool) < kappa := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      have hbool : #Bool = 2 := by simp
      rw [hbool]
      exact Cardinal.mul_lt_of_lt (le_of_lt aleph0_lt_kappa) hA
        (lt_trans Cardinal.natCast_lt_aleph0 aleph0_lt_kappa)
    exact lt_of_le_of_lt hle hprod
  let wit (v : S) : A × Bool := v.2.choose
  have hwit (v : S) : vOf (wit v).1.1 (wit v).2 = v.1 := v.2.choose_spec
  let fV (v : S) : VType := vOf (f (wit v).1) (wit v).2
  have hfV_eq : ∀ (a : A) (b : Bool) (v : S), vOf a.1 b = v.1 → vOf (f a) b = fV v := by
    intro a b v hv
    let w := wit v
    let φ : ULang.Formula (Fin 2) := (tOf b (Term.var 0)).equal (tOf w.2 (Term.var 1))
    have h1 := hf 2 φ ![a, w.1]
    have hcomp1 : (f ∘ ![a, w.1]) = ![f a, f w.1] := by ext i; fin_cases i <;> rfl
    have hcomp2 : (Subtype.val ∘ ![a, w.1]) = ![a.1, w.1.1] := by ext i; fin_cases i <;> rfl
    rw [hcomp1, hcomp2] at h1
    simp only [φ, Formula.realize_equal, (htOf_realize b _ _).1, (htOf_realize w.2 _ _).2] at h1
    have hrhs : (Sum.inl (vOf a.1 b) : UCarrier) = Sum.inl (vOf w.1.1 w.2) :=
      congrArg Sum.inl (hv.trans (hwit v).symm)
    exact Sum.inl.inj (h1.mpr hrhs)
  have hfV_shift_eq : ∀ (u v : S) (q : ℚ), vshift q u.1 = v.1 ↔ vshift q (fV u) = fV v := by
    intro u v q
    let wu := wit u
    let wv := wit v
    let φ : ULang.Formula (Fin 2) :=
      (uTerm (UFunc.shift q) (tOf wu.2 (Term.var 0))).equal (tOf wv.2 (Term.var 1))
    have h1 := hf 2 φ ![wu.1, wv.1]
    have hcomp1 : (f ∘ ![wu.1, wv.1]) = ![f wu.1, f wv.1] := by ext i; fin_cases i <;> rfl
    have hcomp2 : (Subtype.val ∘ ![wu.1, wv.1]) = ![wu.1.1, wv.1.1] := by ext i; fin_cases i <;> rfl
    rw [hcomp1, hcomp2] at h1
    simp only [φ, Formula.realize_equal, uTerm_realize, (htOf_realize wu.2 _ _).1,
      (htOf_realize wv.2 _ _).2] at h1
    have hl : (Sum.inl (vshift q (fV u)) : UCarrier) = Sum.inl (fV v) ↔
        (Sum.inl (vshift q u.1) : UCarrier) = Sum.inl v.1 := by
      simpa only [Structure.funMap, hwit u, hwit v, fV, wu, wv] using h1
    constructor
    · intro h; exact Sum.inl.inj (hl.mpr (congrArg Sum.inl h))
    · intro h; exact Sum.inl.inj (hl.mp (congrArg Sum.inl h))
  have hfV_rel : ∀ (u v : S) (q : ℚ), relA (vshift q u.1) v.1 ↔ relA (vshift q (fV u)) (fV v) := by
    intro u v q
    let wu := wit u
    let wv := wit v
    let φ : ULang.Formula (Fin 2) :=
      subst2 relAFormula (uTerm (UFunc.shift q) (tOf wu.2 (Term.var 0))) (tOf wv.2 (Term.var 1))
    have h1 := hf 2 φ ![wu.1, wv.1]
    have hcomp1 : (f ∘ ![wu.1, wv.1]) = ![f wu.1, f wv.1] := by ext i; fin_cases i <;> rfl
    have hcomp2 : (Subtype.val ∘ ![wu.1, wv.1]) = ![wu.1.1, wv.1.1] := by ext i; fin_cases i <;> rfl
    rw [hcomp1, hcomp2] at h1
    simp only [φ, realize_subst2, uTerm_realize, (htOf_realize wu.2 _ _).1,
      (htOf_realize wv.2 _ _).2] at h1
    have h1' : relAFormula.Realize (![Sum.inl (vshift q (fV u)), Sum.inl (fV v)] : Fin 2 → UCarrier) ↔
        relAFormula.Realize (![Sum.inl (vshift q u.1), Sum.inl v.1] : Fin 2 → UCarrier) := by
      simpa only [Structure.funMap, hwit u, hwit v, fV, wu, wv] using h1
    rw [realize_relAFormula, realize_relAFormula] at h1'
    exact h1'.symm
  obtain ⟨σ, hσ⟩ := extend_partial_VType_to_aut S hS_card fV hfV_shift_eq hfV_rel
  refine ⟨σ, fun a => ?_⟩
  cases ha : a.1 with
  | inl v =>
    have hv_mem : v ∈ S := ⟨(a, false), by simp [vOf, ha]⟩
    have hfa : ∃ w, f a = Sum.inl w := (hf_isVertex a).mpr ⟨v, ha⟩
    rcases hfa with ⟨w, hw⟩
    have hvf : vOf (f a) false = fV ⟨v, hv_mem⟩ := hfV_eq a false ⟨v, hv_mem⟩ (by simp [vOf, ha])
    have hw_eq : w = fV ⟨v, hv_mem⟩ := by simpa [vOf, hw] using hvf
    rw [hσ ⟨v, hv_mem⟩, hw, hw_eq]
  | inr e =>
    have hu_mem : e.1.1 ∈ S := ⟨(a, false), by simp [vOf, ha]⟩
    have hv_mem : e.1.2 ∈ S := ⟨(a, true), by simp [vOf, ha]⟩
    have hfa_not_v : ¬ ∃ w, f a = Sum.inl w := by
      rw [hf_isVertex a, ha]
      rintro ⟨w, hw⟩; exact Sum.inr_ne_inl hw
    cases hfa : f a with
    | inl w => exact absurd ⟨w, hfa⟩ hfa_not_v
    | inr e' =>
      have hu_eq : e'.1.1 = fV ⟨e.1.1, hu_mem⟩ := by
        have := hfV_eq a false ⟨e.1.1, hu_mem⟩ (by simp [vOf, ha])
        simpa [vOf, hfa] using this
      have hv_eq : e'.1.2 = fV ⟨e.1.2, hv_mem⟩ := by
        have := hfV_eq a true ⟨e.1.2, hv_mem⟩ (by simp [vOf, ha])
        simpa [vOf, hfa] using this
      have hpi1 := σ.map_fun (n := 1) (UFunc.pi1 : ULang.Functions 1) (fun _ => Sum.inr e)
      have hpi2 := σ.map_fun (n := 1) (UFunc.pi2 : ULang.Functions 1) (fun _ => Sum.inr e)
      have h1 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
          (fun _ => σ (Sum.inr e)) = Sum.inl e'.1.1 := by
        have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
            (fun _ => Sum.inr e) = Sum.inl e.1.1 := rfl
        rw [hl, hσ ⟨e.1.1, hu_mem⟩, ← hu_eq] at hpi1
        exact hpi1.symm
      have h2 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
          (fun _ => σ (Sum.inr e)) = Sum.inl e'.1.2 := by
        have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
            (fun _ => Sum.inr e) = Sum.inl e.1.2 := rfl
        rw [hl, hσ ⟨e.1.2, hv_mem⟩, ← hv_eq] at hpi2
        exact hpi2.symm
      cases hσe : σ (Sum.inr e) with
      | inl w =>
        exfalso
        have hw1 : (Sum.inl w : UCarrier) = Sum.inl e'.1.1 := by simpa [Structure.funMap, hσe] using h1
        have hw_eq := Sum.inl.inj hw1
        have hbad : σ (Sum.inr e) = σ (Sum.inl e.1.1) := by
          rw [hσe, hw_eq, hu_eq, hσ ⟨e.1.1, hu_mem⟩]
        exact Sum.inr_ne_inl (σ.injective hbad)
      | inr e'' =>
        have h1' : (Sum.inl e''.1.1 : UCarrier) = Sum.inl e'.1.1 := by simpa [Structure.funMap, hσe] using h1
        have h2' : (Sum.inl e''.1.2 : UCarrier) = Sum.inl e'.1.2 := by simpa [Structure.funMap, hσe] using h2
        have hp1 : e''.1.1 = e'.1.1 := Sum.inl.inj h1'
        have hp2 : e''.1.2 = e'.1.2 := Sum.inl.inj h2'
        congr 1
        exact Subtype.ext (Prod.ext hp1 hp2)

/-! ### Section 4C: Sublanguage `L_{2N}`-homogeneity -/

/-- A term in `ULang[[A]]` uses only constants in `C` and shifts with denominator dividing `2N`. -/
def TermUsesOnly {A : Set UCarrier} {α : Type*} (C : Finset A) (N : ℕ) :
    ULang[[A]].Term α → Prop
  | Term.var _ => True
  | Term.func (l := 0) f _ =>
      match f with
      | Sum.inl f₀ => f₀.elim
      | Sum.inr a => a ∈ C
  | Term.func (l := 1) f ts =>
      (match f with
      | Sum.inl (UFunc.shift q) => ∃ k : ℤ, q = (k : ℚ) / (2 * (N : ℚ))
      | Sum.inl UFunc.pi1 => True
      | Sum.inl UFunc.pi2 => True
      | Sum.inr f' => PEmpty.elim f') ∧ TermUsesOnly C N (ts 0)
  | Term.func (l := _ + 2) f _ =>
      match f with
      | Sum.inl f' => f'.elim
      | Sum.inr f' => PEmpty.elim f'

/-- A bounded formula in `ULang[[A]]` uses only constants in `C` and shifts in `(1/(2N))ℤ`. -/
def BoundedFormulaUsesOnly {A : Set UCarrier} {α : Type*} (C : Finset A) (N : ℕ) :
    ∀ {m : ℕ}, ULang[[A]].BoundedFormula α m → Prop
  | _, BoundedFormula.falsum => True
  | _, BoundedFormula.equal t₁ t₂ => TermUsesOnly C N t₁ ∧ TermUsesOnly C N t₂
  | _, BoundedFormula.rel r _ =>
      match r with
      | Sum.inl r' => r'.elim
      | Sum.inr r' => Empty.elim r'
  | _, BoundedFormula.imp φ₁ φ₂ => BoundedFormulaUsesOnly C N φ₁ ∧ BoundedFormulaUsesOnly C N φ₂
  | _, BoundedFormula.all φ => BoundedFormulaUsesOnly C N φ

lemma termUsesOnly_mono' {A : Set UCarrier} {α : Type*} {C₁ C₂ : Finset A} {N₁ N₂ : ℕ}
    (hC : C₁ ⊆ C₂) (hN1 : 0 < N₁) (hN2 : 0 < N₂) (hdvd : N₁ ∣ N₂) {t : ULang[[A]].Term α}
    (ht : TermUsesOnly C₁ N₁ t) : TermUsesOnly C₂ N₂ t := by
  induction t with
  | var _ => trivial
  | @func l f ts ih =>
    match l, f with
    | 0, Sum.inl f₀ => exact f₀.elim
    | 0, Sum.inr a => exact hC ht
    | 1, Sum.inl (UFunc.shift q) =>
      refine ⟨?_, ih 0 ht.2⟩
      rcases ht.1 with ⟨k, rfl⟩
      rcases hdvd with ⟨d, hd_eq⟩
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; simp at hd_eq; omega
      refine ⟨k * (d : ℤ), ?_⟩
      have hN1' : (N₁ : ℚ) ≠ 0 := 𝓅.mpr                (ne_of_gt hN1)
      have hd' : (d : ℚ) ≠ 0 := 𝓅.mpr                hd0
      rw [hd_eq]
      push_cast
      field_simp
    | 1, Sum.inl UFunc.pi1 => exact ⟨trivial, ih 0 ht.2⟩
    | 1, Sum.inl UFunc.pi2 => exact ⟨trivial, ih 0 ht.2⟩
    | 1, Sum.inr f' => exact PEmpty.elim f'
    | _ + 2, Sum.inl f' => exact f'.elim
    | _ + 2, Sum.inr f' => exact PEmpty.elim f'

lemma boundedFormulaUsesOnly_mono {A : Set UCarrier} {α : Type*} {C₁ C₂ : Finset A} {N₁ N₂ : ℕ}
    (hC : C₁ ⊆ C₂) (hN1 : 0 < N₁) (hN2 : 0 < N₂) (hdvd : N₁ ∣ N₂)
    {m : ℕ} {φ : ULang[[A]].BoundedFormula α m}
    (hφ : BoundedFormulaUsesOnly C₁ N₁ φ) : BoundedFormulaUsesOnly C₂ N₂ φ := by
  induction φ with
  | falsum => trivial
  | equal t₁ t₂ =>
    exact ⟨termUsesOnly_mono' hC hN1 hN2 hdvd hφ.1, termUsesOnly_mono' hC hN1 hN2 hdvd hφ.2⟩
  | rel r _ =>
    cases r with
    | inl r' => exact r'.elim
    | inr r' => exact Empty.elim r'
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all _ ih => exact ih hφ

lemma exists_termUsesOnly {A : Set UCarrier} {α : Type*} (t : ULang[[A]].Term α) :
    ∃ (C : Finset A) (N : ℕ), 2 ≤ N ∧ TermUsesOnly C N t := by
  classical
  induction t with
  | var _ => exact ⟨∅, 2, le_rfl, trivial⟩
  | @func l f ts ih =>
    match l, f with
    | 0, Sum.inl f₀ => exact f₀.elim
    | 0, Sum.inr a => exact ⟨{a}, 2, le_rfl, 𝒢                         a⟩
    | 1, Sum.inl (UFunc.shift q) =>
      rcases ih 0 with ⟨C, N, hN, ht⟩
      let M : ℕ := N * q.den
      have hM2 : 2 ≤ M := by
        have hqpos : 1 ≤ q.den := q.pos
        change 2 ≤ N * q.den
        nlinarith
      refine ⟨C, M, hM2, ⟨?_, termUsesOnly_mono' (Finset.Subset.refl C) (by omega) (by omega)
        (dvd_mul_right N q.den) ht⟩⟩
      refine ⟨2 * (N : ℤ) * q.num, ?_⟩
      have hqden : (q.den : ℚ) ≠ 0 := 𝓅.mpr                (ne_of_gt q.pos)
      have hN0 : (N : ℚ) ≠ 0 := 𝓅.mpr                (by omega)
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = ((2 * (N : ℤ) * q.num : ℤ) : ℚ) / (2 * (M : ℚ)) := by
            simp only [M]; push_cast; field_simp
    | 1, Sum.inl UFunc.pi1 =>
      rcases ih 0 with ⟨C, N, hN, ht⟩
      exact ⟨C, N, hN, trivial, ht⟩
    | 1, Sum.inl UFunc.pi2 =>
      rcases ih 0 with ⟨C, N, hN, ht⟩
      exact ⟨C, N, hN, trivial, ht⟩
    | 1, Sum.inr f' => exact PEmpty.elim f'
    | _ + 2, Sum.inl f' => exact f'.elim
    | _ + 2, Sum.inr f' => exact PEmpty.elim f'

lemma exists_boundedFormulaUsesOnly {A : Set UCarrier} {α : Type*} {m : ℕ}
    (φ : ULang[[A]].BoundedFormula α m) :
    ∃ (C : Finset A) (N : ℕ), 2 ≤ N ∧ BoundedFormulaUsesOnly C N φ := by
  classical
  induction φ with
  | falsum => exact ⟨∅, 2, le_rfl, trivial⟩
  | equal t₁ t₂ =>
    rcases exists_termUsesOnly t₁ with ⟨C₁, N₁, hN₁, ht₁⟩
    rcases exists_termUsesOnly t₂ with ⟨C₂, N₂, hN₂, ht₂⟩
    refine ⟨C₁ ∪ C₂, N₁ * N₂, by nlinarith,
      termUsesOnly_mono' 𝓢                        (by omega) (by nlinarith) (dvd_mul_right N₁ N₂) ht₁,
      termUsesOnly_mono' 𝓠                         (by omega) (by nlinarith) (dvd_mul_left N₂ N₁) ht₂⟩
  | rel r _ =>
    cases r with
    | inl r' => exact r'.elim
    | inr r' => exact Empty.elim r'
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, N₁, hN₁, h₁⟩
    rcases ih₂ with ⟨C₂, N₂, hN₂, h₂⟩
    refine ⟨C₁ ∪ C₂, N₁ * N₂, by nlinarith,
      boundedFormulaUsesOnly_mono 𝓢                        (by omega) (by nlinarith) (dvd_mul_right N₁ N₂) h₁,
      boundedFormulaUsesOnly_mono 𝓠                         (by omega) (by nlinarith) (dvd_mul_left N₂ N₁) h₂⟩
  | all _ ih => exact ih

/-- A bijection `τ : UCarrier ≃ UCarrier` preserves the sublanguage `L_{2N}` and constants `C`. -/
structure PreservesSublang {A : Set UCarrier} (C : Finset A) (N : ℕ) (τ : UCarrier ≃ UCarrier) : Prop where
  fix_const : ∀ a ∈ C, τ a.1 = a.1
  map_pi1 : ∀ x : UCarrier,
    τ (Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1 (fun _ => x)) =
      Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1 (fun _ => τ x)
  map_pi2 : ∀ x : UCarrier,
    τ (Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2 (fun _ => x)) =
      Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2 (fun _ => τ x)
  map_shift : ∀ (k : ℤ) (x : UCarrier),
    τ (Structure.funMap (L := ULang) (M := UCarrier) (n := 1)
        (UFunc.shift ((k : ℚ) / (2 * (N : ℚ)))) (fun _ => x)) =
      Structure.funMap (L := ULang) (M := UCarrier) (n := 1)
        (UFunc.shift ((k : ℚ) / (2 * (N : ℚ)))) (fun _ => τ x)

lemma realize_term_of_preservesSublang {A : Set UCarrier} {C : Finset A} {N : ℕ}
    {τ : UCarrier ≃ UCarrier} (hτ : PreservesSublang C N τ)
    {α : Type*} {t : ULang[[A]].Term α} (ht : TermUsesOnly C N t) (v : α → UCarrier) :
    t.realize (τ ∘ v) = τ (t.realize v) := by
  induction t with
  | var a => rfl
  | @func l f ts ih =>
    match l, f with
    | 0, Sum.inl f₀ => exact f₀.elim
    | 0, Sum.inr a =>
      change a.1 = τ a.1
      exact (hτ.fix_const a ht).symm
    | 1, Sum.inl (UFunc.shift q) =>
      rcases ht.1 with ⟨k, rfl⟩
      have hts := ih 0 ht.2
      simp only [Term.realize]
      have harg : (fun i : Fin 1 => (ts i).realize (τ ∘ v)) = fun _ => τ ((ts 0).realize v) := by
        ext i; rw [Fin.eq_zero i]; exact hts
      have harg2 : (fun i : Fin 1 => (ts i).realize v) = fun _ => (ts 0).realize v := by
        ext i; rw [Fin.eq_zero i]
      rw [harg, harg2]
      exact (hτ.map_shift k ((ts 0).realize v)).symm
    | 1, Sum.inl UFunc.pi1 =>
      have hts := ih 0 ht.2
      simp only [Term.realize]
      have harg : (fun i : Fin 1 => (ts i).realize (τ ∘ v)) = fun _ => τ ((ts 0).realize v) := by
        ext i; rw [Fin.eq_zero i]; exact hts
      have harg2 : (fun i : Fin 1 => (ts i).realize v) = fun _ => (ts 0).realize v := by
        ext i; rw [Fin.eq_zero i]
      rw [harg, harg2]
      exact (hτ.map_pi1 ((ts 0).realize v)).symm
    | 1, Sum.inl UFunc.pi2 =>
      have hts := ih 0 ht.2
      simp only [Term.realize]
      have harg : (fun i : Fin 1 => (ts i).realize (τ ∘ v)) = fun _ => τ ((ts 0).realize v) := by
        ext i; rw [Fin.eq_zero i]; exact hts
      have harg2 : (fun i : Fin 1 => (ts i).realize v) = fun _ => (ts 0).realize v := by
        ext i; rw [Fin.eq_zero i]
      rw [harg, harg2]
      exact (hτ.map_pi2 ((ts 0).realize v)).symm
    | 1, Sum.inr f' => exact PEmpty.elim f'
    | _ + 2, Sum.inl f' => exact f'.elim
    | _ + 2, Sum.inr f' => exact PEmpty.elim f'

lemma realize_boundedFormula_of_preservesSublang {A : Set UCarrier} {C : Finset A} {N : ℕ}
    {τ : UCarrier ≃ UCarrier} (hτ : PreservesSublang C N τ)
    {α : Type*} {m : ℕ} {φ : ULang[[A]].BoundedFormula α m}
    (hφ : BoundedFormulaUsesOnly C N φ) (v : α → UCarrier) (xs : Fin m → UCarrier) :
    φ.Realize (τ ∘ v) (τ ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim,
      realize_term_of_preservesSublang hτ hφ.1,
      realize_term_of_preservesSublang hτ hφ.2, τ.injective.eq_iff]
  | rel r _ =>
    cases r with
    | inl r' => exact r'.elim
    | inr r' => exact Empty.elim r'
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize, ih₁ hφ.1, ih₂ hφ.2]
  | all _ ih =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro h a
      have h' := h (τ a)
      rw [← Fin.comp_snoc, ih hφ] at h'
      exact h'
    · intro h a
      have h' := h (τ.symm a)
      rw [← ih hφ (Fin.snoc xs (τ.symm a)), Fin.comp_snoc, τ.apply_symm_apply] at h'
      exact h'

/-- Open fundamental arc `((0, lstarDefault), (1/(2N), lstarDefault))` inside `[0, 1/(2N)] ×_lex LStar`. -/
def JOpen (N : ℕ) : Type 0 :=
  {p : ℝ × LStar //
    (0 < p.1 ∨ (p.1 = 0 ∧ lstarDefault < p.2)) ∧
    (p.1 < 1 / (2 * (N : ℝ)) ∨ (p.1 = 1 / (2 * (N : ℝ)) ∧ p.2 < lstarDefault))}

def jopenLT {N : ℕ} (a b : JOpen N) : Prop :=
  a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ a.1.2 < b.1.2)

noncomputable instance (N : ℕ) : LinearOrder (JOpen N) := by
  classical
  exact
    { le := fun a b => jopenLT a b ∨ a = b
      lt := jopenLT
      le_refl := fun _ => Or.inr rfl
      le_trans := fun a b c h1 h2 => by
        rcases h1 with (h1 | ⟨he1, hl1⟩) | rfl
        · rcases h2 with (h2 | ⟨he2, hl2⟩) | rfl
          · exact Or.inl (Or.inl (lt_trans h1 h2))
          · exact Or.inl (Or.inl (he2 ▸ h1))
          · exact Or.inl (Or.inl h1)
        · rcases h2 with (h2 | ⟨he2, hl2⟩) | rfl
          · exact Or.inl (Or.inl (he1 ▸ h2))
          · exact Or.inl (Or.inr ⟨he1.trans he2, lt_trans hl1 hl2⟩)
          · exact Or.inl (Or.inr ⟨he1, hl1⟩)
        · exact h2
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inl h, ?_⟩
          rintro ((h' | ⟨he', hl'⟩) | rfl)
          · rcases h with h1 | ⟨he1, _⟩ <;> linarith
          · rcases h with h1 | ⟨_, hl1⟩
            · linarith
            · exact lt_asymm hl1 hl'
          · rcases h with h1 | ⟨_, hl1⟩
            · exact lt_irrefl _ h1
            · exact lt_irrefl _ hl1
        · rintro ⟨h | rfl, hnot⟩
          · exact h
          · exact absurd (Or.inr rfl) hnot
      le_antisymm := fun a b h1 h2 => by
        rcases h1 with (h1 | ⟨he1, hl1⟩) | rfl
        · rcases h2 with (h2 | ⟨he2, _⟩) | rfl <;> linarith
        · rcases h2 with (h2 | ⟨_, hl2⟩) | rfl
          · linarith
          · exact absurd hl2 (lt_asymm hl1)
          · rfl
        · rfl
      le_total := fun a b => by
        rcases lt_trichotomy a.1.1 b.1.1 with h | heq | h
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases lt_trichotomy a.1.2 b.1.2 with h2 | heq2 | h2
          · exact Or.inl (Or.inl (Or.inr ⟨heq, h2⟩))
          · exact Or.inl (Or.inr (Subtype.ext (Prod.ext heq heq2)))
          · exact Or.inr (Or.inl (Or.inr ⟨heq.symm, h2⟩))
        · exact Or.inr (Or.inl (Or.inl h))
      toDecidableLE := Classical.decRel _ }

lemma lstarDefault_mem_llevel {α : Ordinal.{0}} (hα : α < kappa.ord) :
    lstarDefault ∈ LLevel α hα := by
  change lstarDefault.len < levelBound α hα
  rw [lt_levelBound_iff hα]
  have h0 : Ordinal.typein (α := TIdx) (· < ·) lstarDefault.len = 0 :=
    typein_toType_mk 0 (Cardinal.ord_pos.mpr (Cardinal.beth_pos _))
  rw [h0]
  exact Cardinal.ord_pos.mpr (lt_of_lt_of_le (Cardinal.beth_pos _) (𝓀             _))

/-- Special filtration on `JOpen N` (for `2 ≤ N`). -/
noncomputable def jopenFiltration (N : ℕ) (hN : 2 ≤ N) : SpecialFiltration (JOpen N) where
  level α hα := {w : JOpen N | w.1.2 ∈ LLevel α hα}
  mono hα hβ hle w hw := llevel_mono hα hβ hle hw
  cover w := by
    obtain ⟨α, hα, hmem⟩ := lstar_exists_level w.1.2
    exact ⟨α, hα, hmem⟩
  card_le {α} hα := by
    have hinj : Function.Injective (fun w : {w : JOpen N | w.1.2 ∈ LLevel α hα} =>
        (w.1.1.1, (⟨w.1.1.2, w.2⟩ : LLevel α hα))) := by
      intro w₁ w₂ heq
      have h1 : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun p : ℝ × LLevel α hα => p.1) heq
      have h2 : w₁.1.1.2 = w₂.1.1.2 := congrArg (fun p : ℝ × LLevel α hα => p.2.1) heq
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hle
    have hR : #ℝ = ℶ_ 1 := by
      rw [Cardinal.mk_real, Cardinal.continuum, show (1 : Ordinal) = 0 + 1 from (zero_add 1).symm,
        Cardinal.beth_add_one, Cardinal.beth_zero]
    rw [hR] at hle
    have h1 : ℶ_ 1 ≤ ℶ_ (2 + α + 1) := by
      apply Cardinal.beth_mono
      have h12 : (1 : Ordinal) ≤ 2 := by norm_num
      have h2a : (2 : Ordinal) ≤ 2 + α := le_add_of_nonneg_right zero_le
      have ha1 : 2 + α ≤ 2 + α + 1 := 𝓀             _
      exact le_trans h12 (le_trans h2a ha1)
    calc #{w : JOpen N | w.1.2 ∈ LLevel α hα}
        ≤ ℶ_ 1 * #(LLevel α hα) := hle
      _ ≤ ℶ_ (2 + α + 1) * ℶ_ (2 + α + 1) := mul_le_mul' h1 (llevel_card_le hα)
      _ = ℶ_ (2 + α + 1) := Cardinal.mul_eq_self (Cardinal.aleph0_le_beth _)
  cut_complete {α} hα X Y hXsub hYsub hXcard hYcard hXY := by
    classical
    have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    let topR : ℝ := 1 / (2 * (N : ℝ))
    have htopPos : 0 < topR := by positivity
    let X' : Set (ℝ × LStar) := insert (0, lstarDefault) (Subtype.val '' X)
    let Y' : Set (ℝ × LStar) := insert (topR, lstarDefault) (Subtype.val '' Y)
    have hXY' : ∀ x ∈ X', ∀ y ∈ Y', x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
      rintro x (rfl | ⟨a, ha, rfl⟩) y (rfl | ⟨b, hb, rfl⟩)
      · exact Or.inl htopPos
      · exact b.2.1.imp id (fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)
      · exact a.2.2
      · exact hXY a ha b hb
    let RX : Set ℝ := Prod.fst '' X'
    let RY : Set ℝ := Prod.fst '' Y'
    have hRX_ne : RX.Nonempty := ⟨0, (0, lstarDefault), 𝒶              _ _, rfl⟩
    have hRY_ne : RY.Nonempty := ⟨topR, (topR, lstarDefault), 𝒶              _ _, rfl⟩
    have hRX_le_RY : ∀ rx ∈ RX, ∀ ry ∈ RY, rx ≤ ry := by
      rintro rx ⟨x, hx, rfl⟩ ry ⟨y, hy, rfl⟩
      rcases hXY' x hx y hy with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hRX_bdd : BddAbove RX := ⟨topR, fun rx hrx => hRX_le_RY rx hrx topR ⟨(topR, lstarDefault), 𝒶              _ _, rfl⟩⟩
    have hRY_bdd : BddBelow RY := ⟨0, fun ry hry => hRX_le_RY 0 ⟨(0, lstarDefault), 𝒶              _ _, rfl⟩ ry hry⟩
    let rX : ℝ := sSup RX
    let rY : ℝ := sInf RY
    have hrX_ge0 : 0 ≤ rX := le_csSup hRX_bdd ⟨(0, lstarDefault), 𝒶              _ _, rfl⟩
    have hrY_leTop : rY ≤ topR := csInf_le hRY_bdd ⟨(topR, lstarDefault), 𝒶              _ _, rfl⟩
    have hrX_le_rY : rX ≤ rY :=
      csSup_le hRX_ne fun rx hrx => le_csInf hRY_ne fun ry hry => hRX_le_RY rx hrx ry hry
    rcases lt_or_eq_of_le hrX_le_rY with hr_lt | hr_eq
    · let rMid : ℝ := (rX + rY) / 2
      have hrMid_def : rMid = (rX + rY) / 2 := rfl
      have h0_lt : 0 < rMid := by linarith
      have hlt_top : rMid < topR := by linarith
      let z : JOpen N := ⟨(rMid, lstarDefault), Or.inl h0_lt, Or.inl hlt_top⟩
      refine ⟨z, lstarDefault_mem_llevel hα, ?_, ?_⟩
      · intro a ha
        have ha_le : a.1.1 ≤ rX := le_csSup hRX_bdd ⟨a.1, Or.inr ⟨a, ha, rfl⟩, rfl⟩
        exact Or.inl (show a.1.1 < rMid by linarith)
      · intro b hb
        have hb_ge : rY ≤ b.1.1 := csInf_le hRY_bdd ⟨b.1, Or.inr ⟨b, hb, rfl⟩, rfl⟩
        exact Or.inl (show rMid < b.1.1 by linarith)
    · let TX : Set LStar := {t | (rX, t) ∈ X'}
      let TY : Set LStar := {t | (rX, t) ∈ Y'}
      have hTXsub : TX ⊆ LLevel α hα := by
        rintro t (heq | ⟨a, ha, heq⟩)
        · have ht : t = lstarDefault := (Prod.ext_iff.mp heq).2
          exact ht ▸ lstarDefault_mem_llevel hα
        · have ht : t = a.1.2 := (Prod.ext_iff.mp heq).2.symm
          exact ht ▸ hXsub ha
      have hTYsub : TY ⊆ LLevel α hα := by
        rintro t (heq | ⟨b, hb, heq⟩)
        · have ht : t = lstarDefault := (Prod.ext_iff.mp heq).2
          exact ht ▸ lstarDefault_mem_llevel hα
        · have ht : t = b.1.2 := (Prod.ext_iff.mp heq).2.symm
          exact ht ▸ hYsub hb
      have hTXcard : #TX ≤ ℶ_ (2 + α) := by
        have hsub : TX ⊆ insert lstarDefault ((fun a : JOpen N => a.1.2) '' X) := by
          rintro t (heq | ⟨a, ha, heq⟩)
          · exact Or.inl (Prod.ext_iff.mp heq).2
          · exact Or.inr ⟨a, ha, (Prod.ext_iff.mp heq).2⟩
        calc #TX ≤ #(insert lstarDefault ((fun a : JOpen N => a.1.2) '' X) : Set LStar) :=
              Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #({lstarDefault} : Set LStar) + #((fun a : JOpen N => a.1.2) '' X) :=
              Cardinal.mk_union_le _ _
          _ ≤ 1 + #X := add_le_add (by simp) Cardinal.mk_image_le
          _ ≤ ℶ_ (2 + α) + ℶ_ (2 + α) :=
              add_le_add (le_of_lt (lt_of_lt_of_le (Cardinal.one_lt_aleph0) (Cardinal.aleph0_le_beth _))) hXcard
          _ = ℶ_ (2 + α) := Cardinal.add_eq_self (Cardinal.aleph0_le_beth _)
      have hTYcard : #TY ≤ ℶ_ (2 + α) := by
        have hsub : TY ⊆ insert lstarDefault ((fun b : JOpen N => b.1.2) '' Y) := by
          rintro t (heq | ⟨b, hb, heq⟩)
          · exact Or.inl (Prod.ext_iff.mp heq).2
          · exact Or.inr ⟨b, hb, (Prod.ext_iff.mp heq).2⟩
        calc #TY ≤ #(insert lstarDefault ((fun b : JOpen N => b.1.2) '' Y) : Set LStar) :=
              Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #({lstarDefault} : Set LStar) + #((fun b : JOpen N => b.1.2) '' Y) :=
              Cardinal.mk_union_le _ _
          _ ≤ 1 + #Y := add_le_add (by simp) Cardinal.mk_image_le
          _ ≤ ℶ_ (2 + α) + ℶ_ (2 + α) :=
              add_le_add (le_of_lt (lt_of_lt_of_le (Cardinal.one_lt_aleph0) (Cardinal.aleph0_le_beth _))) hYcard
          _ = ℶ_ (2 + α) := Cardinal.add_eq_self (Cardinal.aleph0_le_beth _)
      have hTXY : ∀ t₁ ∈ TX, ∀ t₂ ∈ TY, t₁ < t₂ := by
        intro t₁ ht₁ t₂ ht₂
        rcases hXY' (rX, t₁) ht₁ (rX, t₂) ht₂ with hlt | ⟨_, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hlt
      obtain ⟨t, ht_lev, hTXt, htTY⟩ := llevel_cut_complete hα TX TY hTXsub hTYsub hTXcard hTYcard hTXY
      have hz1 : 0 < rX ∨ (rX = 0 ∧ lstarDefault < t) := by
        rcases lt_or_eq_of_le hrX_ge0 with hpos | h0
        · exact Or.inl hpos
        · refine Or.inr ⟨h0.symm, hTXt lstarDefault ?_⟩
          change (rX, lstarDefault) ∈ X'
          rw [← h0]; exact 𝒶              _ _
      have hz2 : rX < topR ∨ (rX = topR ∧ t < lstarDefault) := by
        rcases lt_or_eq_of_le (hr_eq ▸ hrY_leTop) with hlt | htop
        · exact Or.inl hlt
        · refine Or.inr ⟨htop, htTY lstarDefault ?_⟩
          change (rX, lstarDefault) ∈ Y'
          rw [htop]; exact 𝒶              _ _
      let z : JOpen N := ⟨(rX, t), hz1, hz2⟩
      refine ⟨z, ht_lev, ?_, ?_⟩
      · intro a ha
        have ha_le : a.1.1 ≤ rX := le_csSup hRX_bdd ⟨a.1, Or.inr ⟨a, ha, rfl⟩, rfl⟩
        rcases lt_or_eq_of_le ha_le with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, hTXt a.1.2 ?_⟩
          change (rX, a.1.2) ∈ X'
          rw [← heq]; exact Or.inr ⟨a, ha, rfl⟩
      · intro b hb
        have hb_ge : rX ≤ b.1.1 := hr_eq ▸ csInf_le hRY_bdd ⟨b.1, Or.inr ⟨b, hb, rfl⟩, rfl⟩
        rcases lt_or_eq_of_le hb_ge with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, htTY b.1.2 ?_⟩
          change (rX, b.1.2) ∈ Y'
          rw [heq]; exact Or.inr ⟨b, hb, rfl⟩

/-- Order on `Option (JOpen N)` with `none < some w`. -/
def optLT {N : ℕ} : Option (JOpen N) → Option (JOpen N) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some a, some b => a < b

/-- Coordinates of `Option (JOpen N)` inside `[0, 1/(2N)] × LStar`. -/
noncomputable def optCoord {N : ℕ} : Option (JOpen N) → ℝ × LStar
  | none => (0, lstarDefault)
  | some w => w.1

lemma optLT_iff {N : ℕ} (o₁ o₂ : Option (JOpen N)) :
    optLT o₁ o₂ ↔
      (optCoord o₁).1 < (optCoord o₂).1 ∨
        ((optCoord o₁).1 = (optCoord o₂).1 ∧ (optCoord o₁).2 < (optCoord o₂).2) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [optLT, optCoord]
    | some w =>
      simp only [optLT, optCoord, true_iff]
      exact w.2.1.imp id (fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)
  | some w₁ =>
    cases o₂ with
    | none =>
      simp only [optLT, optCoord, false_iff]
      rintro (hlt | ⟨heq, hlt⟩)
      · rcases w₁.2.1 with h1 | ⟨h1, _⟩ <;> linarith
      · rcases w₁.2.1 with h1 | ⟨_, h2⟩
        · linarith
        · exact lt_asymm h2 hlt
    | some w₂ => rfl

lemma optCoord_bounds {N : ℕ} (hN : 2 ≤ N) (o : Option (JOpen N)) :
    0 ≤ (optCoord o).1 ∧ (optCoord o).1 ≤ 1 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  cases o with
  | none => exact ⟨le_rfl, by positivity⟩
  | some w =>
    simp only [optCoord]
    constructor
    · rcases w.2.1 with h | ⟨h, _⟩ <;> linarith
    · rcases w.2.2 with h | ⟨h, _⟩ <;> linarith

lemma optCoord_zero_ge {N : ℕ} (o : Option (JOpen N)) (h0 : (optCoord o).1 = 0) :
    lstarDefault ≤ (optCoord o).2 := by
  cases o with
  | none => exact le_rfl
  | some w =>
    rcases w.2.1 with h | ⟨_, h⟩
    · exfalso; exact ne_of_gt h h0
    · exact le_of_lt h

lemma optCoord_top_lt {N : ℕ} (hN : 2 ≤ N) (o : Option (JOpen N))
    (htop : (optCoord o).1 = 1 / (2 * (N : ℝ))) :
    (optCoord o).2 < lstarDefault := by
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  cases o with
  | none =>
    exfalso
    change (0 : ℝ) = 1 / (2 * (N : ℝ)) at htop
    have : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  | some w =>
    rcases w.2.2 with h | ⟨_, h⟩
    · exfalso; exact ne_of_lt h htop
    · exact h

/-- Bijection `ZMod (2 * N) × Option (JOpen N) ≃ VType` for `2 ≤ N`. -/
noncomputable def psiFun (N : ℕ) (p : ZMod (2 * N) × Option (JOpen N)) : VType :=
  (cOfReal ((p.1.val : ℝ) / (2 * (N : ℝ)) + (optCoord p.2).1), (optCoord p.2).2)

lemma psiFun_shift (N : ℕ) (hN : 2 ≤ N) (k j : ZMod (2 * N)) (o : Option (JOpen N)) :
    psiFun N (k + j, o) = vshift ((j.val : ℚ) / (2 * (N : ℚ))) (psiFun N (k, o)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  apply Prod.ext
  · change cOfReal ((((k + j).val : ℝ) / (2 * (N : ℝ))) + (optCoord o).1) =
      cadd (cOfReal ((k.val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1))
        (cOfRat ((j.val : ℚ) / (2 * (N : ℚ))))
    rw [cOfRat, 𝓵           , 𝓯               , Rat.cast_mul, 𝓰             , 𝓯               ,
      cadd_cOfReal]
    apply Subtype.ext
    change 𝒰         _ = 𝒰         _
    have hmod : (k + j).val = (k.val + j.val) % (2 * N) := 𝓲            k j
    let q : ℕ := (k.val + j.val) / (2 * N)
    have hdiv : (k.val + j.val : ℕ) = q * (2 * N) + (k + j).val := by
      rw [hmod, Nat.mul_comm q]; exact (𝓜               _ _).symm
    have hreal : ((k.val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1) + (j.val : ℝ) / (2 * (N : ℝ)) =
        (((k + j).val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1) + (q : ℝ) := by
      have hcast : (k.val : ℝ) + (j.val : ℝ) = (q : ℝ) * (2 * (N : ℝ)) + ((k + j).val : ℝ) := by
        exact_mod_cast hdiv
      field_simp
      linarith
    rw [hreal, Int.fract_add_natCast]
  · rfl

lemma psiFun_bijective (N : ℕ) (hN : 2 ≤ N) : 𝓨                  (psiFun N) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Fact (1 < 2 * N) := ⟨by omega⟩
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let invF : VType → ZMod (2 * N) × Option (JOpen N) := fun v =>
    let k : ℕ := ⌊2 * (N : ℝ) * v.1.1⌋₊
    let r : ℝ := v.1.1 - (k : ℝ) / (2 * (N : ℝ))
    if hr : r = 0 then
      if ht : v.2 = lstarDefault then
        ((k : ZMod (2 * N)), none)
      else if hlt : v.2 < lstarDefault then
        ((k : ZMod (2 * N)) - 1, some ⟨(1 / (2 * (N : ℝ)), v.2),
          Or.inl (by positivity), Or.inr ⟨rfl, hlt⟩⟩)
      else
        ((k : ZMod (2 * N)), some ⟨(0, v.2),
          Or.inr ⟨rfl, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)⟩,
          Or.inl (by positivity)⟩)
    else
      have hr0 : 0 ≤ r := by
        have hk : (k : ℝ) ≤ 2 * (N : ℝ) * v.1.1 := 𝓩            (by positivity [v.1.2.1])
        have : (k : ℝ) / (2 * (N : ℝ)) ≤ v.1.1 := (div_le_iff₀ h2Npos).mpr (by linarith)
        linarith
      have hr1 : r < 1 / (2 * (N : ℝ)) := by
        have hk : 2 * (N : ℝ) * v.1.1 < (k : ℝ) + 1 := 𝓬                    _
        have : v.1.1 < ((k : ℝ) + 1) / (2 * (N : ℝ)) := (lt_div_iff₀ h2Npos).mpr (by linarith)
        have hsplit : ((k : ℝ) + 1) / (2 * (N : ℝ)) = (k : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
      ((k : ZMod (2 * N)), some ⟨(r, v.2), Or.inl (lt_of_le_of_ne hr0 (Ne.symm hr)), Or.inl hr1⟩)
  refine 𝓺.mpr                                  ⟨invF, ?_, ?_⟩
  · rintro ⟨k, o⟩
    have hk_lt : k.val < 2 * N := 𝓁           k
    have ⟨hr0, hr1⟩ := optCoord_bounds hN o
    have hval_k : ((k.val : ℕ) : ZMod (2 * N)) = k := 𝒵                     k
    by_cases htop : (optCoord o).1 = 1 / (2 * (N : ℝ))
    · have ht_lt : (optCoord o).2 < lstarDefault := optCoord_top_lt hN o htop
      have hcval : (psiFun N (k, o)).1.1 = (((k + 1).val : ℝ) / (2 * (N : ℝ))) := by
        change 𝒰         ((k.val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1) = _
        rw [htop]
        have hsum : (k.val : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) =
            ((k.val + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by push_cast; ring
        rw [hsum]
        by_cases hlast : k.val + 1 = 2 * N
        · have h1 : ((k.val + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) = 1 := by
            rw [hlast]; push_cast; exact div_self (ne_of_gt h2Npos)
          have hk1 : k + 1 = 0 := by
            rw [← hval_k, ← 𝓑           , ← Nat.cast_add, hlast, 𝓖                ]
          rw [h1, 𝓌            , hk1, 𝓓            ]; simp
        · have hlt2N : k.val + 1 < 2 * N := by omega
          have hk1 : (k + 1).val = k.val + 1 := by
            rw [𝓲           , 𝔊            (2 * N)]; exact 𝓙                hlt2N
          rw [hk1]
          exact 𝒲.mpr                 ⟨by positivity, (div_lt_one h2Npos).mpr (by exact_mod_cast hlt2N)⟩
      have hfloor : ⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ = (k + 1).val := by
        rw [hcval, mul_div_cancel₀ _ (ne_of_gt h2Npos), Nat.floor_natCast]
      have hrem : (psiFun N (k, o)).1.1 - ((⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ : ℝ) / (2 * (N : ℝ))) = 0 := by
        rw [hfloor, hcval, sub_self]
      have hne_def : (psiFun N (k, o)).2 ≠ lstarDefault := ne_of_lt ht_lt
      have hlt_def : (psiFun N (k, o)).2 < lstarDefault := ht_lt
      dsimp only [invF]
      rw [dif_pos hrem, dif_neg hne_def, dif_pos hlt_def, hfloor, 𝒵                    ,
        add_sub_cancel_right]
      congr 1
      cases o with
      | none => exact absurd htop (by change (0 : ℝ) ≠ 1 / (2 * (N : ℝ)); positivity)
      | some w =>
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact htop.symm
        · rfl
    · have hr_lt : (optCoord o).1 < 1 / (2 * (N : ℝ)) := lt_of_le_of_ne hr1 htop
      have hcval : (psiFun N (k, o)).1.1 = (k.val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1 := by
        change 𝒰         _ = _
        apply 𝒲.mpr                
        refine ⟨by positivity, ?_⟩
        have hk_le : (k.val : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hk_lt
        have : ((k.val : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 := (div_le_one h2Npos).mpr hk_le
        have hsplit : ((k.val : ℝ) + 1) / (2 * (N : ℝ)) = (k.val : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
      have hfloor : ⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ = k.val := by
        rw [hcval]
        apply Nat.floor_eq_iff (by positivity) |>.mpr
        have hmul : 2 * (N : ℝ) * ((k.val : ℝ) / (2 * (N : ℝ)) + (optCoord o).1) =
            (k.val : ℝ) + 2 * (N : ℝ) * (optCoord o).1 := by field_simp
        rw [hmul]
        refine ⟨by linarith [mul_nonneg (le_of_lt h2Npos) hr0], ?_⟩
        have : 2 * (N : ℝ) * (optCoord o).1 < 1 := by
          have := (lt_div_iff₀ h2Npos).mp hr_lt
          linarith
        linarith
      have hrem : (psiFun N (k, o)).1.1 - (⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ : ℝ) / (2 * (N : ℝ)) =
          (optCoord o).1 := by
        rw [hfloor, hcval]; ring
      by_cases h0 : (optCoord o).1 = 0
      · have hrem0 : (psiFun N (k, o)).1.1 - (⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ : ℝ) / (2 * (N : ℝ)) = 0 :=
          hrem.trans h0
        dsimp only [invF]
        rw [dif_pos hrem0]
        cases o with
        | none =>
          have hdef : (psiFun N (k, none)).2 = lstarDefault := rfl
          rw [dif_pos hdef, hfloor, hval_k]
        | some w =>
          have hgt : lstarDefault < w.1.2 := by
            rcases w.2.1 with h | ⟨_, h⟩
            · exact absurd h0 (ne_of_gt h)
            · exact h
          have hne : (psiFun N (k, some w)).2 ≠ lstarDefault := ne_of_gt hgt
          have hnotlt : ¬ (psiFun N (k, some w)).2 < lstarDefault := not_lt_of_gt hgt
          rw [dif_neg hne, dif_neg hnotlt, hfloor, hval_k]
          congr 1; congr 1; apply Subtype.ext; apply Prod.ext
          · exact h0.symm
          · rfl
      · have hrem_ne : (psiFun N (k, o)).1.1 - (⌊2 * (N : ℝ) * (psiFun N (k, o)).1.1⌋₊ : ℝ) / (2 * (N : ℝ)) ≠ 0 :=
          hrem.symm ▸ h0
        dsimp only [invF]
        rw [dif_neg hrem_ne]
        cases o with
        | none => exact absurd rfl h0
        | some w =>
          apply Prod.ext
          · dsimp only; rw [hfloor, hval_k]
          · dsimp only; congr 1; apply Subtype.ext; apply Prod.ext
            · exact hrem
            · rfl
  · -- right_inv: psiFun N (invF v) = v
    intro v
    let k : ℕ := ⌊2 * (N : ℝ) * v.1.1⌋₊
    let r : ℝ := v.1.1 - (k : ℝ) / (2 * (N : ℝ))
    have hk_lt : k < 2 * N := by
      have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) * v.1.1 := 𝓩            (by positivity [v.1.2.1])
      have : (k : ℝ) < 2 * (N : ℝ) := by nlinarith [v.1.2.2]
      exact_mod_cast this
    have hk_val : ((k : ZMod (2 * N)).val) = k := 𝒳                      hk_lt
    simp only [invF]
    split_ifs with hr ht hlt
    · apply Prod.ext
      · apply Subtype.ext
        change 𝒰         (((k : ZMod (2 * N)).val : ℝ) / (2 * (N : ℝ)) + 0) = v.1.1
        rw [hk_val, add_zero]
        have hv : (k : ℝ) / (2 * (N : ℝ)) = v.1.1 := by linarith
        rw [hv]
        exact 𝒲.mpr                 v.1.2
      · exact ht.symm
    · apply Prod.ext
      · apply Subtype.ext
        change 𝒰         ((((k : ZMod (2 * N)) - 1).val : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ))) = v.1.1
        have hv : (k : ℝ) / (2 * (N : ℝ)) = v.1.1 := by linarith
        by_cases hk0 : k = 0
        · have hv0 : v.1.1 = 0 := by rw [← hv, hk0]; simp
          have hsub : ((0 : ZMod (2 * N)) - 1).val = 2 * N - 1 := by
            have h1 : (0 : ZMod (2 * N)) - 1 = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
              rw [𝒾            (by omega : 1 ≤ 2 * N), 𝓖                , 𝓑           ]
            rw [h1, 𝒳                      (by omega)]
          rw [hk0, 𝓦            , hsub, hv0]
          have hsum : ((2 * N - 1 : ℕ) : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 := by
            rw [𝒾            (by omega : 1 ≤ 2 * N)]; push_cast; field_simp; ring
          rw [hsum, 𝓌            ]
        · have hsub : ((k : ZMod (2 * N)) - 1).val = k - 1 := by
            have h1 : (k : ZMod (2 * N)) - 1 = ((k - 1 : ℕ) : ZMod (2 * N)) := by
              rw [𝒾            (by omega : 1 ≤ k), 𝓑           ]
            rw [h1, 𝒳                      (by omega)]
          rw [hsub]
          have hsum : ((k - 1 : ℕ) : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = (k : ℝ) / (2 * (N : ℝ)) := by
            rw [𝒾            (by omega : 1 ≤ k)]; push_cast; field_simp; ring
          rw [hsum, hv]
          exact 𝒲.mpr                 v.1.2
      · rfl
    · apply Prod.ext
      · apply Subtype.ext
        change 𝒰         (((k : ZMod (2 * N)).val : ℝ) / (2 * (N : ℝ)) + 0) = v.1.1
        rw [hk_val, add_zero]
        have hv : (k : ℝ) / (2 * (N : ℝ)) = v.1.1 := by linarith
        rw [hv]
        exact 𝒲.mpr                 v.1.2
      · rfl
    · apply Prod.ext
      · apply Subtype.ext
        change 𝒰         (((k : ZMod (2 * N)).val : ℝ) / (2 * (N : ℝ)) + (v.1.1 - (k : ℝ) / (2 * (N : ℝ)))) = v.1.1
        rw [hk_val, add_sub_cancel]
        exact 𝒲.mpr                 v.1.2
      · rfl

/-- Exact characterization of `relA` in `(ZMod (2 * N), Option (JOpen N))` coordinates! -/
lemma relA_psiFun_iff (N : ℕ) (hN : 2 ≤ N) (j k : ZMod (2 * N)) (o₁ o₂ : Option (JOpen N)) :
    relA (psiFun N (j, o₁)) (psiFun N (k, o₂)) ↔
      let d := (k - j).val
      (1 ≤ d ∧ d ≤ N - 1) ∨ (d = 0 ∧ optLT o₁ o₂) ∨ (d = N ∧ optLT o₂ o₁) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let d : ZMod (2 * N) := k - j
  have hshift : relA (psiFun N (j, o₁)) (psiFun N (k, o₂)) ↔
      relA (psiFun N (0, o₁)) (psiFun N (d, o₂)) := by
    have h1 : psiFun N (j, o₁) = vshift ((j.val : ℚ) / (2 * (N : ℚ))) (psiFun N (0, o₁)) := by
      have := psiFun_shift N hN 0 j o₁; simpa using this
    have h2 : psiFun N (k, o₂) = vshift ((j.val : ℚ) / (2 * (N : ℚ))) (psiFun N (d, o₂)) := by
      have := psiFun_shift N hN d j o₂
      simpa [d] using this
    rw [h1, h2, relA_vshift]
  rw [hshift]
  set m : ℕ := d.val
  have hm_lt : m < 2 * N := 𝓁           d
  have ⟨hr1_0, hr1_top⟩ := optCoord_bounds hN o₁
  have ⟨hr2_0, hr2_top⟩ := optCoord_bounds hN o₂
  set r₁ := (optCoord o₁).1
  set r₂ := (optCoord o₂).1
  set t₁ := (optCoord o₁).2
  set t₂ := (optCoord o₂).2
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1_lt1 : r₁ < 1 := lt_of_le_of_lt hr1_top (by rw [div_lt_one h2Npos]; linarith)
  have h1val : (psiFun N (0, o₁)).1.1 = r₁ := by
    simp only [psiFun, cOfReal, 𝓓            , 𝓦            , zero_div, zero_add]
    exact 𝒲.mpr                 ⟨hr1_0, hr1_lt1⟩
  have hΔ_eq : (csub (psiFun N (d, o₂)).1 (psiFun N (0, o₁)).1).1 =
      𝒰         ((m : ℝ) / (2 * (N : ℝ)) + r₂ - r₁) := by
    have h2 : (psiFun N (d, o₂)).1 = cOfReal ((m : ℝ) / (2 * (N : ℝ)) + r₂) := rfl
    have h1 : (psiFun N (0, o₁)).1 = cOfReal r₁ := by
      apply Subtype.ext; rw [h1val]; exact (𝒲.mpr                 ⟨hr1_0, hr1_lt1⟩).symm
    have hsub_eq : csub (cOfReal ((m : ℝ) / (2 * (N : ℝ)) + r₂)) (cOfReal r₁) =
        cOfReal ((m : ℝ) / (2 * (N : ℝ)) + r₂ - r₁) := by
      have := cadd_cOfReal r₁ ((m : ℝ) / (2 * (N : ℝ)) + r₂ - r₁)
      rw [add_sub_cancel] at this
      rw [← this, cadd_comm, csub_cadd]
    rw [h2, h1, hsub_eq]; rfl
  set x : ℝ := (m : ℝ) / (2 * (N : ℝ)) + r₂ - r₁
  have hrel_def : relA (psiFun N (0, o₁)) (psiFun N (d, o₂)) ↔
      (0 < 𝒰         x ∧ 𝒰         x < 1 / 2) ∨
      (𝒰         x = 0 ∧ t₁ < t₂) ∨
      (𝒰         x = 1 / 2 ∧ t₂ < t₁) := by
    unfold relA
    rw [hΔ_eq]
    rfl
  rw [hrel_def]
  have h12N_lt : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2Npos (by norm_num)]; linarith
  by_cases hm0 : m = 0
  · have hrhs : ((1 ≤ m ∧ m ≤ N - 1) ∨ (m = 0 ∧ optLT o₁ o₂) ∨ (m = N ∧ optLT o₂ o₁)) ↔
        optLT o₁ o₂ := by simp [hm0, show (0 : ℕ) ≠ N by omega]
    dsimp only
    rw [hrhs, optLT_iff]
    have hx : x = r₂ - r₁ := by simp [x, hm0]
    rw [hx]
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have hfx : 𝒰         (r₂ - r₁) = r₂ - r₁ :=
        𝒲.mpr                 ⟨by linarith, by linarith⟩
      rw [hfx]
      exact ⟨fun _ => Or.inl hlt, fun _ => Or.inl ⟨by linarith, by linarith⟩⟩
    · rw [heq, sub_self, 𝓱             ]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · linarith
        · exact Or.inr ⟨heq, h⟩
        · norm_num at h
      · rintro (h | ⟨_, h⟩)
        · linarith
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · have hfx : 𝒰         (r₂ - r₁) = r₂ - r₁ + 1 := by
        rw [𝓆               ]
        exact ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [hfx]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
      · rintro (h | ⟨h, _⟩) <;> linarith
  · by_cases hmN : m = N
    · -- Case m = N
      have hrhs : ((1 ≤ m ∧ m ≤ N - 1) ∨ (m = 0 ∧ optLT o₁ o₂) ∨ (m = N ∧ optLT o₂ o₁)) ↔
          optLT o₂ o₁ := by
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · exact h
        · intro h; exact Or.inr (Or.inr ⟨hmN, h⟩)
      rw [hrhs, optLT_iff]
      have hx : x = 1 / 2 + (r₂ - r₁) := by
        simp only [x, hmN]; field_simp; ring
      have hfx : 𝒰         x = 1 / 2 + (r₂ - r₁) := by
        rw [hx]; exact 𝒲.mpr                 ⟨by linarith, by linarith⟩
      rw [hfx]
      rcases lt_trichotomy r₂ r₁ with hlt | heq | hgt
      · exact ⟨fun _ => Or.inl hlt, fun _ => Or.inl ⟨by linarith, by linarith⟩⟩
      · rw [heq, sub_self, add_zero]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · linarith
          · norm_num at h
          · exact Or.inr ⟨heq, h⟩
        · rintro (h | ⟨_, h⟩)
          · linarith
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
        · rintro (h | ⟨h, _⟩) <;> linarith
    · by_cases hm_lo : m ≤ N - 1
      · -- Case 1 ≤ m ≤ N - 1: RHS is TRUE!
        have hm1 : 1 ≤ m := by omega
        have hrhs : ((1 ≤ m ∧ m ≤ N - 1) ∨ (m = 0 ∧ optLT o₁ o₂) ∨ (m = N ∧ optLT o₂ o₁)) ↔ True := by
          simp [hm1, hm_lo]
        rw [hrhs, iff_true]
        have hx0 : 0 ≤ x := by
          have : 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (2 * (N : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm1) (le_of_lt h2Npos)
          linarith
        have hx_le : x ≤ 1 / 2 := by
          have hmle : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ N by omega)
          have hdiv : ((m : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ h2Npos (by norm_num)]; linarith
          have hsplit : ((m : ℝ) + 1) / (2 * (N : ℝ)) = (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
          linarith
        have hfx : 𝒰         x = x := 𝒲.mpr                 ⟨hx0, by linarith⟩
        rw [hfx]
        by_cases hx_eq0 : x = 0
        · -- Must have m = 1, r₂ = 0, r₁ = 1/(2N), so t₁ < lstarDefault ≤ t₂
          have hr20 : r₂ = 0 := by
            have : 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (2 * (N : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hm1) (le_of_lt h2Npos)
            linarith
          have hr1top : r₁ = 1 / (2 * (N : ℝ)) := by
            have : 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (2 * (N : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hm1) (le_of_lt h2Npos)
            linarith
          have ht1 : t₁ < lstarDefault := optCoord_top_lt hN o₁ hr1top
          have ht2 : lstarDefault ≤ t₂ := optCoord_zero_ge o₂ hr20
          exact Or.inr (Or.inl ⟨hx_eq0, lt_of_lt_of_le ht1 ht2⟩)
        · by_cases hx_eqh : x = 1 / 2
          · -- Must have m = N - 1, r₂ = 1/(2N), r₁ = 0, so t₂ < lstarDefault ≤ t₁
            have hmle : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ N by omega)
            have hdiv : (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
              have h1 : ((m : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ h2Npos (by norm_num)]; linarith
              have h2 : ((m : ℝ) + 1) / (2 * (N : ℝ)) = (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
              linarith
            have hr10 : r₁ = 0 := by linarith
            have hr2top : r₂ = 1 / (2 * (N : ℝ)) := by linarith
            have ht2 : t₂ < lstarDefault := optCoord_top_lt hN o₂ hr2top
            have ht1 : lstarDefault ≤ t₁ := optCoord_zero_ge o₁ hr10
            exact Or.inr (Or.inr ⟨hx_eqh, lt_of_lt_of_le ht2 ht1⟩)
          · exact Or.inl ⟨lt_of_le_of_ne hx0 (Ne.symm hx_eq0), lt_of_le_of_ne hx_le hx_eqh⟩
      · -- Case N + 1 ≤ m ≤ 2N - 1: RHS is FALSE!
        have hm_ge : N + 1 ≤ m := by omega
        have hrhs : ((1 ≤ m ∧ m ≤ N - 1) ∨ (m = 0 ∧ optLT o₁ o₂) ∨ (m = N ∧ optLT o₂ o₁)) ↔ False := by
          simp only [iff_false, not_or, not_and]; refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
        rw [hrhs, iff_false]
        have hx_ge : 1 / 2 ≤ x := by
          have hm_ge' : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have hdiv : 1 / 2 + 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (2 * (N : ℝ)) := by
            rw [show 1 / 2 + 1 / (2 * (N : ℝ)) = ((N : ℝ) + 1) / (2 * (N : ℝ)) by field_simp]
            exact div_le_div_of_nonneg_right hm_ge' (le_of_lt h2Npos)
          linarith
        have hx_le : x ≤ 1 := by
          have hm_le' : (m : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hm_lt
          have hdiv : (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) ≤ 1 := by
            rw [show (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = ((m : ℝ) + 1) / (2 * (N : ℝ)) by ring]
            exact (div_le_one h2Npos).mpr hm_le'
          linarith
        by_cases hx_eq1 : x = 1
        · -- Must have m = 2N - 1, r₂ = 1/(2N), r₁ = 0, so t₂ < lstarDefault ≤ t₁, hence ¬(t₁ < t₂)!
          have hm_le' : (m : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hm_lt
          have hdiv : (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) ≤ 1 := by
            rw [show (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = ((m : ℝ) + 1) / (2 * (N : ℝ)) by ring]
            exact (div_le_one h2Npos).mpr hm_le'
          have hr10 : r₁ = 0 := by linarith
          have hr2top : r₂ = 1 / (2 * (N : ℝ)) := by linarith
          have ht2 : t₂ < lstarDefault := optCoord_top_lt hN o₂ hr2top
          have ht1 : lstarDefault ≤ t₁ := optCoord_zero_ge o₁ hr10
          rw [hx_eq1, 𝓌            ]
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · linarith
          · exact not_lt_of_ge (le_of_lt (lt_of_lt_of_le ht2 ht1)) h
          · norm_num at h
        · have hfx : 𝒰         x = x := 𝒲.mpr                 ⟨by linarith, lt_of_le_of_ne hx_le hx_eq1⟩
          rw [hfx]
          by_cases hx_eqh : x = 1 / 2
          · -- Must have m = N + 1, r₂ = 0, r₁ = 1/(2N), so t₁ < lstarDefault ≤ t₂, hence ¬(t₂ < t₁)!
            have hm_ge' : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
            have hdiv : 1 / 2 + 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (2 * (N : ℝ)) := by
              rw [show 1 / 2 + 1 / (2 * (N : ℝ)) = ((N : ℝ) + 1) / (2 * (N : ℝ)) by field_simp]
              exact div_le_div_of_nonneg_right hm_ge' (le_of_lt h2Npos)
            have hr20 : r₂ = 0 := by linarith
            have hr1top : r₁ = 1 / (2 * (N : ℝ)) := by linarith
            have ht1 : t₁ < lstarDefault := optCoord_top_lt hN o₁ hr1top
            have ht2 : lstarDefault ≤ t₂ := optCoord_zero_ge o₂ hr20
            rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · linarith
            · linarith
            · exact not_lt_of_ge (le_of_lt (lt_of_lt_of_le ht1 ht2)) h
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
              linarith [lt_of_le_of_ne hx_ge (Ne.symm hx_eqh)]

/-- Lift any order-automorphism `π : JOpen N ≃o JOpen N` to a bijection `UCarrier ≃ UCarrier`
preserving `pi1`, `pi2`, and all shifts by `k / (2 * N)`. -/
noncomputable def liftJOpenAut (N : ℕ) (hN : 2 ≤ N) (π : JOpen N ≃o JOpen N) :
    UCarrier ≃ UCarrier :=
  let ψ : ZMod (2 * N) × Option (JOpen N) ≃ VType :=
    Equiv.ofBijective (psiFun N) (psiFun_bijective N hN)
  let eOpt : Option (JOpen N) ≃ Option (JOpen N) := Equiv.optionCongr π.toEquiv
  let eV : VType ≃ VType := ψ.symm.trans ((Equiv.prodCongr (Equiv.refl _) eOpt).trans ψ)
  have heV_rel : ∀ u v : VType, relA (eV u) (eV v) ↔ relA u v := by
    intro u v
    rcases ψ.surjective u with ⟨⟨j, o₁⟩, rfl⟩
    rcases ψ.surjective v with ⟨⟨k, o₂⟩, rfl⟩
    have h1 : eV (ψ (j, o₁)) = psiFun N (j, eOpt o₁) := by simp [eV, ψ]
    have h2 : eV (ψ (k, o₂)) = psiFun N (k, eOpt o₂) := by simp [eV, ψ]
    rw [h1, h2]
    change relA (psiFun N (j, eOpt o₁)) (psiFun N (k, eOpt o₂)) ↔
      relA (psiFun N (j, o₁)) (psiFun N (k, o₂))
    rw [relA_psiFun_iff N hN, relA_psiFun_iff N hN]
    have hopt : ∀ a b : Option (JOpen N), optLT (eOpt a) (eOpt b) ↔ optLT a b := by
      intro a b
      cases a <;> cases b <;> simp [optLT, eOpt]
    simp only [hopt]
  { toFun
      | Sum.inl v => Sum.inl (eV v)
      | Sum.inr ⟨⟨u, v⟩, h⟩ => Sum.inr ⟨⟨eV u, eV v⟩, (heV_rel u v).mpr h⟩
    invFun
      | Sum.inl v => Sum.inl (eV.symm v)
      | Sum.inr ⟨⟨u, v⟩, h⟩ =>
          Sum.inr ⟨⟨eV.symm u, eV.symm v⟩, by
            rw [← heV_rel, eV.apply_symm_apply, eV.apply_symm_apply]; exact h⟩
    left_inv x := by rcases x with v | ⟨⟨u, v⟩, h⟩ <;> simp
    right_inv x := by rcases x with v | ⟨⟨u, v⟩, h⟩ <;> simp }

/-- Any full `ULang`-automorphism satisfies `PreservesSublang C N` for any `N` if it fixes `C`. -/
lemma preservesSublang_of_aut {A : Set UCarrier} {C : Finset A} {N : ℕ}
    (σ : UCarrier ≃[ULang] UCarrier) (hfix : ∀ a ∈ C, σ a.1 = a.1) :
    PreservesSublang C N σ.toEquiv where
  fix_const := hfix
  map_pi1 x := σ.map_fun (n := 1) (UFunc.pi1 : ULang.Functions 1) (fun _ => x)
  map_pi2 x := σ.map_fun (n := 1) (UFunc.pi2 : ULang.Functions 1) (fun _ => x)
  map_shift k x := σ.map_fun (n := 1) (UFunc.shift ((k : ℚ) / (2 * (N : ℚ))) : ULang.Functions 1) (fun _ => x)

lemma preservesSublang_comp {A : Set UCarrier} {C : Finset A} {N : ℕ}
    {τ₁ τ₂ : UCarrier ≃ UCarrier}
    (h₁ : PreservesSublang C N τ₁) (h₂ : PreservesSublang C N τ₂) :
    PreservesSublang C N (τ₁.trans τ₂) where
  fix_const a ha := by simp [h₁.fix_const a ha, h₂.fix_const a ha]
  map_pi1 x := by simp [h₁.map_pi1, h₂.map_pi1]
  map_pi2 x := by simp [h₁.map_pi2, h₂.map_pi2]
  map_shift k x := by simp [h₁.map_shift, h₂.map_shift]

/-- `L_{2N}`-homogeneity: if two finite tuples `a, b : Fin m → VType` agree on all `L_{2N}`
shifts and `relA`, there is a `PreservesSublang ∅ N` bijection sending `a ↦ b`. -/
lemma exists_sublang_equiv_tuples (N : ℕ) (hN : 2 ≤ N) {m : ℕ} (a b : Fin m → VType)
    (heq : ∀ (i l : Fin m) (j : Fin (2 * N)),
      vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a i) = a l ↔
      vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b i) = b l)
    (hrel : ∀ (i l : Fin m) (j : Fin (2 * N)),
      relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a i)) (a l) ↔
      relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b i)) (b l)) :
    ∃ τ : UCarrier ≃ UCarrier,
      PreservesSublang (A := (∅ : Set UCarrier)) ∅ N τ ∧
      ∀ i : Fin m, τ (Sum.inl (a i)) = Sum.inl (b i) := by
  classical
  have : NeZero (2 * N) := ⟨by omega⟩
  cases m with
  | zero =>
    exact ⟨Equiv.refl UCarrier, preservesSublang_of_aut (FirstOrder.Language.Equiv.refl ULang UCarrier)
      (fun _ h => by simp at h), fun i => i.elim0⟩
  | succ m' =>
    have hnorm : ∀ v : VType, ∃ σ : UCarrier ≃[ULang] UCarrier,
        σ (Sum.inl v) = Sum.inl (cZero, lstarDefault) := by
      intro v
      let S : Set VType := {v}
      have hS : #S < kappa := by
        rw [Cardinal.mk_singleton]
        exact lt_trans (Cardinal.one_lt_aleph0) aleph0_lt_kappa
      refine extend_partial_VType_to_aut S hS (fun _ => (cZero, lstarDefault)) ?_ ?_ |>.imp ?_
      · intro x y q
        have hx : x.1 = v := x.2
        have hy : y.1 = v := y.2
        rw [hx, hy]
        constructor
        · intro h
          have h1 : cadd v.1 (cOfRat q) = v.1 := congrArg Prod.fst h
          have h2 : cOfRat q = cZero := by
            have := congrArg (fun c => csub c v.1) h1
            rwa [cadd_comm, csub_cadd, csub_self] at this
          apply Prod.ext
          · change cadd cZero (cOfRat q) = cZero
            rw [h2, cadd_zero]
          · rfl
        · intro h
          have h1 : cadd cZero (cOfRat q) = cZero := congrArg Prod.fst h
          have h2 : cOfRat q = cZero := by
            rwa [cadd_comm, cadd_zero] at h1
          apply Prod.ext
          · change cadd v.1 (cOfRat q) = v.1
            rw [h2, cadd_zero]
          · rfl
      · intro x y q
        have hx : x.1 = v := x.2
        have hy : y.1 = v := y.2
        rw [hx, hy]
        simp only [relA, vshift, csub_cadd_left, csub_self, lt_irrefl, and_false, or_false]
      · rintro σ hσ; exact hσ ⟨v, rfl⟩
    obtain ⟨σa, hσa⟩ := hnorm (a 0)
    obtain ⟨σb, hσb⟩ := hnorm (b 0)
    let a' : Fin (m' + 1) → VType := fun i => (aut_maps_inl σa (a i)).choose
    let b' : Fin (m' + 1) → VType := fun i => (aut_maps_inl σb (b i)).choose
    have ha'_eq : ∀ i, σa (Sum.inl (a i)) = Sum.inl (a' i) := fun i => (aut_maps_inl σa (a i)).choose_spec
    have hb'_eq : ∀ i, σb (Sum.inl (b i)) = Sum.inl (b' i) := fun i => (aut_maps_inl σb (b i)).choose_spec
    have ha'0 : a' 0 = (cZero, lstarDefault) := Sum.inl.inj ((ha'_eq 0).symm.trans hσa)
    have hb'0 : b' 0 = (cZero, lstarDefault) := Sum.inl.inj ((hb'_eq 0).symm.trans hσb)
    have heq' : ∀ (i l : Fin (m' + 1)) (j : Fin (2 * N)),
        vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i) = a' l ↔
        vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i) = b' l := by
      intro i l j
      have ha_sh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i) = a' l ↔
          vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a i) = a l := by
        constructor
        · intro h
          have h1 := aut_preserves_vshift σa ((j.val : ℚ) / (2 * (N : ℚ))) (ha'_eq i)
          rw [h, ← ha'_eq l] at h1
          exact Sum.inl.inj (σa.injective h1)
        · intro h
          have h1 := aut_preserves_vshift σa ((j.val : ℚ) / (2 * (N : ℚ))) (ha'_eq i)
          rw [h, ha'_eq l] at h1
          exact Sum.inl.inj h1.symm
      have hb_sh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i) = b' l ↔
          vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b i) = b l := by
        constructor
        · intro h
          have h1 := aut_preserves_vshift σb ((j.val : ℚ) / (2 * (N : ℚ))) (hb'_eq i)
          rw [h, ← hb'_eq l] at h1
          exact Sum.inl.inj (σb.injective h1)
        · intro h
          have h1 := aut_preserves_vshift σb ((j.val : ℚ) / (2 * (N : ℚ))) (hb'_eq i)
          rw [h, hb'_eq l] at h1
          exact Sum.inl.inj h1.symm
      rw [ha_sh, hb_sh]
      exact heq i l j
    have hrel' : ∀ (i l : Fin (m' + 1)) (j : Fin (2 * N)),
        relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i)) (a' l) ↔
        relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i)) (b' l) := by
      intro i l j
      have ha_r : relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i)) (a' l) ↔
          relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a i)) (a l) := by
        constructor
        · intro h
          have h1 := aut_preserves_vshift σa ((j.val : ℚ) / (2 * (N : ℚ))) (ha'_eq i)
          have h1' : σa.symm (Sum.inl (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i))) =
              Sum.inl (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a i)) := by
            rw [← h1]; exact σa.symm_apply_apply _
          have h2' : σa.symm (Sum.inl (a' l)) = Sum.inl (a l) := by
            rw [← ha'_eq l]; exact σa.symm_apply_apply _
          exact aut_preserves_relA σa.symm h1' h2' h
        · intro h
          exact aut_preserves_relA σa
            (aut_preserves_vshift σa ((j.val : ℚ) / (2 * (N : ℚ))) (ha'_eq i)) (ha'_eq l) h
      have hb_r : relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i)) (b' l) ↔
          relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b i)) (b l) := by
        constructor
        · intro h
          have h1 := aut_preserves_vshift σb ((j.val : ℚ) / (2 * (N : ℚ))) (hb'_eq i)
          have h1' : σb.symm (Sum.inl (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i))) =
              Sum.inl (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b i)) := by
            rw [← h1]; exact σb.symm_apply_apply _
          have h2' : σb.symm (Sum.inl (b' l)) = Sum.inl (b l) := by
            rw [← hb'_eq l]; exact σb.symm_apply_apply _
          exact aut_preserves_relA σb.symm h1' h2' h
        · intro h
          exact aut_preserves_relA σb
            (aut_preserves_vshift σb ((j.val : ℚ) / (2 * (N : ℚ))) (hb'_eq i)) (hb'_eq l) h
      rw [ha_r, hb_r]
      exact hrel i l j
    -- Decompose a' and b' via ψ
    let ψ : ZMod (2 * N) × Option (JOpen N) ≃ VType :=
      Equiv.ofBijective (psiFun N) (psiFun_bijective N hN)
    let ka : Fin (m' + 1) → ZMod (2 * N) := fun i => (ψ.symm (a' i)).1
    let oa : Fin (m' + 1) → Option (JOpen N) := fun i => (ψ.symm (a' i)).2
    let kb : Fin (m' + 1) → ZMod (2 * N) := fun i => (ψ.symm (b' i)).1
    let ob : Fin (m' + 1) → Option (JOpen N) := fun i => (ψ.symm (b' i)).2
    have hψa : ∀ i, psiFun N (ka i, oa i) = a' i := fun i => ψ.apply_symm_apply (a' i)
    have hψb : ∀ i, psiFun N (kb i, ob i) = b' i := fun i => ψ.apply_symm_apply (b' i)
    have hψ0 : psiFun N (0, none) = (cZero, lstarDefault) := by
      apply Prod.ext
      · apply Subtype.ext
        simp only [psiFun, cOfReal, 𝓓            , 𝓦            , zero_div, optCoord, add_zero,
          𝓱             ]
        rfl
      · rfl
    -- Show ka i = kb i and (oa i = none ↔ ob i = none) for every i
    have hsector : ∀ i : Fin (m' + 1), ka i = kb i ∧ (oa i = none ↔ ob i = none) := by
      intro i
      -- First check none case via equality with vshift (j/(2N)) (a' 0)
      have hnone_a : ∀ j : Fin (2 * N),
          vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' 0) = a' i ↔
          ka i = (j.val : ZMod (2 * N)) ∧ oa i = none := by
        intro j
        have hsh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' 0) =
            psiFun N ((j.val : ZMod (2 * N)), none) := by
          rw [ha'0, ← hψ0]
          have h1 := psiFun_shift N hN 0 (j.val : ZMod (2 * N)) none
          rw [zero_add, 𝒳                      j.isLt] at h1
          exact h1.symm
        rw [hsh, ← hψa i]
        constructor
        · intro h
          have := (psiFun_bijective N hN).1 h
          exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      have hnone_b : ∀ j : Fin (2 * N),
          vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' 0) = b' i ↔
          kb i = (j.val : ZMod (2 * N)) ∧ ob i = none := by
        intro j
        have hsh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' 0) =
            psiFun N ((j.val : ZMod (2 * N)), none) := by
          rw [hb'0, ← hψ0]
          have h1 := psiFun_shift N hN 0 (j.val : ZMod (2 * N)) none
          rw [zero_add, 𝒳                      j.isLt] at h1
          exact h1.symm
        rw [hsh, ← hψb i]
        constructor
        · intro h
          have := (psiFun_bijective N hN).1 h
          exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      cases hoa : oa i with
      | none =>
        let ja : Fin (2 * N) := ⟨(ka i).val, 𝓁           _⟩
        have h1 : vshift ((ja.val : ℚ) / (2 * (N : ℚ))) (a' 0) = a' i :=
          (hnone_a ja).mpr ⟨(𝒵                     _).symm, hoa⟩
        have h2 := (hnone_b ja).mp ((heq' 0 i ja).mp h1)
        exact ⟨(𝒵                     (ka i)).symm.trans h2.1.symm, by simp [h2.2]⟩
      | some wa =>
        have hob_ne : ob i ≠ none := by
          intro hob
          let jb : Fin (2 * N) := ⟨(kb i).val, 𝓁           _⟩
          have h1 : vshift ((jb.val : ℚ) / (2 * (N : ℚ))) (b' 0) = b' i :=
            (hnone_b jb).mpr ⟨(𝒵                     _).symm, hob⟩
          have h2 := (hnone_a jb).mp ((heq' 0 i jb).mpr h1)
          rw [hoa] at h2
          exact absurd h2.2 (by simp)
        -- Since oa i = some wa and ob i = some wb, relA (vshift (j/(2N)) (a' 0)) (a' i) holds iff
        -- (ka i - j).val < N! In particular ka i is the unique j where relA holds at j and fails at j + 1?
        -- Actually at j = ka i: (ka i - j).val = 0 => relA holds (since none < some wa)!
        -- At j = ka i + 1: (ka i - (ka i + 1)).val = 2N - 1 ≥ N => relA fails!
        have hrel_char : ∀ (j : Fin (2 * N)) (k : ZMod (2 * N)) (o : Option (JOpen N)) (ho : o ≠ none),
            relA (psiFun N ((j.val : ZMod (2 * N)), none)) (psiFun N (k, o)) ↔
              (k - (j.val : ZMod (2 * N))).val < N := by
          intro j k o ho
          rw [relA_psiFun_iff N hN]
          cases o with
          | none => exact absurd rfl ho
          | some w =>
            simp only [optLT, and_true, and_false, or_false]
            have hlt2N : (k - (j.val : ZMod (2 * N))).val < 2 * N := 𝓁           _
            omega
        have hrel_a : ∀ j : Fin (2 * N),
            relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' 0)) (a' i) ↔
              (ka i - (j.val : ZMod (2 * N))).val < N := by
          intro j
          have hsh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' 0) =
              psiFun N ((j.val : ZMod (2 * N)), none) := by
            rw [ha'0, ← hψ0]
            have h1 := psiFun_shift N hN 0 (j.val : ZMod (2 * N)) none
            rw [zero_add, 𝒳                      j.isLt] at h1
            exact h1.symm
          rw [hsh, ← hψa i]
          exact hrel_char j (ka i) (oa i) (by simp [hoa])
        have hrel_b : ∀ j : Fin (2 * N),
            relA (vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' 0)) (b' i) ↔
              (kb i - (j.val : ZMod (2 * N))).val < N := by
          intro j
          have hsh : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' 0) =
              psiFun N ((j.val : ZMod (2 * N)), none) := by
            rw [hb'0, ← hψ0]
            have h1 := psiFun_shift N hN 0 (j.val : ZMod (2 * N)) none
            rw [zero_add, 𝒳                      j.isLt] at h1
            exact h1.symm
          rw [hsh, ← hψb i]
          exact hrel_char j (kb i) (ob i) hob_ne
        let j0 : Fin (2 * N) := ⟨(ka i).val, 𝓁           _⟩
        let j1 : Fin (2 * N) := ⟨(ka i + 1).val, 𝓁           _⟩
        have htrue : (kb i - ka i).val < N := by
          have h1 : (ka i - (j0.val : ZMod (2 * N))).val < N := by
            simp [j0]; omega
          have h2 := (hrel_b j0).mp ((hrel' 0 i j0).mp ((hrel_a j0).mpr h1))
          simpa [j0] using h2
        have hfalse : ¬ (kb i - (ka i + 1)).val < N := by
          have h1 : ¬ (ka i - (j1.val : ZMod (2 * N))).val < N := by
            simp only [j1, 𝒵                    , sub_add_eq_sub_sub, sub_self, zero_sub]
            have hneg : (-1 : ZMod (2 * N)).val = 2 * N - 1 := by
              have : (-1 : ZMod (2 * N)) = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
                rw [𝒾            (by omega : 1 ≤ 2 * N), 𝓖                , 𝓑           , zero_sub]
              rw [this, 𝒳                      (by omega)]
            rw [hneg]; omega
          have h2 := mt ((hrel' 0 i j1).mpr ∘ (hrel_b j1).mpr) (mt (hrel_a j1).mp h1)
          simpa [j1, 𝒵                    ] using h2
        have hk_eq : ka i = kb i := by
          by_contra hne
          have hpos : 0 < (kb i - ka i).val := by
            rcases Nat.eq_zero_or_pos (kb i - ka i).val with h0 | hp
            · exfalso; apply hne
              have : kb i - ka i = 0 := by rw [← 𝒵                     (kb i - ka i), h0]; simp
              exact (sub_eq_zero.mp this).symm
            · exact hp
          have hsub1 : (kb i - (ka i + 1)).val = (kb i - ka i).val - 1 := by
            have heq1 : kb i - (ka i + 1) = (kb i - ka i) - 1 := by ring
            rw [heq1]
            have hcast : (kb i - ka i) - 1 = (((kb i - ka i).val - 1 : ℕ) : ZMod (2 * N)) := by
              rw [𝒾            hpos, 𝒵                    , 𝓑           ]
            rw [hcast, 𝒳                      (by have := 𝓁           (kb i - ka i); omega)]
          rw [hsub1] at hfalse
          omega
        exact ⟨hk_eq, by simp [hob_ne]⟩
    -- Build finite partial order-isomorphism on JOpen N
    let SOpen : Set (JOpen N) := {w | ∃ i : Fin (m' + 1), oa i = some w}
    have hSOpen_card : #SOpen < kappa := by
      have hfin : SOpen.Finite := by
        refine Set.Finite.subset (Set.finite_range (fun i : Fin (m' + 1) => oa i) |>.preimage
          (fun _ _ _ _ h => Option.some.inj h)) ?_
        rintro w ⟨i, hi⟩; exact ⟨i, hi⟩
      exact lt_trans hfin.lt_aleph0 aleph0_lt_kappa
    let idxOf (w : SOpen) : Fin (m' + 1) := w.2.choose
    have hidxOf (w : SOpen) : oa (idxOf w) = some w.1 := w.2.choose_spec
    have hob_some : ∀ w : SOpen, ∃ wb : JOpen N, ob (idxOf w) = some wb := by
      intro w
      cases h : ob (idxOf w) with
      | none =>
        have h1 := ((hsector (idxOf w)).2).mpr h
        rw [hidxOf w] at h1
        exact absurd h1 (by simp)
      | some wb => exact ⟨wb, rfl⟩
    let fOpen (w : SOpen) : JOpen N := (hob_some w).choose
    have hfOpen_spec (w : SOpen) : ob (idxOf w) = some (fOpen w) := (hob_some w).choose_spec
    have hord_idx : ∀ i l : Fin (m' + 1), optLT (oa i) (oa l) ↔ optLT (ob i) (ob l) := by
      intro i l
      let j : Fin (2 * N) := ⟨(ka l - ka i).val, 𝓁           _⟩
      have hj_eq : j.val = (ka l - ka i).val := rfl
      have hsh_a : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (a' i) = psiFun N (ka l, oa i) := by
        rw [← hψa i, hj_eq, ← psiFun_shift N hN (ka i) (ka l - ka i) (oa i)]
        congr 1
        simp
      have hsh_b : vshift ((j.val : ℚ) / (2 * (N : ℚ))) (b' i) = psiFun N (kb l, ob i) := by
        rw [← hψb i, hj_eq, (hsector i).1, (hsector l).1,
          ← psiFun_shift N hN (kb i) (kb l - kb i) (ob i)]
        congr 1
        simp
      have h1 := hrel' i l j
      rw [hsh_a, ← hψa l, hsh_b, ← hψb l, relA_psiFun_iff N hN, relA_psiFun_iff N hN] at h1
      simp only [sub_self, 𝓓            , show ¬ (1 ≤ 0) by omega, false_and, false_or,
        true_and, show (0 : ℕ) ≠ N by omega, or_false] at h1
      exact h1
    have hfOpen_ord : ∀ u v : SOpen, u.1 < v.1 ↔ fOpen u < fOpen v := by
      intro u v
      have h1 := hord_idx (idxOf u) (idxOf v)
      rw [hidxOf u, hidxOf v, hfOpen_spec u, hfOpen_spec v] at h1
      exact h1
    obtain ⟨π, hπ⟩ := special_exists_orderIso_extend (jopenFiltration N hN) SOpen hSOpen_card
      fOpen hfOpen_ord
    let τMid : UCarrier ≃ UCarrier := liftJOpenAut N hN π
    have hτMid_pres : PreservesSublang (A := (∅ : Set UCarrier)) ∅ N τMid := by
      refine ⟨fun _ h => by simp at h, ?_, ?_, ?_⟩
      · intro x; rcases x with v | ⟨⟨u, v⟩, h⟩ <;> rfl
      · intro x; rcases x with v | ⟨⟨u, v⟩, h⟩ <;> rfl
      · intro k x
        rcases x with v | ⟨⟨u, v⟩, h⟩
        · change Sum.inl _ = Sum.inl _
          congr 1
          rcases ψ.surjective v with ⟨⟨c, o⟩, rfl⟩
          -- vshift (k/(2N)) (psiFun N (c, o)) = psiFun N (c + k, o)
          have hkv : ∀ (k : ℤ) (c' : ZMod (2 * N)) (o' : Option (JOpen N)),
              vshift ((k : ℚ) / (2 * (N : ℚ))) (psiFun N (c', o')) =
                psiFun N (c' + (k : ZMod (2 * N)), o') := by
            intro k c' o'
            let j : ZMod (2 * N) := (k : ZMod (2 * N))
            have h1 := psiFun_shift N hN c' j o'
            rw [h1]
            apply Prod.ext
            · change cadd _ (cOfRat ((k : ℚ) / (2 * (N : ℚ)))) =
                cadd _ (cOfRat ((j.val : ℚ) / (2 * (N : ℚ))))
              congr 1
              apply Subtype.ext
              change 𝒰         (((k : ℚ) / (2 * (N : ℚ)) : ℚ) : ℝ) =
                𝒰         (((j.val : ℚ) / (2 * (N : ℚ)) : ℚ) : ℝ)
              push_cast
              have hmod : (j.val : ℤ) ≡ k [ZMOD (2 * N : ℕ)] := by
                rw [← 𝔍                          ]
                simp [j]
              rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
              have hq' : (k : ℝ) / (2 * (N : ℝ)) = (j.val : ℝ) / (2 * (N : ℝ)) - (q : ℝ) := by
                have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
                have hcast : (j.val : ℝ) - (k : ℝ) = (2 * (N : ℝ)) * (q : ℝ) := by exact_mod_cast hq
                field_simp; linarith
              rw [hq', sub_eq_add_neg, ← Int.cast_neg, 𝒻                    ]
            · rfl
          have hL : vshift ((k : ℚ) / (2 * (N : ℚ))) (ψ (c, o)) = ψ (c + (k : ZMod (2 * N)), o) :=
            hkv k c o
          have hR : vshift ((k : ℚ) / (2 * (N : ℚ))) (ψ (c, Equiv.optionCongr π.toEquiv o)) =
              ψ (c + (k : ZMod (2 * N)), Equiv.optionCongr π.toEquiv o) :=
            hkv k c (Equiv.optionCongr π.toEquiv o)
          change ψ ((Equiv.prodCongr (Equiv.refl _) (Equiv.optionCongr π.toEquiv))
            (ψ.symm (vshift ((k : ℚ) / (2 * (N : ℚ))) (ψ (c, o))))) =
            vshift ((k : ℚ) / (2 * (N : ℚ))) (ψ ((Equiv.prodCongr (Equiv.refl _)
              (Equiv.optionCongr π.toEquiv)) (ψ.symm (ψ (c, o)))))
          rw [hL, ψ.symm_apply_apply, ψ.symm_apply_apply]
          exact hR.symm
        · rfl
    have hτMid_map : ∀ i : Fin (m' + 1), τMid (Sum.inl (a' i)) = Sum.inl (b' i) := by
      intro i
      change Sum.inl (ψ ((Equiv.prodCongr (Equiv.refl _) (Equiv.optionCongr π.toEquiv))
        (ψ.symm (a' i)))) = Sum.inl (b' i)
      congr 1
      have hsymm : ψ.symm (a' i) = (ka i, oa i) := rfl
      rw [hsymm, ← hψb i]
      change psiFun N (ka i, Equiv.optionCongr π.toEquiv (oa i)) = psiFun N (kb i, ob i)
      congr 1
      apply Prod.ext
      · exact (hsector i).1
      · cases hoa : oa i with
        | none =>
          have hob := ((hsector i).2).mp hoa
          rw [hob]; rfl
        | some wi =>
          have hmem : wi ∈ SOpen := ⟨i, hoa⟩
          have h1 : Equiv.optionCongr π.toEquiv (some wi) = some (fOpen ⟨wi, hmem⟩) := by
            simp [hπ ⟨wi, hmem⟩]
          rw [h1]
          have heq_opt : ob i = ob (idxOf ⟨wi, hmem⟩) := by
            have hlt1 := hord_idx i (idxOf ⟨wi, hmem⟩)
            have hlt2 := hord_idx (idxOf ⟨wi, hmem⟩) i
            rw [hoa, hidxOf ⟨wi, hmem⟩] at hlt1 hlt2
            have hn1 : ¬ optLT (ob i) (ob (idxOf ⟨wi, hmem⟩)) := by
              rw [← hlt1]; simp [optLT]
            have hn2 : ¬ optLT (ob (idxOf ⟨wi, hmem⟩)) (ob i) := by
              rw [← hlt2]; simp [optLT]
            rw [hfOpen_spec ⟨wi, hmem⟩] at hn1 hn2 ⊢
            cases hob : ob i with
            | none =>
              have hbad := ((hsector i).2).mpr hob
              rw [hoa] at hbad; exact absurd hbad (by simp)
            | some wbi =>
              rw [hob] at hn1 hn2
              simp only [optLT] at hn1 hn2
              exact congrArg some (le_antisymm (le_of_not_gt hn2) (le_of_not_gt hn1))
          rw [heq_opt, hfOpen_spec ⟨wi, hmem⟩]
    let τ : UCarrier ≃ UCarrier := (σa.toEquiv.trans τMid).trans σb.symm.toEquiv
    have hτ_pres : PreservesSublang (A := (∅ : Set UCarrier)) ∅ N τ :=
      preservesSublang_comp
        (preservesSublang_comp
          (preservesSublang_of_aut σa (fun _ h => by simp at h))
          hτMid_pres)
        (preservesSublang_of_aut σb.symm (fun _ h => by simp at h))
    refine ⟨τ, hτ_pres, fun i => ?_⟩
    change σb.symm (τMid (σa (Sum.inl (a i)))) = Sum.inl (b i)
    rw [ha'_eq i, hτMid_map i, ← hb'_eq i]
    exact σb.symm_apply_apply _

/-! ### Section 4D: `κ`-saturation of `UCarrier` -/

/-- Local transitivity of `relA` inside any circle ball of radius `< 1/8`. -/
lemma circle_mem_Ioo_of_cdist_lt {x r : Circle} (hr0 : 0 < r.1) (hrh : r.1 < 1 / 2)
    (hcd : cdist x r < min r.1 (1 / 2 - r.1)) : 0 < x.1 ∧ x.1 < 1 / 2 := by
  have h1 : cdist x r < r.1 := lt_of_lt_of_le hcd (min_le_left _ _)
  have h2 : cdist x r < 1 / 2 - r.1 := lt_of_lt_of_le hcd (min_le_right _ _)
  by_cases hle : x.1 ≤ r.1
  · refine ⟨?_, by linarith⟩
    have hrx : (csub r x).1 = r.1 - x.1 := by rw [csub_val, if_pos hle]
    rcases min_lt_iff.mp h1 with ha | hb
    · rw [csub_val] at ha; split_ifs at ha <;> linarith [x.2.1]
    · linarith
  · refine ⟨by linarith, ?_⟩
    have hxr : (csub x r).1 = x.1 - r.1 := by rw [csub_val, if_pos (le_of_not_ge hle)]
    have hrx : (csub r x).1 = r.1 - x.1 + 1 := by rw [csub_val, if_neg hle]
    have hmin : cdist x r = (csub x r).1 := by
      rw [cdist]
      rcases min_lt_iff.mp h1 with ha | hb
      · exact min_eq_left (by linarith [x.2.2])
      · exfalso; linarith [x.2.2]
    linarith

lemma circle_gt_half_of_cdist_lt {x r : Circle} (hrh : 1 / 2 < r.1) (_hr1 : r.1 < 1)
    (hcd : cdist x r < min (r.1 - 1 / 2) (1 - r.1)) : 1 / 2 < x.1 := by
  by_cases hle : r.1 ≤ x.1
  · linarith
  · have h1 : cdist x r < r.1 - 1 / 2 := lt_of_lt_of_le hcd (min_le_left _ _)
    have h2 : cdist x r < 1 - r.1 := lt_of_lt_of_le hcd (min_le_right _ _)
    have hxr : (csub x r).1 = x.1 - r.1 + 1 := by rw [csub_val, if_neg hle]
    have hrx : (csub r x).1 = r.1 - x.1 := by rw [csub_val, if_pos (le_of_not_ge hle)]
    have hmin : cdist x r = (csub r x).1 := by
      rw [cdist]
      rcases min_lt_iff.mp h2 with ha | hb
      · exfalso; linarith [x.2.1]
      · exact min_eq_right (by linarith [x.2.1])
    linarith

lemma csub_add_csub_of_ne (a b : Circle) (h : a ≠ b) : (csub a b).1 + (csub b a).1 = 1 := by
  simp only [csub_val]
  split_ifs with h1 h2 h3
  · exact absurd (Subtype.ext (le_antisymm h2 h1)) h
  · ring
  · ring
  · linarith

lemma relA_trans_local {r : Circle} {p q s : VType}
    (hp : cdist p.1 r < 1 / 8) (hq : cdist q.1 r < 1 / 8) (hs : cdist s.1 r < 1 / 8)
    (hpq : relA p q) (hqs : relA q s) : relA p s := by
  have hpq_d : cdist p.1 q.1 < 1 / 4 := by
    have := cdist_triangle p.1 r q.1; rw [cdist_comm r q.1] at this; linarith
  have hqs_d : cdist q.1 s.1 < 1 / 4 := by
    have := cdist_triangle q.1 r s.1; rw [cdist_comm r s.1] at this; linarith
  have hps_d : cdist p.1 s.1 < 1 / 4 := by
    have := cdist_triangle p.1 r s.1; rw [cdist_comm r s.1] at this; linarith
  have h1 : (csub q.1 p.1).1 < 1 / 4 := by
    rcases hpq with ⟨h0, hhalf⟩ | ⟨h0, _⟩ | ⟨hhalf, _⟩
    · rw [cdist_comm, cdist, min_lt_iff] at hpq_d
      rcases hpq_d with hlt | hlt
      · exact hlt
      · exfalso
        have hsum : (csub q.1 p.1).1 + (csub p.1 q.1).1 = 1 := by
          have hne : p.1 ≠ q.1 := fun h => by rw [h, csub_self] at h0; exact lt_irrefl _ h0
          exact csub_add_csub_of_ne _ _ hne.symm
        linarith
    · linarith
    · exfalso
      rw [cdist_comm, cdist] at hpq_d
      have hsum : (csub q.1 p.1).1 + (csub p.1 q.1).1 = 1 := by
        have hne : p.1 ≠ q.1 := fun h => by rw [h, csub_self] at hhalf; norm_num [cZero] at hhalf
        exact csub_add_csub_of_ne _ _ hne.symm
      rw [min_lt_iff] at hpq_d
      rcases hpq_d with h | h <;> linarith
  have h2 : (csub s.1 q.1).1 < 1 / 4 := by
    rcases hqs with ⟨h0, hhalf⟩ | ⟨h0, _⟩ | ⟨hhalf, _⟩
    · rw [cdist_comm, cdist, min_lt_iff] at hqs_d
      rcases hqs_d with hlt | hlt
      · exact hlt
      · exfalso
        have hsum : (csub s.1 q.1).1 + (csub q.1 s.1).1 = 1 := by
          have hne : q.1 ≠ s.1 := fun h => by rw [h, csub_self] at h0; exact lt_irrefl _ h0
          exact csub_add_csub_of_ne _ _ hne.symm
        linarith
    · linarith
    · exfalso
      rw [cdist_comm, cdist] at hqs_d
      have hsum : (csub s.1 q.1).1 + (csub q.1 s.1).1 = 1 := by
        have hne : q.1 ≠ s.1 := fun h => by rw [h, csub_self] at hhalf; norm_num [cZero] at hhalf
        exact csub_add_csub_of_ne _ _ hne.symm
      rw [min_lt_iff] at hqs_d
      rcases hqs_d with h | h <;> linarith
  have hadd_sub : (csub s.1 p.1).1 = (csub s.1 q.1).1 + (csub q.1 p.1).1 := by
    have hsum_c : cadd (csub s.1 q.1) (csub q.1 p.1) = csub s.1 p.1 := by
      have hc : cadd (cadd p.1 (csub q.1 p.1)) (csub s.1 q.1) = s.1 := by
        rw [cadd_csub, cadd_csub]
      rw [cadd_assoc, cadd_comm (csub q.1 p.1)] at hc
      have := congrArg (fun c => csub c p.1) hc
      rwa [cadd_comm p.1, csub_cadd] at this
    rw [← hsum_c, cadd_val, if_pos (by linarith)]
  by_cases hd0 : (csub s.1 p.1).1 = 0
  · have hq0 : (csub q.1 p.1).1 = 0 := by linarith [(csub s.1 q.1).2.1, (csub q.1 p.1).2.1]
    have hs0 : (csub s.1 q.1).1 = 0 := by linarith [(csub s.1 q.1).2.1, (csub q.1 p.1).2.1]
    have ht1 : p.2 < q.2 := by
      rcases hpq with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
      · linarith
    have ht2 : q.2 < s.2 := by
      rcases hqs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
      · linarith
    exact Or.inr (Or.inl ⟨hd0, lt_trans ht1 ht2⟩)
  · exact Or.inl ⟨lt_of_le_of_ne (csub s.1 p.1).2.1 (Ne.symm hd0), by linarith⟩

/-- Helpers for building `ULang[[A]]` terms and formulas. -/
def uTermA {A : Set UCarrier} {α : Type*} (f : UFunc) (t : ULang[[A]].Term α) :
    ULang[[A]].Term α :=
  Term.func (l := 1) (Sum.inl f : ULang[[A]].Functions 1) (fun _ => t)

lemma uTermA_realize {A : Set UCarrier} {α : Type*} (f : UFunc)
    (t : ULang[[A]].Term α) (v : α → UCarrier) :
    (uTermA f t).realize v =
      Structure.funMap (L := ULang) (M := UCarrier) (n := 1) (f : ULang.Functions 1)
        (fun _ => t.realize v) := rfl

lemma funMap_shift_inl (q : ℚ) (v : VType) :
    Structure.funMap (L := ULang) (M := UCarrier) (n := 1) (UFunc.shift q : ULang.Functions 1)
      (fun _ => Sum.inl v) = Sum.inl (vshift q v) := rfl

def constTermA {A : Set UCarrier} {α : Type*} (a : A) : ULang[[A]].Term α :=
  Term.func (l := 0) (Sum.inr a : ULang[[A]].Functions 0) Fin.elim0

lemma constTermA_realize {A : Set UCarrier} {α : Type*} (a : A) (v : α → UCarrier) :
    (constTermA a).realize v = a.1 := rfl

def liftFormA {A : Set UCarrier} {α : Type*} (φ : ULang.Formula α) : ULang[[A]].Formula α :=
  (ULang.lhomWithConstants A).onFormula φ

lemma liftFormA_realize {A : Set UCarrier} {α : Type*} (φ : ULang.Formula α) (v : α → UCarrier) :
    (liftFormA (A := A) φ).Realize v ↔ φ.Realize v :=
  LHom.realize_onFormula (ULang.lhomWithConstants A) φ

def relAFormA {A : Set UCarrier} (t₁ t₂ : ULang[[A]].Term (Fin 1)) : ULang[[A]].Formula (Fin 1) :=
  (liftFormA (A := A) relAFormula).subst ![t₁, t₂]

lemma relAFormA_realize {A : Set UCarrier} (t₁ t₂ : ULang[[A]].Term (Fin 1)) (c : UCarrier) :
    (relAFormA t₁ t₂).Realize (fun _ : Fin 1 => c) ↔
      relAFormula.Realize (![t₁.realize (fun _ => c), t₂.realize (fun _ => c)] : Fin 2 → UCarrier) := by
  simp only [relAFormA, Formula.Realize, BoundedFormula.realize_subst]
  have h1 : (liftFormA (A := A) relAFormula).Realize
      (fun a : Fin 2 => Term.realize (fun _ : Fin 1 => c) (![t₁, t₂] a)) ↔
      relAFormula.Realize (fun a : Fin 2 => Term.realize (fun _ : Fin 1 => c) (![t₁, t₂] a)) :=
    liftFormA_realize relAFormula _
  change (liftFormA (A := A) relAFormula).Realize
    (fun a : Fin 2 => Term.realize (fun _ : Fin 1 => c) (![t₁, t₂] a)) ↔ _
  rw [h1]
  apply iff_of_eq
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Zorn extension of a finitely satisfiable set of 1-formulas to a maximal one. -/
lemma exists_maximal_finitely_sat {A : Set UCarrier}
    (Φ : Set (ULang[[A]].Formula (Fin 1)))
    (hΦ : ∀ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Φ →
      ∃ c : UCarrier, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) :
    ∃ Ψ : Set (ULang[[A]].Formula (Fin 1)),
      Φ ⊆ Ψ ∧
      (∀ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ →
        ∃ c : UCarrier, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) ∧
      (∀ φ : ULang[[A]].Formula (Fin 1), φ ∈ Ψ ∨ φ.not ∈ Ψ) ∧
      (∀ (Δ : Finset (ULang[[A]].Formula (Fin 1))) (ψ : ULang[[A]].Formula (Fin 1)),
        (Δ : Set _) ⊆ Ψ →
        (∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → ψ.Realize (fun _ : Fin 1 => c)) →
        ψ ∈ Ψ) := by
  classical
  let FinSat : Set (Set (ULang[[A]].Formula (Fin 1))) :=
    {S | ∀ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ S →
      ∃ c : UCarrier, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)}
  have hchain : ∀ c ⊆ FinSat, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ FinSat, ∀ S ∈ c, S ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ?_, fun S hS => 𝓍                        hS⟩
    intro Δ hΔ
    have hfin : ∃ S ∈ c, (Δ : Set _) ⊆ S := by
      induction Δ using 𝔁                with
      | empty =>
        rcases hne with ⟨S, hS⟩
        exact ⟨S, hS, by simp⟩
      | @insert a s _ ih =>
        have ha : a ∈ ⋃₀ c := hΔ (𝒞                      a s)
        rcases 𝓉.mp              ha with ⟨S₁, hS₁, haS₁⟩
        have hs : (s : Set _) ⊆ ⋃₀ c := fun x hx => hΔ (𝒜                        hx)
        rcases ih hs with ⟨S₂, hS₂, hsS₂⟩
        rcases hch.total hS₁ hS₂ with h12 | h21
        · refine ⟨S₂, hS₂, ?_⟩
          intro x hx
          rcases 𝓔.mp                 hx with rfl | hxs
          · exact h12 haS₁
          · exact hsS₂ hxs
        · refine ⟨S₁, hS₁, ?_⟩
          intro x hx
          rcases 𝓔.mp                 hx with rfl | hxs
          · exact haS₁
          · exact h21 (hsS₂ hxs)
    rcases hfin with ⟨S, hSc, hΔS⟩
    exact hc hSc Δ hΔS
  obtain ⟨Ψ, hΦΨ, hΨ_max⟩ := zorn_subset_nonempty FinSat hchain Φ hΦ
  have hΨ_fin : Ψ ∈ FinSat := hΨ_max.prop
  have hΨ_complete : ∀ φ, φ ∈ Ψ ∨ φ.not ∈ Ψ := by
    intro φ
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨h1, h2⟩
    have hnot1 : insert φ Ψ ∉ FinSat := fun hmem =>
      h1 (by rw [hΨ_max.eq_of_subset hmem (𝓋                 _ _)]; exact 𝒶              _ _)
    have hnot2 : insert φ.not Ψ ∉ FinSat := fun hmem =>
      h2 (by rw [hΨ_max.eq_of_subset hmem (𝓋                 _ _)]; exact 𝒶              _ _)
    simp only [FinSat, Set.mem_ofPred_eq, not_forall, not_exists] at hnot1 hnot2
    rcases hnot1 with ⟨Δ₁, hΔ₁, hunsat₁⟩
    rcases hnot2 with ⟨Δ₂, hΔ₂, hunsat₂⟩
    let Δ : Finset (ULang[[A]].Formula (Fin 1)) := (Δ₁.erase φ) ∪ (Δ₂.erase φ.not)
    have hΔsub : (Δ : Set _) ⊆ Ψ := by
      intro ψ hψ
      simp only [Δ, 𝒿               , 𝔃               , 𝓇            , Set.mem_sdiff,
        𝒦                    ] at hψ
      rcases hψ with ⟨h, hne⟩ | ⟨h, hne⟩
      · exact (𝒥.mp                  (hΔ₁ h)).resolve_left hne
      · exact (𝒥.mp                  (hΔ₂ h)).resolve_left hne
    obtain ⟨c, hc⟩ := hΨ_fin Δ hΔsub
    by_cases hφc : φ.Realize (fun _ : Fin 1 => c)
    · rcases hunsat₁ c with ⟨ψ, hψ, hnψ⟩
      apply hnψ
      by_cases hEq : ψ = φ
      · exact hEq ▸ hφc
      · exact hc ψ (𝒬                     _ (𝓗.mpr                ⟨hEq, hψ⟩))
    · rcases hunsat₂ c with ⟨ψ, hψ, hnψ⟩
      apply hnψ
      by_cases hEq : ψ = φ.not
      · rw [hEq, Formula.realize_not]; exact hφc
      · exact hc ψ (𝒱                      _ (𝓗.mpr                ⟨hEq, hψ⟩))
  have hΨ_closed : ∀ (Δ : Finset (ULang[[A]].Formula (Fin 1))) (ψ : ULang[[A]].Formula (Fin 1)),
      (Δ : Set _) ⊆ Ψ →
      (∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → ψ.Realize (fun _ : Fin 1 => c)) →
      ψ ∈ Ψ := by
    intro Δ ψ hΔ himp
    rcases hΨ_complete ψ with hmem | hnot
    · exact hmem
    · exfalso
      have hsub : ((insert ψ.not Δ : Finset _) : Set _) ⊆ Ψ := by
        intro χ hχ
        rcases 𝓔.mp                 hχ with rfl | hχΔ
        · exact hnot
        · exact hΔ hχΔ
      obtain ⟨c, hc⟩ := hΨ_fin (insert ψ.not Δ) hsub
      have h1 : ψ.Realize (fun _ : Fin 1 => c) :=
        himp c (fun φ hφ => hc φ (𝒜                        hφ))
      have h2 : ¬ ψ.Realize (fun _ : Fin 1 => c) := by
        simpa [Formula.realize_not] using hc ψ.not (𝒞                      _ _)
      exact h2 h1
  exact ⟨Ψ, hΦΨ, hΨ_fin, hΨ_complete, hΨ_closed⟩

/-- Given a maximal finitely satisfiable `Ψ`, a vertex-valued term `tx` (with `evalX`), and a
constant vertex term `tb` (evaluating to `Sum.inl b₀`), extract the unique circle limit point
`r : Circle` localizing `evalX` in `Ψ`. -/
lemma localize_circle_coord {A : Set UCarrier}
    (Ψ : Set (ULang[[A]].Formula (Fin 1)))
    (hΨ_fin : ∀ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ →
      ∃ c : UCarrier, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c))
    (hΨ_comp : ∀ φ, φ ∈ Ψ ∨ φ.not ∈ Ψ)
    (_hΨ_cl : ∀ (Δ : Finset (ULang[[A]].Formula (Fin 1))) (ψ : ULang[[A]].Formula (Fin 1)),
      (Δ : Set _) ⊆ Ψ →
      (∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → ψ.Realize (fun _ : Fin 1 => c)) →
      ψ ∈ Ψ)
    (tx : ULang[[A]].Term (Fin 1)) (evalX : UCarrier → VType)
    (htx : ∀ c : UCarrier, tx.realize (fun _ : Fin 1 => c) = Sum.inl (evalX c))
    (tb : ULang[[A]].Term (Fin 1)) (b₀ : VType)
    (htb : ∀ c : UCarrier, tb.realize (fun _ : Fin 1 => c) = Sum.inl b₀) :
    ∃ r : Circle, ∀ ε : ℝ, 0 < ε →
      ∃ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ ∧
        ∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → cdist (evalX c).1 r < ε := by
  classical
  -- Helper: realization of shifted tb
  let tbShift (q : ℚ) : ULang[[A]].Term (Fin 1) := uTermA (UFunc.shift q) tb
  have htbShift : ∀ (q : ℚ) (c : UCarrier), (tbShift q).realize (fun _ : Fin 1 => c) = Sum.inl (vshift q b₀) := by
    intro q c; simp [tbShift, uTermA_realize, htb c, Structure.funMap]
  by_cases heq0 : tb.equal tx ∈ Ψ
  · refine ⟨b₀.1, fun ε hε => ⟨{tb.equal tx}, by simp [heq0], fun c hc => ?_⟩⟩
    have h1 := hc (tb.equal tx) (𝒢                         _)
    simp only [Formula.realize_equal, htb c, htx c] at h1
    have hv : b₀ = evalX c := Sum.inl.inj h1
    rw [← hv, cdist, csub_self]; simpa [cZero] using hε
  · by_cases heqh : (tbShift (1 / 2)).equal tx ∈ Ψ
    · refine ⟨(vshift (1 / 2) b₀).1, fun ε hε => ⟨{(tbShift (1 / 2)).equal tx}, by simp only [𝒩                   , Set.singleton_subset_iff]; exact heqh, fun c hc => ?_⟩⟩
      have h1 := hc ((tbShift (1 / 2)).equal tx) (𝒢                         _)
      simp only [Formula.realize_equal, htbShift _ c, htx c] at h1
      have hv : vshift (1 / 2) b₀ = evalX c := Sum.inl.inj h1
      rw [← hv, cdist, csub_self]; simpa [cZero] using hε
    · -- By relA_four_way, either relAFormA tb tx ∈ Ψ or relAFormA (tbShift (1/2)) tx ∈ Ψ
      have hne0 : (tb.equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left heq0
      have hneh : ((tbShift (1 / 2)).equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left heqh
      have hhalf_or : relAFormA tb tx ∈ Ψ ∨ relAFormA (tbShift (1 / 2)) tx ∈ Ψ := by
        by_contra hneither
        push Not at hneither
        have hn1 : (relAFormA tb tx).not ∈ Ψ := (hΨ_comp _).resolve_left hneither.1
        have hn2 : (relAFormA (tbShift (1 / 2)) tx).not ∈ Ψ := (hΨ_comp _).resolve_left hneither.2
        let Δ : Finset (ULang[[A]].Formula (Fin 1)) :=
          {(tb.equal tx).not, ((tbShift (1 / 2)).equal tx).not,
           (relAFormA tb tx).not, (relAFormA (tbShift (1 / 2)) tx).not}
        have hΔ : (Δ : Set _) ⊆ Ψ := by
          intro φ hφ; simp only [Δ, 𝒪                , 𝒩                   , 𝒥                 ,
            𝒦                    ] at hφ
          rcases hφ with rfl | rfl | rfl | rfl <;> assumption
        obtain ⟨c, hc⟩ := hΨ_fin Δ hΔ
        have c1 : evalX c ≠ b₀ := by
          intro h
          have := hc _ (𝒞                      _ _)
          simp only [Formula.realize_not, Formula.realize_equal, htb c, htx c] at this
          exact this (congrArg Sum.inl h.symm)
        have c2 : evalX c ≠ vshift (1 / 2) b₀ := by
          intro h
          have := hc _ (𝒜                        (𝒞                      _ _))
          simp only [Formula.realize_not, Formula.realize_equal, htbShift _ c, htx c] at this
          exact this (congrArg Sum.inl h.symm)
        have c3 : ¬ relA b₀ (evalX c) := by
          have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _)))
          simp only [Formula.realize_not, relAFormA_realize, htb c, htx c, realize_relAFormula] at this
          exact this
        have c4 : ¬ relA (vshift (1 / 2) b₀) (evalX c) := by
          have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _))))
          simp only [Formula.realize_not, relAFormA_realize, htbShift _ c, htx c, realize_relAFormula] at this
          exact this
        rcases relA_four_way b₀ (evalX c) with h | h | h | h
        · exact c1 h
        · exact c2 h
        · exact c3 h
        · exact c4 h
      -- Choose b₁ (either b₀ or vshift (1/2) b₀) with relAFormA tb₁ tx ∈ Ψ
      have hex_b1 : ∃ (tb₁ : ULang[[A]].Term (Fin 1)) (b₁ : VType),
          (∀ (c : UCarrier), tb₁.realize (fun _ : Fin 1 => c) = Sum.inl b₁) ∧ relAFormA tb₁ tx ∈ Ψ := by
        rcases hhalf_or with h | h
        · exact ⟨tb, b₀, htb, h⟩
        · exact ⟨tbShift (1 / 2), vshift (1 / 2) b₀, htbShift (1 / 2), h⟩
      obtain ⟨tb₁, b₁, htb₁, hrel₁⟩ := hex_b1
      let tb₁S (q : ℚ) : ULang[[A]].Term (Fin 1) := uTermA (UFunc.shift q) tb₁
      have htb₁S : ∀ (q : ℚ) (c : UCarrier), (tb₁S q).realize (fun _ : Fin 1 => c) = Sum.inl (vshift q b₁) := by
        intro q c; simp [tb₁S, uTermA_realize, htb₁ c, Structure.funMap]
      -- Define CutSet := { (q : ℝ) | 0 < q < 1/2 ∧ relAFormA (tb₁S q) tx ∈ Ψ }
      let Cut : Set ℝ := {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧
        relAFormA (tb₁S q) tx ∈ Ψ}
      have hCut_bdd : BddAbove Cut := ⟨1 / 2, by rintro _ ⟨q, rfl, _, h2, _⟩; exact le_of_lt h2⟩
      let δ : ℝ := if Cut.Nonempty then sSup Cut else 0
      have hδ0 : 0 ≤ δ := by
        dsimp only [δ]
        split_ifs with hne
        · rcases hne with ⟨x, q, rfl, hq0, _, _⟩
          exact le_trans (le_of_lt hq0) (le_csSup hCut_bdd ⟨q, rfl, hq0, by assumption, by assumption⟩)
        · exact le_rfl
      have hδh : δ ≤ 1 / 2 := by
        dsimp only [δ]
        split_ifs with hne
        · exact csSup_le hne (by rintro _ ⟨q, rfl, _, h2, _⟩; exact le_of_lt h2)
        · norm_num
      -- Key monotonicity: if relAFormA (tb₁S q) tx ∈ Ψ (with 0 < q < 1/2), then for any c realizing
      -- relAFormA tb₁ tx and relAFormA (tb₁S q) tx, (csub (evalX c).1 b₁.1).1 ≥ q!
      have hlo_bound : ∀ {q : ℚ}, 0 < (q : ℝ) → (q : ℝ) < 1 / 2 →
          ∀ {c : UCarrier}, relA b₁ (evalX c) → relA (vshift q b₁) (evalX c) →
          (q : ℝ) ≤ (csub (evalX c).1 b₁.1).1 := by
        intro q hq0 hqh c hr1 hr2
        have hqval : (cOfRat q).1 = (q : ℝ) := cOfReal_of_mem (le_of_lt hq0) (by linarith)
        have hd1 : (csub (evalX c).1 b₁.1).1 ≤ 1 / 2 := by
          rcases hr1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have hd2 : (csub (evalX c).1 (cadd b₁.1 (cOfRat q))).1 ≤ 1 / 2 := by
          simp only [relA, vshift] at hr2
          rcases hr2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        rw [csub_cadd_left, csub_val, hqval] at hd2
        split_ifs at hd2 with hle
        · exact hle
        · exfalso; linarith [(csub (evalX c).1 b₁.1).2.1]
      -- And if ¬ relA (vshift q b₁) (evalX c) and relA b₁ (evalX c) (with 0 < q < 1/2),
      -- then (csub (evalX c).1 b₁.1).1 ≤ q!
      have hhi_bound : ∀ {q : ℚ}, 0 < (q : ℝ) → (q : ℝ) < 1 / 2 →
          ∀ {c : UCarrier}, relA b₁ (evalX c) → ¬ relA (vshift q b₁) (evalX c) →
          (csub (evalX c).1 b₁.1).1 ≤ (q : ℝ) := by
        intro q hq0 hqh c hr1 hnr2
        by_contra hgt
        push Not at hgt
        have hqval : (cOfRat q).1 = (q : ℝ) := cOfReal_of_mem (le_of_lt hq0) (by linarith)
        have hd1 : (csub (evalX c).1 b₁.1).1 ≤ 1 / 2 := by
          rcases hr1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        apply hnr2
        refine Or.inl ?_
        change 0 < (csub (evalX c).1 (cadd b₁.1 (cOfRat q))).1 ∧
          (csub (evalX c).1 (cadd b₁.1 (cOfRat q))).1 < 1 / 2
        rw [csub_cadd_left, csub_val, hqval, if_pos (le_of_lt hgt)]
        exact ⟨by linarith, by linarith⟩
      -- Also for ANY c with relA b₁ (evalX c), 0 ≤ (csub (evalX c).1 b₁.1).1 ≤ 1/2
      have hbasic_bound : ∀ {c : UCarrier}, relA b₁ (evalX c) →
          (csub (evalX c).1 b₁.1).1 ≤ 1 / 2 := by
        intro c hr1; rcases hr1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      -- Now localize around r := cadd b₁.1 (cOfReal δ)
      let r : Circle := cadd b₁.1 (cOfReal δ)
      have hδval : (cOfReal δ).1 = δ := cOfReal_of_mem hδ0 (by linarith)
      have hcdist_le_diff : ∀ {c : UCarrier},
          cdist (evalX c).1 r ≤ |(csub (evalX c).1 b₁.1).1 - δ| := by
        intro c
        have hr_sub : csub (evalX c).1 r = csub (csub (evalX c).1 b₁.1) (cOfReal δ) :=
          csub_cadd_left (evalX c).1 b₁.1 (cOfReal δ)
        have hc1 : cdist (evalX c).1 r = cdist (csub (evalX c).1 b₁.1) (cOfReal δ) := by
          have ha : cadd (csub (evalX c).1 b₁.1) b₁.1 = (evalX c).1 := by
            rw [cadd_comm]; exact cadd_csub _ _
          have hb : cadd (cOfReal δ) b₁.1 = r := cadd_comm _ _
          calc cdist (evalX c).1 r = cdist (cadd (csub (evalX c).1 b₁.1) b₁.1) (cadd (cOfReal δ) b₁.1) := by
                rw [ha, hb]
            _ = cdist (csub (evalX c).1 b₁.1) (cOfReal δ) := cdist_cadd_right _ _ _
        calc cdist (evalX c).1 r = cdist (csub (evalX c).1 b₁.1) (cOfReal δ) := hc1
          _ ≤ |(csub (evalX c).1 b₁.1).1 - (cOfReal δ).1| := cdist_le_abs _ _
          _ = |(csub (evalX c).1 b₁.1).1 - δ| := by rw [hδval]
      refine ⟨r, fun ε hε => ?_⟩
      -- Obtain a lower bound formula φ_lo ∈ Ψ giving δ - ε/2 ≤ (csub (evalX c).1 b₁.1).1
      have hget_lo : ∃ φ_lo : ULang[[A]].Formula (Fin 1), φ_lo ∈ Ψ ∧
          ∀ c : UCarrier, relA b₁ (evalX c) → φ_lo.Realize (fun _ : Fin 1 => c) →
            δ - ε / 2 ≤ (csub (evalX c).1 b₁.1).1 := by
        by_cases hδ_small : δ ≤ ε / 2
        · refine ⟨relAFormA tb₁ tx, hrel₁, fun c _ _ => ?_⟩
          linarith [(csub (evalX c).1 b₁.1).2.1]
        · push Not at hδ_small
          have hCut_ne : Cut.Nonempty := by
            by_contra hemp
            have : δ = 0 := if_neg hemp
            linarith
          have hδ_eq : δ = sSup Cut := if_pos hCut_ne
          have hlt_sup : δ - ε / 2 < sSup Cut := by linarith
          obtain ⟨x, hxCut, hx_gt⟩ := (lt_csSup_iff hCut_bdd hCut_ne).mp hlt_sup
          rcases hxCut with ⟨q, rfl, hq0, hqh, hqmem⟩
          refine ⟨relAFormA (tb₁S q) tx, hqmem, fun c hr1 hqreal => ?_⟩
          rw [relAFormA_realize, htb₁S q c, htx c, realize_relAFormula] at hqreal
          exact le_trans (le_of_lt hx_gt) (hlo_bound hq0 hqh hr1 hqreal)
      -- Obtain an upper bound formula φ_hi ∈ Ψ giving (csub (evalX c).1 b₁.1).1 ≤ δ + ε/2
      have hget_hi : ∃ φ_hi : ULang[[A]].Formula (Fin 1), φ_hi ∈ Ψ ∧
          ∀ c : UCarrier, relA b₁ (evalX c) → φ_hi.Realize (fun _ : Fin 1 => c) →
            (csub (evalX c).1 b₁.1).1 ≤ δ + ε / 2 := by
        by_cases hδ_big : 1 / 2 ≤ δ + ε / 2
        · refine ⟨relAFormA tb₁ tx, hrel₁, fun c hr1 _ => ?_⟩
          exact le_trans (hbasic_bound hr1) hδ_big
        · push Not at hδ_big
          obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show δ < δ + ε / 2 by linarith)
          have hq0 : 0 < (q : ℝ) := by linarith
          have hqh : (q : ℝ) < 1 / 2 := by linarith
          have hq_not_mem : relAFormA (tb₁S q) tx ∉ Ψ := by
            intro hmem
            have hqCut : (q : ℝ) ∈ Cut := ⟨q, rfl, hq0, hqh, hmem⟩
            have hle : (q : ℝ) ≤ δ := by
              dsimp only [δ]
              rw [if_pos ⟨(q : ℝ), hqCut⟩]
              exact le_csSup hCut_bdd hqCut
            linarith
          have hnot_mem : (relAFormA (tb₁S q) tx).not ∈ Ψ := (hΨ_comp _).resolve_left hq_not_mem
          refine ⟨(relAFormA (tb₁S q) tx).not, hnot_mem, fun c hr1 hqnot => ?_⟩
          rw [Formula.realize_not, relAFormA_realize, htb₁S q c, htx c, realize_relAFormula] at hqnot
          exact le_trans (hhi_bound hq0 hqh hr1 hqnot) (le_of_lt hq_lt)
      obtain ⟨φ_lo, hφ_lo, hlo_spec⟩ := hget_lo
      obtain ⟨φ_hi, hφ_hi, hhi_spec⟩ := hget_hi
      refine ⟨{relAFormA tb₁ tx, φ_lo, φ_hi}, ?_, fun c hc => ?_⟩
      · intro φ hφ
        simp only [𝒪                , 𝒩                   , 𝒥                 ,
          𝒦                    ] at hφ
        rcases hφ with rfl | rfl | rfl <;> assumption
      · have hr1 : relA b₁ (evalX c) := by
          have := hc (relAFormA tb₁ tx) (by simp)
          rwa [relAFormA_realize, htb₁ c, htx c, realize_relAFormula] at this
        have hlo := hlo_spec c hr1 (hc φ_lo (by simp))
        have hhi := hhi_spec c hr1 (hc φ_hi (by simp))
        have habs : |(csub (evalX c).1 b₁.1).1 - δ| ≤ ε / 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt (le_trans hcdist_le_diff habs) (by linarith)

/-- Consequences of circle localization: strict arcs and disequalities are forced into `Ψ`. -/
lemma localize_forces_relA {A : Set UCarrier}
    (Ψ : Set (ULang[[A]].Formula (Fin 1)))
    (hΨ_cl : ∀ (Δ : Finset (ULang[[A]].Formula (Fin 1))) (ψ : ULang[[A]].Formula (Fin 1)),
      (Δ : Set _) ⊆ Ψ →
      (∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → ψ.Realize (fun _ : Fin 1 => c)) →
      ψ ∈ Ψ)
    {tx : ULang[[A]].Term (Fin 1)} {evalX : UCarrier → VType}
    (htx : ∀ c : UCarrier, tx.realize (fun _ : Fin 1 => c) = Sum.inl (evalX c))
    {r : Circle}
    (hloc : ∀ ε : ℝ, 0 < ε → ∃ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ ∧
      ∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → cdist (evalX c).1 r < ε)
    {tv : ULang[[A]].Term (Fin 1)} {v : VType}
    (htv : ∀ c : UCarrier, tv.realize (fun _ : Fin 1 => c) = Sum.inl v) :
    (0 < (csub r v.1).1 ∧ (csub r v.1).1 < 1 / 2 → relAFormA tv tx ∈ Ψ) ∧
    (1 / 2 < (csub r v.1).1 ∧ (csub r v.1).1 < 1 → (relAFormA tv tx).not ∈ Ψ) ∧
    (v.1 ≠ r → (tv.equal tx).not ∈ Ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hd0, hdh⟩
    let ε := min (csub r v.1).1 (1 / 2 - (csub r v.1).1)
    have hε : 0 < ε := lt_min hd0 (by linarith)
    obtain ⟨Δ, hΔ, hΔspec⟩ := hloc ε hε
    refine hΨ_cl Δ (relAFormA tv tx) hΔ (fun c hc => ?_)
    rw [relAFormA_realize, htv c, htx c, realize_relAFormula]
    have hcd := hΔspec c hc
    have h1 : (csub (evalX c).1 r).1 < ε ∨ (csub r (evalX c).1).1 < ε := (min_lt_iff.mp hcd)
    refine Or.inl ?_
    have hε1 : ε ≤ (csub r v.1).1 := min_le_left _ _
    have hε2 : ε ≤ 1 / 2 - (csub r v.1).1 := min_le_right _ _
    have hsub_add : ∀ a b c' : Circle,
        (csub a c').1 = if (csub a b).1 + (csub b c').1 < 1 then (csub a b).1 + (csub b c').1
          else (csub a b).1 + (csub b c').1 - 1 := by
      intro a b c'
      have heq : cadd (csub a b) (csub b c') = csub a c' := by
        have h := congrArg (fun z => csub z c') (show cadd (cadd c' (csub b c')) (csub a b) = a by
          rw [cadd_csub, cadd_csub])
        rw [cadd_assoc, cadd_comm (csub b c'), cadd_comm c', csub_cadd] at h
        exact h
      rw [← heq, cadd_val]
    rcases h1 with hlt | hlt
    · rw [hsub_add (evalX c).1 r v.1, if_pos (by linarith [(csub (evalX c).1 r).2.1])]
      exact ⟨by linarith [(csub (evalX c).1 r).2.1], by linarith⟩
    · have h2 := hsub_add r (evalX c).1 v.1
      split_ifs at h2 with hsum
      · exact ⟨by linarith, by linarith [(csub r (evalX c).1).2.1]⟩
      · exfalso; linarith [(csub (evalX c).1 v.1).2.2]
  · rintro ⟨hdh, hd1⟩
    let ε := min ((csub r v.1).1 - 1 / 2) (1 - (csub r v.1).1)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨Δ, hΔ, hΔspec⟩ := hloc ε hε
    refine hΨ_cl Δ (relAFormA tv tx).not hΔ (fun c hc => ?_)
    rw [Formula.realize_not, relAFormA_realize, htv c, htx c, realize_relAFormula]
    have hcd := hΔspec c hc
    have h1 : (csub (evalX c).1 r).1 < ε ∨ (csub r (evalX c).1).1 < ε := (min_lt_iff.mp hcd)
    have hε1 : ε ≤ (csub r v.1).1 - 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ 1 - (csub r v.1).1 := min_le_right _ _
    have hsub_add : ∀ a b c' : Circle,
        (csub a c').1 = if (csub a b).1 + (csub b c').1 < 1 then (csub a b).1 + (csub b c').1
          else (csub a b).1 + (csub b c').1 - 1 := by
      intro a b c'
      have heq : cadd (csub a b) (csub b c') = csub a c' := by
        have h := congrArg (fun z => csub z c') (show cadd (cadd c' (csub b c')) (csub a b) = a by
          rw [cadd_csub, cadd_csub])
        rw [cadd_assoc, cadd_comm (csub b c'), cadd_comm c', csub_cadd] at h
        exact h
      rw [← heq, cadd_val]
    have hgt_half : 1 / 2 < (csub (evalX c).1 v.1).1 := by
      rcases h1 with hlt | hlt
      · rw [hsub_add (evalX c).1 r v.1, if_pos (by linarith [(csub (evalX c).1 r).2.1])]
        linarith [(csub (evalX c).1 r).2.1]
      · have h2 := hsub_add r (evalX c).1 v.1
        split_ifs at h2 with hsum
        · linarith
        · linarith [(csub r (evalX c).1).2.1]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  · intro hne
    have hpos : 0 < cdist v.1 r :=
      lt_of_le_of_ne (cdist_nonneg v.1 r) (fun h => hne ((cdist_eq_zero_iff v.1 r).mp h.symm))
    obtain ⟨Δ, hΔ, hΔspec⟩ := hloc (cdist v.1 r) hpos
    refine hΨ_cl Δ (tv.equal tx).not hΔ (fun c hc => ?_)
    rw [Formula.realize_not, Formula.realize_equal, htv c, htx c]
    intro heq
    have hv : v = evalX c := Sum.inl.inj heq
    have := hΔspec c hc
    rw [← hv] at this
    exact lt_irrefl _ this

/-- `UCarrier` is `κ`-saturated over any nonempty parameter set `A` with `#A < κ`. -/
lemma isKappaSaturated_UCarrier_nonempty (A : Set UCarrier) (hA : #A < kappa) (hAne : A.Nonempty)
    (Φ : Set (ULang[[A]].Formula (Fin 1)))
    (hΦ : ∀ (Δ : Finset (ULang[[A]].Formula (Fin 1))), (Δ : Set _) ⊆ Φ →
      ∃ c : UCarrier, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) :
    ∃ c : UCarrier, ∀ φ ∈ Φ, φ.Realize (fun _ : Fin 1 => c) := by
  classical
  obtain ⟨Ψ, hΦΨ, hΨ_fin, hΨ_comp, hΨ_cl⟩ := exists_maximal_finitely_sat Φ hΦ
  -- Vertex extraction helpers for A
  let vOf (x : UCarrier) (b : Bool) : VType :=
    match x, b with
    | Sum.inl v, _ => v
    | Sum.inr e, false => e.1.1
    | Sum.inr e, true => e.1.2
  let tOfA (b : Bool) (t : ULang[[A]].Term (Fin 1)) : ULang[[A]].Term (Fin 1) :=
    if b then uTermA UFunc.pi2 t else uTermA UFunc.pi1 t
  have htOfA_real : ∀ (b : Bool) (t : ULang[[A]].Term (Fin 1)) (c : UCarrier),
      (tOfA b t).realize (fun _ : Fin 1 => c) = Sum.inl (vOf (t.realize (fun _ : Fin 1 => c)) b) := by
    intro b t c
    cases b <;> cases h : t.realize (fun _ : Fin 1 => c) <;> simp [tOfA, vOf, uTermA_realize, h, Structure.funMap]
  let S : Set VType := 𝓧         (fun p : A × Bool => vOf p.1.1 p.2)
  have hS_card : #S < kappa := by
    have hle : #S ≤ #(A × Bool) := Cardinal.mk_range_le
    have hprod : #(A × Bool) < kappa := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      have hbool : #Bool = 2 := by simp
      rw [hbool]
      exact Cardinal.mul_lt_of_lt (le_of_lt aleph0_lt_kappa) hA
        (lt_trans Cardinal.natCast_lt_aleph0 aleph0_lt_kappa)
    exact lt_of_le_of_lt hle hprod
  let termOf (v : S) : ULang[[A]].Term (Fin 1) :=
    tOfA v.2.choose.2 (constTermA v.2.choose.1)
  have htermOf : ∀ (v : S) (c : UCarrier),
      (termOf v).realize (fun _ : Fin 1 => c) = Sum.inl v.1 := by
    intro v c
    simp only [termOf, htOfA_real, constTermA_realize]
    exact congrArg Sum.inl v.2.choose_spec
  let termOfS (v : S) (q : ℚ) : ULang[[A]].Term (Fin 1) := uTermA (UFunc.shift q) (termOf v)
  have htermOfS : ∀ (v : S) (q : ℚ) (c : UCarrier),
      (termOfS v q).realize (fun _ : Fin 1 => c) = Sum.inl (vshift q v.1) := by
    intro v q c
    simp [termOfS, uTermA_realize, htermOf v c, Structure.funMap]
  -- Realize a vertex-valued term tx over S (choosing r via localize_circle_coord and l via lstar_cut_complete)
  have hrealize_over_S : ∀ (tx : ULang[[A]].Term (Fin 1)) (evalX : UCarrier → VType),
      (∀ c, tx.realize (fun _ : Fin 1 => c) = Sum.inl (evalX c)) →
      ∀ (r : Circle),
      (∀ ε : ℝ, 0 < ε → ∃ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ ∧
        ∀ c, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) → cdist (evalX c).1 r < ε) →
      ∃ l : LStar,
        (∀ (v : S) (q : ℚ), (vshift q v.1 = (r, l) ↔ (termOfS v q).equal tx ∈ Ψ)) ∧
        (∀ (v : S) (q : ℚ), (relA (vshift q v.1) (r, l) ↔ relAFormA (termOfS v q) tx ∈ Ψ)) := by
    intro tx evalX htx r hloc
    by_cases heqS : ∃ (v : S) (q : ℚ), (termOfS v q).equal tx ∈ Ψ
    · obtain ⟨v₀, q₀, hv₀q₀⟩ := heqS
      have hr_eq : (vshift q₀ v₀.1).1 = r := by
        by_contra hne
        have hnot := (localize_forces_relA Ψ hΨ_cl htx hloc (htermOfS v₀ q₀)).2.2 hne
        obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal tx, ((termOfS v₀ q₀).equal tx).not} (by
          intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
            𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
        exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
      refine ⟨v₀.1.2, ?_, ?_⟩
      · intro v q
        have hpair : (r, v₀.1.2) = vshift q₀ v₀.1 := Prod.ext hr_eq.symm rfl
        rw [hpair]
        constructor
        · intro heq
          refine hΨ_cl {(termOfS v₀ q₀).equal tx} ((termOfS v q).equal tx) (by simp [hv₀q₀])
            (fun c hc => ?_)
          have h1 := hc _ (𝒢                         _)
          simp only [Formula.realize_equal, htermOfS _ _ c, htx c] at h1 ⊢
          rw [heq]; exact h1
        · intro hmem
          obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal tx, (termOfS v q).equal tx} (by
            intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
              𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
          have h1 := hc _ (𝒞                      _ _)
          have h2 := hc _ (𝒜                        (𝒢                         _))
          simp only [Formula.realize_equal, htermOfS _ _ c, htx c] at h1 h2
          exact Sum.inl.inj (h2.trans h1.symm)
      · intro v q
        have hpair : (r, v₀.1.2) = vshift q₀ v₀.1 := Prod.ext hr_eq.symm rfl
        rw [hpair]
        constructor
        · intro hrel
          refine hΨ_cl {(termOfS v₀ q₀).equal tx} (relAFormA (termOfS v q) tx) (by simp [hv₀q₀])
            (fun c hc => ?_)
          have h1 := hc _ (𝒢                         _)
          simp only [Formula.realize_equal, htermOfS _ _ c, htx c] at h1
          rw [relAFormA_realize, htermOfS v q c, htx c, ← h1, realize_relAFormula]
          exact hrel
        · intro hmem
          obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal tx, relAFormA (termOfS v q) tx} (by
            intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
              𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
          have h1 := hc _ (𝒞                      _ _)
          have h2 := hc _ (𝒜                        (𝒢                         _))
          simp only [Formula.realize_equal, htermOfS _ _ c, htx c] at h1
          rw [relAFormA_realize, htermOfS v q c, htx c, ← h1, realize_relAFormula] at h2
          exact h2
    · -- No vertex in S equals tx
      let X : Set LStar := {t | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r ∧
        relAFormA (termOfS v q) tx ∈ Ψ}
      let Y : Set LStar := {t | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r ∧
        relAFormA (termOfS v (q + 1 / 2)) tx ∈ Ψ}
      have hXcard : #X < kappa := by
        have hsub : X ⊆ (fun v : S => v.1.2) '' 𝓣        := by
          rintro t ⟨v, _, rfl, _, _⟩; exact ⟨v, 𝓐            _, rfl⟩
        exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub)
          (le_trans Cardinal.mk_image_le (by simp))) hS_card
      have hYcard : #Y < kappa := by
        have hsub : Y ⊆ (fun v : S => v.1.2) '' 𝓣        := by
          rintro t ⟨v, _, rfl, _, _⟩; exact ⟨v, 𝓐            _, rfl⟩
        exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub)
          (le_trans Cardinal.mk_image_le (by simp))) hS_card
      have hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y := by
        rintro x ⟨v₁, q₁, rfl, hr₁, hm₁⟩ y ⟨v₂, q₂, rfl, hr₂, hm₂⟩
        obtain ⟨Δ₀, hΔ₀, hΔ₀spec⟩ := hloc (1 / 4) (by norm_num)
        let Δ := insert (relAFormA (termOfS v₁ q₁) tx) (insert (relAFormA (termOfS v₂ (q₂ + 1 / 2)) tx) Δ₀)
        have hΔ : (Δ : Set _) ⊆ Ψ := by
          intro φ hφ
          simp only [Δ, 𝒪                , 𝒥                 ] at hφ
          rcases hφ with rfl | rfl | h
          · exact hm₁
          · exact hm₂
          · exact hΔ₀ h
        obtain ⟨c, hc⟩ := hΨ_fin Δ hΔ
        have hcd : cdist (evalX c).1 r < 1 / 4 :=
          hΔ₀spec c (fun φ hφ => hc φ (𝒜                        (𝒜                        hφ)))
        have hr1 : relA (r, v₁.1.2) (evalX c) := by
          have h := hc _ (𝒞                      _ _)
          rw [relAFormA_realize, htermOfS v₁ q₁ c, htx c, realize_relAFormula] at h
          have heq : vshift q₁ v₁.1 = (r, v₁.1.2) := Prod.ext hr₁ rfl
          rwa [heq] at h
        have hr2 : relA (vshift (1 / 2) (r, v₂.1.2)) (evalX c) := by
          have h := hc _ (𝒜                        (𝒞                      _ _))
          rw [relAFormA_realize, htermOfS v₂ (q₂ + 1 / 2) c, htx c, realize_relAFormula] at h
          have heq : vshift (q₂ + 1 / 2) v₂.1 = vshift (1 / 2) (r, v₂.1.2) := by
            rw [← vshift_vshift (1 / 2) q₂ v₂.1]
            exact congrArg (vshift (1 / 2)) (Prod.ext hr₂ rfl)
          rwa [heq] at h
        -- relA (vshift (1/2) (r, v₂.1.2)) (evalX c) ↔ relA (evalX c) (r, v₂.1.2)
        have hr2' : relA (evalX c) (r, v₂.1.2) := (relA_swap (evalX c) (r, v₂.1.2)).mpr hr2
        -- Check that (evalX c).1 = r (otherwise csub (evalX c).1 r ∈ (0, 1/4) contradicts relA (evalX c) (r, v₂.1.2))
        have hne_half : (csub (evalX c).1 r).1 ≠ 1 / 2 := by
          intro hh
          have hcd' : cdist (evalX c).1 r = 1 / 2 := by
            rw [cdist, hh]
            have hsum : (csub (evalX c).1 r).1 + (csub r (evalX c).1).1 = 1 := by
              have hne : (evalX c).1 ≠ r := fun h => by rw [h, csub_self] at hh; norm_num [cZero] at hh
              exact csub_add_csub_of_ne _ _ hne
            rw [hh] at hsum; rw [min_eq_left (by linarith)]
          linarith
        have hfst : (evalX c).1 = r := by
          by_contra hne
          have hpos1 : 0 < (csub (evalX c).1 r).1 :=
            lt_of_le_of_ne (csub _ _).2.1 (fun h => hne ((csub_eq_zero_iff _ _).mp h.symm))
          have hsum : (csub (evalX c).1 r).1 + (csub r (evalX c).1).1 = 1 := by
            exact csub_add_csub_of_ne _ _ hne
          have hb1 : (csub (evalX c).1 r).1 < 1 / 2 := by
            rcases hr1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · linarith
            · exact absurd h hne_half
          have hb2 : (csub r (evalX c).1).1 ≤ 1 / 2 := by
            rcases hr2' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          linarith
        have ht1 : v₁.1.2 < (evalX c).2 := by
          simp only [relA, hfst, csub_self, show cZero.1 = 0 from rfl] at hr1
          rcases hr1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
          · norm_num at h
        have ht2 : (evalX c).2 < v₂.1.2 := by
          simp only [relA, hfst, csub_self, show cZero.1 = 0 from rfl] at hr2'
          rcases hr2' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
          · norm_num at h
        exact lt_trans ht1 ht2
      obtain ⟨l, hXl, hlY⟩ := lstar_cut_complete X Y hXcard hYcard hXY
      refine ⟨l, ?_, ?_⟩
      · intro v q
        constructor
        · intro heq
          exfalso
          have hr_eq : (vshift q v.1).1 = r := congrArg Prod.fst heq
          have hl_eq : v.1.2 = l := congrArg Prod.snd heq
          -- By four-way partition, either relAFormA (termOfS v q) tx ∈ Ψ or relAFormA (termOfS v (q+1/2)) tx ∈ Ψ
          have hne1 : ((termOfS v q).equal tx).not ∈ Ψ :=
            (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q, h⟩)
          have hne2 : ((termOfS v (q + 1 / 2)).equal tx).not ∈ Ψ :=
            (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q + 1 / 2, h⟩)
          have hor : relAFormA (termOfS v q) tx ∈ Ψ ∨ relAFormA (termOfS v (q + 1 / 2)) tx ∈ Ψ := by
            by_contra hn; push Not at hn
            have hn1 := (hΨ_comp _).resolve_left hn.1
            have hn2 := (hΨ_comp _).resolve_left hn.2
            obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal tx |>.not,
              (termOfS v (q + 1 / 2)).equal tx |>.not,
              (relAFormA (termOfS v q) tx).not,
              (relAFormA (termOfS v (q + 1 / 2)) tx).not} (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
            have c1 : evalX c ≠ vshift q v.1 := fun h => by
              have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
            have c2 : evalX c ≠ vshift (1 / 2) (vshift q v.1) := fun h => by
              have := hc _ (𝒜                        (𝒞                      _ _))
              rw [vshift_vshift] at h
              simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
            have c3 : ¬ relA (vshift q v.1) (evalX c) := by
              have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _)))
              simpa [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] using this
            have c4 : ¬ relA (vshift (1 / 2) (vshift q v.1)) (evalX c) := by
              have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _))))
              rw [vshift_vshift]
              simpa [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] using this
            rcases relA_four_way (vshift q v.1) (evalX c) with h | h | h | h
            · exact c1 h
            · exact c2 h
            · exact c3 h
            · exact c4 h
          rcases hor with h | h
          · exact ne_of_lt (hXl v.1.2 ⟨v, q, rfl, hr_eq, h⟩) hl_eq
          · exact ne_of_gt (hlY v.1.2 ⟨v, q, rfl, hr_eq, h⟩) hl_eq
        · intro hmem; exact absurd ⟨v, q, hmem⟩ heqS
      · intro v q
        have hloc_res := localize_forces_relA Ψ hΨ_cl htx hloc (htermOfS v q)
        set d := (csub r (vshift q v.1).1).1
        have hd0 : 0 ≤ d := (csub _ _).2.1
        have hd1 : d < 1 := (csub _ _).2.2
        by_cases h0 : d = 0
        · have hr_eq : (vshift q v.1).1 = r := ((csub_eq_zero_iff r (vshift q v.1).1).mp h0).symm
          have hlhs : relA (vshift q v.1) (r, l) ↔ v.1.2 < l := by
            simp only [relA, hr_eq, csub_self, show cZero.1 = 0 from rfl]
            constructor
            · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
              · linarith
              · exact h
              · norm_num at h
            · intro h; exact Or.inr (Or.inl ⟨trivial, h⟩)
          rw [hlhs]
          constructor
          · intro hlt
            by_contra hnot
            have hne1 : ((termOfS v q).equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q, h⟩)
            have hne2 : ((termOfS v (q + 1 / 2)).equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q + 1 / 2, h⟩)
            have hn1 : (relAFormA (termOfS v q) tx).not ∈ Ψ := (hΨ_comp _).resolve_left hnot
            have hmemY : relAFormA (termOfS v (q + 1 / 2)) tx ∈ Ψ := by
              by_contra hnot2
              have hn2 := (hΨ_comp _).resolve_left hnot2
              obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal tx |>.not,
                (termOfS v (q + 1 / 2)).equal tx |>.not,
                (relAFormA (termOfS v q) tx).not,
                (relAFormA (termOfS v (q + 1 / 2)) tx).not} (by
                  intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                    𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
              rcases relA_four_way (vshift q v.1) (evalX c) with h | h | h | h
              · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
              · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
              · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] at this; exact this h
              · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] at this; exact this h
            exact lt_asymm hlt (hlY v.1.2 ⟨v, q, rfl, hr_eq, hmemY⟩)
          · intro hmem
            exact hXl v.1.2 ⟨v, q, rfl, hr_eq, hmem⟩
        · by_cases hh : d = 1 / 2
          · have hr_eq : (vshift (q + 1 / 2) v.1).1 = r := by
              have h1 : csub r (vshift q v.1).1 = cOfRat (1 / 2 : ℚ) := Subtype.ext (hh.trans cOfRat_half.symm)
              have h2 : cadd (vshift q v.1).1 (cOfRat (1 / 2 : ℚ)) = r := by rw [← h1, cadd_csub]
              simpa [vshift, cadd_assoc, cadd_cOfRat] using h2
            have hlhs : relA (vshift q v.1) (r, l) ↔ l < v.1.2 := by
              simp only [relA, show (csub r (vshift q v.1).1).1 = 1 / 2 from hh]
              constructor
              · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
                · linarith
                · norm_num at h
                · exact h
              · intro h; exact Or.inr (Or.inr ⟨trivial, h⟩)
            rw [hlhs]
            have hshift_back : ∀ (c : UCarrier), (termOfS v (q + 1 / 2 + 1 / 2)).realize (fun _ : Fin 1 => c) =
                (termOfS v q).realize (fun _ : Fin 1 => c) := by
              intro c
              simp only [htermOfS]
              congr 1
              apply Prod.ext
              · change cadd v.1.1 (cOfRat (q + 1 / 2 + 1 / 2)) = cadd v.1.1 (cOfRat q)
                have h1 : cOfRat (q + 1 / 2 + 1 / 2) = cOfRat q := by
                  apply Subtype.ext
                  simp only [cOfRat, cOfReal]
                  have : ((q + 1 / 2 + 1 / 2 : ℚ) : ℝ) = (q : ℝ) + (1 : ℤ) := by push_cast; ring
                  rw [this, 𝒻                    ]
                rw [h1]
              · rfl
            constructor
            · intro hlt
              by_contra hnot
              have hne1 : ((termOfS v q).equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q, h⟩)
              have hne2 : ((termOfS v (q + 1 / 2)).equal tx).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS ⟨v, q + 1 / 2, h⟩)
              have hn1 : (relAFormA (termOfS v q) tx).not ∈ Ψ := (hΨ_comp _).resolve_left hnot
              have hmemX : relAFormA (termOfS v (q + 1 / 2)) tx ∈ Ψ := by
                by_contra hnot2
                have hn2 := (hΨ_comp _).resolve_left hnot2
                obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal tx |>.not,
                  (termOfS v (q + 1 / 2)).equal tx |>.not,
                  (relAFormA (termOfS v q) tx).not,
                  (relAFormA (termOfS v (q + 1 / 2)) tx).not} (by
                    intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                      𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                rcases relA_four_way (vshift q v.1) (evalX c) with h | h | h | h
                · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, htx c] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] at this; exact this h
                · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, htx c, realize_relAFormula] at this; exact this h
              exact lt_asymm hlt (hXl v.1.2 ⟨v, q + 1 / 2, rfl, hr_eq, hmemX⟩)
            · intro hmem
              have hmemY : relAFormA (termOfS v (q + 1 / 2 + 1 / 2)) tx ∈ Ψ := by
                refine hΨ_cl {relAFormA (termOfS v q) tx} _ (by simp [hmem]) (fun c hc => ?_)
                have h := hc _ (𝒢                         _)
                rwa [relAFormA_realize, hshift_back c, ← relAFormA_realize]
              exact hlY v.1.2 ⟨v, q + 1 / 2, rfl, hr_eq, hmemY⟩
          · by_cases hlt : d < 1 / 2
            · have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
              have hmem := hloc_res.1 ⟨hpos, hlt⟩
              exact ⟨fun _ => hmem, fun _ => Or.inl ⟨hpos, hlt⟩⟩
            · have hgt : 1 / 2 < d := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hh)
              have hnot := hloc_res.2.1 ⟨hgt, hd1⟩
              constructor
              · intro hr
                exfalso
                rcases hr with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
              · intro hmem
                exfalso
                obtain ⟨c, hc⟩ := hΨ_fin {relAFormA (termOfS v q) tx, (relAFormA (termOfS v q) tx).not} (by
                  intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                    𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
                exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
  -- Now split on whether isVertexFormula ∈ Ψ!
  let isVForm : ULang[[A]].Formula (Fin 1) := liftFormA isVertexFormula
  let t1 : ULang[[A]].Term (Fin 1) := uTermA UFunc.pi1 (Term.var 0)
  let t2 : ULang[[A]].Term (Fin 1) := uTermA UFunc.pi2 (Term.var 0)
  have ht1 : ∀ (c : UCarrier), t1.realize (fun _ : Fin 1 => c) = Sum.inl (vOf c false) := by
    intro c; cases c <;> simp [t1, vOf, uTermA_realize, Structure.funMap]
  have ht2 : ∀ (c : UCarrier), t2.realize (fun _ : Fin 1 => c) = Sum.inl (vOf c true) := by
    intro c; cases c <;> simp [t2, vOf, uTermA_realize, Structure.funMap]
  -- Helper: given c₀ : UCarrier, if for every finset C ⊆ A and N ≥ 2 there exists c' realizing φ
  -- together with the L_{2N}-diagram of C and c₀, then c₀ realizes φ!
  have htransfer_vertex : ∀ (u₀ : VType),
      isVForm ∈ Ψ →
      (∀ (v : S) (q : ℚ), (vshift q v.1 = u₀ ↔ (termOfS v q).equal t1 ∈ Ψ)) →
      (∀ (v : S) (q : ℚ), (relA (vshift q v.1) u₀ ↔ relAFormA (termOfS v q) t1 ∈ Ψ)) →
      ∀ φ ∈ Ψ, φ.Realize (fun _ : Fin 1 => (Sum.inl u₀ : UCarrier)) := by
    intro u₀ hisV heq_u hrel_u φ hφ
    obtain ⟨C, N, hN, hφ_uses⟩ := exists_boundedFormulaUsesOnly φ
    -- Enumerate vertices of C as a tuple aC : Fin m → VType
    let CList : List (A × Bool) := (C.toList.product [false, true])
    let m : ℕ := CList.length
    let vC : Fin m → S := fun i =>
      let p := CList.get i
      ⟨vOf p.1.1 p.2, ⟨p, rfl⟩⟩
    -- Build finite diagram Δ ⊆ Ψ matching (vC, u₀) on all L_{2N} shifts
    let qOf (j : Fin (2 * N)) : ℚ := (j.val : ℚ) / (2 * (N : ℚ))
    let eqForm (i : Fin m) (j : Fin (2 * N)) : ULang[[A]].Formula (Fin 1) :=
      if vshift (qOf j) (vC i).1 = u₀ then (termOfS (vC i) (qOf j)).equal t1
      else ((termOfS (vC i) (qOf j)).equal t1).not
    let relForm (i : Fin m) (j : Fin (2 * N)) : ULang[[A]].Formula (Fin 1) :=
      if relA (vshift (qOf j) (vC i).1) u₀ then relAFormA (termOfS (vC i) (qOf j)) t1
      else (relAFormA (termOfS (vC i) (qOf j)) t1).not
    let Δ_eq : Finset (ULang[[A]].Formula (Fin 1)) :=
      𝒽.image           (fun p : Fin m × Fin (2 * N) => eqForm p.1 p.2)
    let Δ_rel : Finset (ULang[[A]].Formula (Fin 1)) :=
      𝒽.image           (fun p : Fin m × Fin (2 * N) => relForm p.1 p.2)
    let Δ : Finset (ULang[[A]].Formula (Fin 1)) := insert φ (insert isVForm (Δ_eq ∪ Δ_rel))
    have hΔ : (Δ : Set _) ⊆ Ψ := by
      intro ψ hψ
      simp only [Δ, 𝒪                , 𝒿               , 𝒥                 , 𝓇            ] at hψ
      rcases hψ with rfl | rfl | h1 | h2
      · exact hφ
      · exact hisV
      · rcases 𝒯.mp                h1 with ⟨⟨i, j⟩, _, rfl⟩
        dsimp only [eqForm]
        split_ifs with h
        · exact (heq_u (vC i) (qOf j)).mp h
        · exact (hΨ_comp _).resolve_left (fun hm => h ((heq_u (vC i) (qOf j)).mpr hm))
      · rcases 𝒯.mp                h2 with ⟨⟨i, j⟩, _, rfl⟩
        dsimp only [relForm]
        split_ifs with h
        · exact (hrel_u (vC i) (qOf j)).mp h
        · exact (hΨ_comp _).resolve_left (fun hm => h ((hrel_u (vC i) (qOf j)).mpr hm))
    obtain ⟨c', hc'⟩ := hΨ_fin Δ hΔ
    have hc'_isV : ∃ u', c' = Sum.inl u' := by
      have h := hc' isVForm (by simp [Δ])
      rwa [liftFormA_realize, realize_isVertexFormula] at h
    obtain ⟨u', rfl⟩ := hc'_isV
    -- Build tuples tup' and tup0 of length m + 1: Fin.snoc (fun i => (vC i).1) u' and u₀
    let tup' : Fin (m + 1) → VType := Fin.snoc (fun i => (vC i).1) u'
    let tup0 : Fin (m + 1) → VType := Fin.snoc (fun i => (vC i).1) u₀
    -- Verify eq and relA agreement on tup' and tup0
    have heq_i : ∀ (i : Fin m) (j : Fin (2 * N)),
        vshift (qOf j) (vC i).1 = u' ↔ vshift (qOf j) (vC i).1 = u₀ := by
      intro i j
      have h := hc' (eqForm i j) (𝒜                        (𝒜                       
        (𝒬                     _ (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩))))
      dsimp only [eqForm] at h
      split_ifs at h with h0
      · simp only [Formula.realize_equal, htermOfS _ _ _, ht1, vOf] at h
        exact ⟨fun _ => h0, fun _ => Sum.inl.inj h⟩
      · simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ _, ht1, vOf] at h
        exact ⟨fun h' => absurd (congrArg Sum.inl h') h, fun h' => absurd h' h0⟩
    have hrel_i : ∀ (i : Fin m) (j : Fin (2 * N)),
        relA (vshift (qOf j) (vC i).1) u' ↔ relA (vshift (qOf j) (vC i).1) u₀ := by
      intro i j
      have h := hc' (relForm i j) (𝒜                        (𝒜                       
        (𝒱                      _ (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩))))
      dsimp only [relForm] at h
      split_ifs at h with h0
      · simp only [relAFormA_realize, htermOfS _ _ _, ht1, vOf, realize_relAFormula] at h
        exact ⟨fun _ => h0, fun _ => h⟩
      · simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ _, ht1, vOf, realize_relAFormula] at h
        exact ⟨fun h' => absurd h' h, fun h' => absurd h' h0⟩
    have hneg_q : ∀ j : Fin (2 * N), ∃ j' : Fin (2 * N),
        ∀ v : VType, vshift (qOf j) (vshift (qOf j') v) = v := by
      intro j
      let j' : Fin (2 * N) := ⟨(2 * N - j.val) % (2 * N), 𝓥          _ (by omega)⟩
      refine ⟨j', fun v => ?_⟩
      rw [vshift_vshift]
      apply Prod.ext
      · change cadd v.1 (cOfRat (qOf j' + qOf j)) = v.1
        have hzero : cOfRat (qOf j' + qOf j) = cZero := by
          apply Subtype.ext
          simp only [cOfRat, cOfReal, qOf, j', cZero]
          have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · have hmod : (2 * N - j.val) % (2 * N) = 2 * N - j.val := 𝓙                (by omega)
            rw [hmod]
            have hsum : ((((2 * N - j.val : ℕ) : ℚ) / (2 * (N : ℚ)) + (j.val : ℚ) / (2 * (N : ℚ)) : ℚ) : ℝ) = 1 := by
              push_cast; rw [𝒾            (le_of_lt j.isLt)]; push_cast; field_simp; ring
            rw [hsum, 𝓌            ]
        rw [hzero, cadd_zero]
      · rfl
    have hshift_half_q : ∀ j : Fin (2 * N), ∃ j' : Fin (2 * N),
        ∀ v : VType, vshift (qOf j') v = vshift (1 / 2 - qOf j) v := by
      intro j
      let j' : Fin (2 * N) := ⟨(3 * N - j.val) % (2 * N), 𝓥          _ (by omega)⟩
      refine ⟨j', fun v => ?_⟩
      apply Prod.ext
      · change cadd v.1 (cOfRat (qOf j')) = cadd v.1 (cOfRat (1 / 2 - qOf j))
        congr 1; apply Subtype.ext
        simp only [cOfRat, cOfReal, qOf, j']
        have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
        have hdiv : ((3 * N - j.val) % (2 * N) : ℕ) + (2 * N) * ((3 * N - j.val) / (2 * N)) = 3 * N - j.val := by
          rw [add_comm]; exact 𝓜               _ _
        let t : ℕ := (3 * N - j.val) / (2 * N)
        have hcast : (((3 * N - j.val) % (2 * N) : ℕ) : ℝ) / (2 * (N : ℝ)) =
            (1 / 2 - (j.val : ℝ) / (2 * (N : ℝ))) + ((1 - (t : ℤ) : ℤ) : ℝ) := by
          have h1 : (((3 * N - j.val) % (2 * N) : ℕ) : ℝ) + (2 * (N : ℝ)) * (t : ℝ) =
              3 * (N : ℝ) - (j.val : ℝ) := by
            have := congrArg (𝓹        (R := ℝ)) hdiv
            push_cast at this
            rw [𝒾            (by omega : j.val ≤ 3 * N)] at this
            push_cast at this; linarith
          push_cast; field_simp; linarith
        push_cast; rw [hcast, 𝒻                    ]
      · rfl
    have heq_tup : ∀ (i l : Fin (m + 1)) (j : Fin (2 * N)),
        vshift (qOf j) (tup' i) = tup' l ↔ vshift (qOf j) (tup0 i) = tup0 l := by
      intro i l j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun l' => ?_) l
        · simp only [tup', tup0, Fin.snoc_last]
          have hself : ∀ v : VType, vshift (qOf j) v = v ↔ cOfRat (qOf j) = cZero := by
            intro v; constructor
            · intro h; have := congrArg (fun c => csub c v.1) (congrArg Prod.fst h)
              change csub (cadd v.1 (cOfRat (qOf j))) v.1 = csub v.1 v.1 at this
              rwa [cadd_comm, csub_cadd, csub_self] at this
            · intro h; exact Prod.ext (by change cadd v.1 _ = v.1; rw [h, cadd_zero]) rfl
          rw [hself u', hself u₀]
        · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]
          obtain ⟨j', hj'⟩ := hneg_q j
          have h1 : vshift (qOf j) u' = (vC l').1 ↔ vshift (qOf j') (vC l').1 = u' := by
            constructor
            · intro h; rw [← h, vshift_vshift, add_comm, ← vshift_vshift, hj']
            · intro h; rw [← h, hj']
          have h2 : vshift (qOf j) u₀ = (vC l').1 ↔ vshift (qOf j') (vC l').1 = u₀ := by
            constructor
            · intro h; rw [← h, vshift_vshift, add_comm, ← vshift_vshift, hj']
            · intro h; rw [← h, hj']
          rw [h1, h2]; exact heq_i l' j'
      · refine Fin.lastCases ?_ (fun l' => ?_) l
        · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]
          exact heq_i i' j
        · simp only [tup', tup0, Fin.snoc_castSucc]
    have hrel_tup : ∀ (i l : Fin (m + 1)) (j : Fin (2 * N)),
        relA (vshift (qOf j) (tup' i)) (tup' l) ↔ relA (vshift (qOf j) (tup0 i)) (tup0 l) := by
      intro i l j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun l' => ?_) l
        · simp only [tup', tup0, Fin.snoc_last, relA, vshift, csub_cadd_left, csub_self,
            lt_irrefl, and_false, or_false]
        · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]
          obtain ⟨j', hj'⟩ := hshift_half_q j
          have h1 : relA (vshift (qOf j) u') (vC l').1 ↔ relA (vshift (qOf j') (vC l').1) u' := by
            rw [relA_swap, ← relA_vshift (-qOf j), vshift_vshift, vshift_vshift, add_neg_cancel,
              vshift_zero, hj']
            simp only [sub_eq_add_neg]
          have h2 : relA (vshift (qOf j) u₀) (vC l').1 ↔ relA (vshift (qOf j') (vC l').1) u₀ := by
            rw [relA_swap, ← relA_vshift (-qOf j), vshift_vshift, vshift_vshift, add_neg_cancel,
              vshift_zero, hj']
            simp only [sub_eq_add_neg]
          rw [h1, h2]; exact hrel_i l' j'
      · refine Fin.lastCases ?_ (fun l' => ?_) l
        · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]
          exact hrel_i i' j
        · simp only [tup', tup0, Fin.snoc_castSucc]
    obtain ⟨τ, hτ0, hτ_map⟩ := exists_sublang_equiv_tuples N hN tup' tup0 heq_tup hrel_tup
    have hτ_fixC : ∀ a ∈ C, τ a.1 = a.1 := by
      intro a ha
      have hmemF : (a, false) ∈ CList := 𝓎.mpr                ⟨𝓊.mpr                 ha, by simp⟩
      have hmemT : (a, true) ∈ CList := 𝓎.mpr                ⟨𝓊.mpr                 ha, by simp⟩
      obtain ⟨iF, hiF⟩ := 𝓏.mp                hmemF
      obtain ⟨iT, hiT⟩ := 𝓏.mp                hmemT
      have hfixF : τ (Sum.inl (vOf a.1 false)) = Sum.inl (vOf a.1 false) := by
        have h := hτ_map iF.castSucc
        simp only [tup', tup0, Fin.snoc_castSucc, vC, hiF] at h
        exact h
      have hfixT : τ (Sum.inl (vOf a.1 true)) = Sum.inl (vOf a.1 true) := by
        have h := hτ_map iT.castSucc
        simp only [tup', tup0, Fin.snoc_castSucc, vC, hiT] at h
        exact h
      cases ha1 : a.1 with
      | inl v => simpa [vOf, ha1] using hfixF
      | inr e =>
        have hpi1 := hτ0.map_pi1 (Sum.inr e)
        have hpi2 := hτ0.map_pi2 (Sum.inr e)
        simp only [vOf, ha1] at hfixF hfixT
        have h1 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
            (fun _ => τ (Sum.inr e)) = Sum.inl e.1.1 := by
          have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
              (fun _ => Sum.inr e) = Sum.inl e.1.1 := rfl
          rw [hl, hfixF] at hpi1; exact hpi1.symm
        have h2 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
            (fun _ => τ (Sum.inr e)) = Sum.inl e.1.2 := by
          have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
              (fun _ => Sum.inr e) = Sum.inl e.1.2 := rfl
          rw [hl, hfixT] at hpi2; exact hpi2.symm
        cases hτe : τ (Sum.inr e) with
        | inl w =>
          exfalso
          have hw1 : (Sum.inl w : UCarrier) = Sum.inl e.1.1 := by simpa [Structure.funMap, hτe] using h1
          have hw := Sum.inl.inj hw1
          exact Sum.inr_ne_inl (τ.injective (hτe.trans (by rw [hw, hfixF])))
        | inr e' =>
          have hp1 : (Sum.inl e'.1.1 : UCarrier) = Sum.inl e.1.1 := by simpa [Structure.funMap, hτe] using h1
          have hp2 : (Sum.inl e'.1.2 : UCarrier) = Sum.inl e.1.2 := by simpa [Structure.funMap, hτe] using h2
          congr 1; exact Subtype.ext (Prod.ext (Sum.inl.inj hp1) (Sum.inl.inj hp2))
    have hτ_pres : PreservesSublang C N τ := ⟨hτ_fixC, hτ0.map_pi1, hτ0.map_pi2, hτ0.map_shift⟩
    have hτ_u : τ (Sum.inl u') = Sum.inl u₀ := by
      have h := hτ_map (Fin.last m)
      simpa [tup', tup0] using h
    have hφ_c' : φ.Realize (fun _ : Fin 1 => (Sum.inl u' : UCarrier)) := hc' φ (by simp [Δ])
    have hcomp : (τ ∘ fun _ : Fin 1 => Sum.inl u') = fun _ : Fin 1 => Sum.inl u₀ := by
      ext _; exact hτ_u
    have htr := realize_boundedFormula_of_preservesSublang hτ_pres hφ_uses (fun _ : Fin 1 => Sum.inl u') default
    have hdef : (τ ∘ (default : Fin 0 → UCarrier)) = default := Subsingleton.elim _ _
    rw [hcomp, hdef] at htr
    exact htr.mpr hφ_c'
  have hSne : S.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨vOf a₀ false, ⟨(⟨a₀, ha₀⟩, false), rfl⟩⟩
  -- CASE 1: isVertexFormula ∈ Ψ
  rcases hΨ_comp isVForm with hisV | hnotV
  · obtain ⟨v₀, hv₀⟩ := hSne
    obtain ⟨r, hloc⟩ := localize_circle_coord Ψ hΨ_fin hΨ_comp hΨ_cl t1 (fun c => vOf c false) ht1
      (termOf ⟨v₀, hv₀⟩) v₀ (htermOf ⟨v₀, hv₀⟩)
    obtain ⟨l, heq_u, hrel_u⟩ := hrealize_over_S t1 (fun c => vOf c false) ht1 r hloc
    exact ⟨Sum.inl (r, l), fun φ hφ => htransfer_vertex (r, l) hisV heq_u hrel_u φ (hΦΨ hφ)⟩
  · -- CASE 2: isVertexFormula.not ∈ Ψ (x is an edge (u₀, v₀) with relA u₀ v₀!)
    -- Note: for any c realizing isVForm.not, c = Sum.inr e, so relA (vOf c false) (vOf c true) holds!
    have hrel_t1_t2 : relAFormA t1 t2 ∈ Ψ := by
      refine hΨ_cl {isVForm.not} (relAFormA t1 t2) (by simp [hnotV]) (fun c hc => ?_)
      have h := hc isVForm.not (𝒢                         _)
      rw [Formula.realize_not, liftFormA_realize, realize_isVertexFormula] at h
      cases c with
      | inl v => exact absurd ⟨v, rfl⟩ h
      | inr e =>
        rw [relAFormA_realize, ht1, ht2, realize_relAFormula]
        exact e.2
    -- Helper: transfer for an edge e₀ = ⟨(u₀, v₀), hrel0⟩
    have htransfer_edge : ∀ (u₀ v₀ : VType) (hrel0 : relA u₀ v₀),
        (∀ (v : S) (q : ℚ), (vshift q v.1 = u₀ ↔ (termOfS v q).equal t1 ∈ Ψ)) →
        (∀ (v : S) (q : ℚ), (relA (vshift q v.1) u₀ ↔ relAFormA (termOfS v q) t1 ∈ Ψ)) →
        (∀ (v : S) (q : ℚ), (vshift q v.1 = v₀ ↔ (termOfS v q).equal t2 ∈ Ψ)) →
        (∀ (v : S) (q : ℚ), (relA (vshift q v.1) v₀ ↔ relAFormA (termOfS v q) t2 ∈ Ψ)) →
        (∀ (q : ℚ), (vshift q u₀ = v₀ ↔ (uTermA (UFunc.shift q) t1).equal t2 ∈ Ψ)) →
        (∀ (q : ℚ), (relA (vshift q u₀) v₀ ↔ relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ)) →
        ∀ φ ∈ Ψ, φ.Realize (fun _ : Fin 1 => (Sum.inr ⟨(u₀, v₀), hrel0⟩ : UCarrier)) := by
      intro u₀ v₀ hrel0 heq1 hrel1 heq2 hrel2 heq12 hrel12 φ hφ
      obtain ⟨C, N, hN, hφ_uses⟩ := exists_boundedFormulaUsesOnly φ
      let CList : List (A × Bool) := (C.toList.product [false, true])
      let m : ℕ := CList.length
      let vC : Fin m → S := fun i =>
        let p := CList.get i
        ⟨vOf p.1.1 p.2, ⟨p, rfl⟩⟩
      let qOf (j : Fin (2 * N)) : ℚ := (j.val : ℚ) / (2 * (N : ℚ))
      let mkF (P : Prop) (F : ULang[[A]].Formula (Fin 1)) : ULang[[A]].Formula (Fin 1) :=
        if P then F else F.not
      have hmkF_mem : ∀ {P : Prop} {F : ULang[[A]].Formula (Fin 1)}, (P ↔ F ∈ Ψ) → mkF P F ∈ Ψ := by
        intro P F h; dsimp only [mkF]; split_ifs with hP
        · exact h.mp hP
        · exact (hΨ_comp F).resolve_left (fun hm => hP (h.mpr hm))
      let Δ1 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun p : Fin m × Fin (2 * N) =>
          mkF (vshift (qOf p.2) (vC p.1).1 = u₀) ((termOfS (vC p.1) (qOf p.2)).equal t1))
      let Δ2 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun p : Fin m × Fin (2 * N) =>
          mkF (relA (vshift (qOf p.2) (vC p.1).1) u₀) (relAFormA (termOfS (vC p.1) (qOf p.2)) t1))
      let Δ3 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun p : Fin m × Fin (2 * N) =>
          mkF (vshift (qOf p.2) (vC p.1).1 = v₀) ((termOfS (vC p.1) (qOf p.2)).equal t2))
      let Δ4 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun p : Fin m × Fin (2 * N) =>
          mkF (relA (vshift (qOf p.2) (vC p.1).1) v₀) (relAFormA (termOfS (vC p.1) (qOf p.2)) t2))
      let Δ5 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun j : Fin (2 * N) =>
          mkF (vshift (qOf j) u₀ = v₀) ((uTermA (UFunc.shift (qOf j)) t1).equal t2))
      let Δ6 : Finset (ULang[[A]].Formula (Fin 1)) :=
        𝒽.image           (fun j : Fin (2 * N) =>
          mkF (relA (vshift (qOf j) u₀) v₀) (relAFormA (uTermA (UFunc.shift (qOf j)) t1) t2))
      let Δ : Finset (ULang[[A]].Formula (Fin 1)) :=
        insert φ (insert isVForm.not (((((Δ1 ∪ Δ2) ∪ Δ3) ∪ Δ4) ∪ Δ5) ∪ Δ6))
      have hΔ : (Δ : Set _) ⊆ Ψ := by
        intro ψ hψ
        simp only [Δ, 𝒪                , 𝒿               , 𝒥                 , 𝓇            ] at hψ
        rcases hψ with rfl | rfl | (((((h | h) | h) | h) | h) | h)
        · exact hφ
        · exact hnotV
        · rcases 𝒯.mp                h with ⟨⟨i, j⟩, _, rfl⟩; exact hmkF_mem (heq1 (vC i) (qOf j))
        · rcases 𝒯.mp                h with ⟨⟨i, j⟩, _, rfl⟩; exact hmkF_mem (hrel1 (vC i) (qOf j))
        · rcases 𝒯.mp                h with ⟨⟨i, j⟩, _, rfl⟩; exact hmkF_mem (heq2 (vC i) (qOf j))
        · rcases 𝒯.mp                h with ⟨⟨i, j⟩, _, rfl⟩; exact hmkF_mem (hrel2 (vC i) (qOf j))
        · rcases 𝒯.mp                h with ⟨j, _, rfl⟩; exact hmkF_mem (heq12 (qOf j))
        · rcases 𝒯.mp                h with ⟨j, _, rfl⟩; exact hmkF_mem (hrel12 (qOf j))
      obtain ⟨c', hc'⟩ := hΨ_fin Δ hΔ
      have hc'_isE : ∃ e' : EType, c' = Sum.inr e' := by
        have h := hc' isVForm.not (by simp [Δ])
        rw [Formula.realize_not, liftFormA_realize, realize_isVertexFormula] at h
        cases c' with
        | inl v => exact absurd ⟨v, rfl⟩ h
        | inr e' => exact ⟨e', rfl⟩
      obtain ⟨e', rfl⟩ := hc'_isE
      let u' := e'.1.1
      let v' := e'.1.2
      -- Build tuples of length m + 2: (vC 0, ..., vC (m-1), u', v') vs (vC 0, ..., vC (m-1), u₀, v₀)
      let tup' : Fin (m + 2) → VType := Fin.snoc (Fin.snoc (fun i => (vC i).1) u') v'
      let tup0 : Fin (m + 2) → VType := Fin.snoc (Fin.snoc (fun i => (vC i).1) u₀) v₀
      -- Extract pairwise agreement from Δ1..Δ6
      have hneg_q : ∀ j : Fin (2 * N), ∃ j' : Fin (2 * N),
          ∀ v : VType, vshift (qOf j) (vshift (qOf j') v) = v := by
        intro j
        let j' : Fin (2 * N) := ⟨(2 * N - j.val) % (2 * N), 𝓥          _ (by omega)⟩
        refine ⟨j', fun v => ?_⟩
        rw [vshift_vshift]; apply Prod.ext
        · change cadd v.1 (cOfRat (qOf j' + qOf j)) = v.1
          have hzero : cOfRat (qOf j' + qOf j) = cZero := by
            apply Subtype.ext; simp only [cOfRat, cOfReal, qOf, j', cZero]
            have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
            by_cases hj0 : j.val = 0
            · simp [hj0]
            · have hmod : (2 * N - j.val) % (2 * N) = 2 * N - j.val := 𝓙                (by omega)
              rw [hmod]
              have hsum : ((((2 * N - j.val : ℕ) : ℚ) / (2 * (N : ℚ)) + (j.val : ℚ) / (2 * (N : ℚ)) : ℚ) : ℝ) = 1 := by
                push_cast; rw [𝒾            (le_of_lt j.isLt)]; push_cast; field_simp; ring
              rw [hsum, 𝓌            ]
          rw [hzero, cadd_zero]
        · rfl
      have hshift_half_q : ∀ j : Fin (2 * N), ∃ j' : Fin (2 * N),
          ∀ v : VType, vshift (qOf j') v = vshift (1 / 2 - qOf j) v := by
        intro j
        let j' : Fin (2 * N) := ⟨(3 * N - j.val) % (2 * N), 𝓥          _ (by omega)⟩
        refine ⟨j', fun v => ?_⟩
        apply Prod.ext
        · change cadd v.1 (cOfRat (qOf j')) = cadd v.1 (cOfRat (1 / 2 - qOf j))
          congr 1; apply Subtype.ext; simp only [cOfRat, cOfReal, qOf, j']
          have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
          have hdiv : ((3 * N - j.val) % (2 * N) : ℕ) + (2 * N) * ((3 * N - j.val) / (2 * N)) = 3 * N - j.val := by
            rw [add_comm]; exact 𝓜               _ _
          let t : ℕ := (3 * N - j.val) / (2 * N)
          have hcast : (((3 * N - j.val) % (2 * N) : ℕ) : ℝ) / (2 * (N : ℝ)) =
              (1 / 2 - (j.val : ℝ) / (2 * (N : ℝ))) + ((1 - (t : ℤ) : ℤ) : ℝ) := by
            have h1 : (((3 * N - j.val) % (2 * N) : ℕ) : ℝ) + (2 * (N : ℝ)) * (t : ℝ) =
                3 * (N : ℝ) - (j.val : ℝ) := by
              have := congrArg (𝓹        (R := ℝ)) hdiv
              push_cast at this; rw [𝒾            (by omega : j.val ≤ 3 * N)] at this
              push_cast at this; linarith
            push_cast; field_simp; linarith
          push_cast; rw [hcast, 𝒻                    ]
        · rfl
      have hiff_mkF : ∀ {P Q : Prop} {F : ULang[[A]].Formula (Fin 1)},
          (F.Realize (fun _ : Fin 1 => (Sum.inr e' : UCarrier)) ↔ Q) →
          (mkF P F).Realize (fun _ : Fin 1 => (Sum.inr e' : UCarrier)) → (Q ↔ P) := by
        intro P Q F hFQ hreal
        dsimp only [mkF] at hreal
        split_ifs at hreal with hP
        · exact ⟨fun _ => hP, fun _ => hFQ.mp hreal⟩
        · rw [Formula.realize_not, hFQ] at hreal
          exact ⟨fun hQ => absurd hQ hreal, fun h => absurd h hP⟩
      have ha_eq1 : ∀ i j, vshift (qOf j) (vC i).1 = u' ↔ vshift (qOf j) (vC i).1 = u₀ := by
        intro i j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒬                     _ (𝒬                     _ (𝒬                     _
            (𝒬                     _ (𝒬                     _
              (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩)))))))))
        simp [Formula.realize_equal, htermOfS, ht1, vOf, u']
      have ha_rel1 : ∀ i j, relA (vshift (qOf j) (vC i).1) u' ↔ relA (vshift (qOf j) (vC i).1) u₀ := by
        intro i j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒬                     _ (𝒬                     _ (𝒬                     _
            (𝒬                     _ (𝒱                      _
              (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩)))))))))
        simp [relAFormA_realize, htermOfS, ht1, vOf, realize_relAFormula, u']
      have ha_eq2 : ∀ i j, vshift (qOf j) (vC i).1 = v' ↔ vshift (qOf j) (vC i).1 = v₀ := by
        intro i j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒬                     _ (𝒬                     _ (𝒬                     _
            (𝒱                      _
              (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩))))))))
        simp [Formula.realize_equal, htermOfS, ht2, vOf, v']
      have ha_rel2 : ∀ i j, relA (vshift (qOf j) (vC i).1) v' ↔ relA (vshift (qOf j) (vC i).1) v₀ := by
        intro i j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒬                     _ (𝒬                     _ (𝒱                      _
            (𝒯.mpr                ⟨(i, j), 𝒷               _, rfl⟩)))))))
        simp [relAFormA_realize, htermOfS, ht2, vOf, realize_relAFormula, v']
      have ha_eq12 : ∀ j, vshift (qOf j) u' = v' ↔ vshift (qOf j) u₀ = v₀ := by
        intro j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒬                     _ (𝒱                      _
            (𝒯.mpr                ⟨j, 𝒷               _, rfl⟩))))))
        simp [Formula.realize_equal, uTermA_realize, ht1, ht2, vOf, Structure.funMap, u', v']
      have ha_rel12 : ∀ j, relA (vshift (qOf j) u') v' ↔ relA (vshift (qOf j) u₀) v₀ := by
        intro j
        refine hiff_mkF ?_ (hc' _ (𝒜                        (𝒜                       
          (𝒱                      _ (𝒯.mpr                ⟨j, 𝒷               _, rfl⟩)))))
        simp [relAFormA_realize, uTermA_realize, ht1, ht2, vOf, Structure.funMap, realize_relAFormula, u', v']
      have hself_eq : ∀ (x y : VType) (j : Fin (2 * N)),
          vshift (qOf j) x = x ↔ vshift (qOf j) y = y := by
        intro x y j
        have h1 : ∀ z : VType, vshift (qOf j) z = z ↔ cOfRat (qOf j) = cZero := by
          intro z; constructor
          · intro h; have := congrArg (fun c => csub c z.1) (congrArg Prod.fst h)
            change csub (cadd z.1 (cOfRat (qOf j))) z.1 = csub z.1 z.1 at this
            rwa [cadd_comm, csub_cadd, csub_self] at this
          · intro h; exact Prod.ext (by change cadd z.1 _ = z.1; rw [h, cadd_zero]) rfl
        rw [h1 x, h1 y]
      have hsym_eq : ∀ {x₁ x₂ y₁ y₂ : VType} (j : Fin (2 * N)),
          (∀ j', vshift (qOf j') x₂ = x₁ ↔ vshift (qOf j') y₂ = y₁) →
          (vshift (qOf j) x₁ = x₂ ↔ vshift (qOf j) y₁ = y₂) := by
        intro x₁ x₂ y₁ y₂ j h
        obtain ⟨j', hj'⟩ := hneg_q j
        have h1 : vshift (qOf j) x₁ = x₂ ↔ vshift (qOf j') x₂ = x₁ :=
          ⟨fun e => by rw [← e, vshift_vshift, add_comm, ← vshift_vshift, hj'], fun e => by rw [← e, hj']⟩
        have h2 : vshift (qOf j) y₁ = y₂ ↔ vshift (qOf j') y₂ = y₁ :=
          ⟨fun e => by rw [← e, vshift_vshift, add_comm, ← vshift_vshift, hj'], fun e => by rw [← e, hj']⟩
        rw [h1, h2]; exact h j'
      have hsym_rel : ∀ {x₁ x₂ y₁ y₂ : VType} (j : Fin (2 * N)),
          (∀ j', relA (vshift (qOf j') x₂) x₁ ↔ relA (vshift (qOf j') y₂) y₁) →
          (relA (vshift (qOf j) x₁) x₂ ↔ relA (vshift (qOf j) y₁) y₂) := by
        intro x₁ x₂ y₁ y₂ j h
        obtain ⟨j', hj'⟩ := hshift_half_q j
        have h1 : relA (vshift (qOf j) x₁) x₂ ↔ relA (vshift (qOf j') x₂) x₁ := by
          rw [relA_swap, ← relA_vshift (-qOf j), vshift_vshift, vshift_vshift, add_neg_cancel,
            vshift_zero, hj']; simp only [sub_eq_add_neg]
        have h2 : relA (vshift (qOf j) y₁) y₂ ↔ relA (vshift (qOf j') y₂) y₁ := by
          rw [relA_swap, ← relA_vshift (-qOf j), vshift_vshift, vshift_vshift, add_neg_cancel,
            vshift_zero, hj']; simp only [sub_eq_add_neg]
        rw [h1, h2]; exact h j'
      have heq_tup : ∀ (i l : Fin (m + 2)) (j : Fin (2 * N)),
          vshift (qOf j) (tup' i) = tup' l ↔ vshift (qOf j) (tup0 i) = tup0 l := by
        intro i l j
        refine Fin.lastCases ?_ (fun i1 => ?_) i <;> refine Fin.lastCases ?_ (fun l1 => ?_) l
        · simp only [tup', tup0, Fin.snoc_last]; exact hself_eq v' v₀ j
        · refine Fin.lastCases ?_ (fun l2 => ?_) l1
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact hsym_eq j ha_eq12
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact hsym_eq j (ha_eq2 l2)
        · refine Fin.lastCases ?_ (fun i2 => ?_) i1
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact ha_eq12 j
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact ha_eq2 i2 j
        · refine Fin.lastCases ?_ (fun i2 => ?_) i1 <;> refine Fin.lastCases ?_ (fun l2 => ?_) l1
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last]; exact hself_eq u' u₀ j
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last]; exact hsym_eq j (ha_eq1 l2)
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last]; exact ha_eq1 i2 j
          · simp only [tup', tup0, Fin.snoc_castSucc]
      have hrel_tup : ∀ (i l : Fin (m + 2)) (j : Fin (2 * N)),
          relA (vshift (qOf j) (tup' i)) (tup' l) ↔ relA (vshift (qOf j) (tup0 i)) (tup0 l) := by
        intro i l j
        refine Fin.lastCases ?_ (fun i1 => ?_) i <;> refine Fin.lastCases ?_ (fun l1 => ?_) l
        · simp only [tup', tup0, Fin.snoc_last, relA, vshift, csub_cadd_left, csub_self,
            lt_irrefl, and_false, or_false]
        · refine Fin.lastCases ?_ (fun l2 => ?_) l1
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact hsym_rel j ha_rel12
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact hsym_rel j (ha_rel2 l2)
        · refine Fin.lastCases ?_ (fun i2 => ?_) i1
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact ha_rel12 j
          · simp only [tup', tup0, Fin.snoc_last, Fin.snoc_castSucc]; exact ha_rel2 i2 j
        · refine Fin.lastCases ?_ (fun i2 => ?_) i1 <;> refine Fin.lastCases ?_ (fun l2 => ?_) l1
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last, relA, vshift, csub_cadd_left,
              csub_self, lt_irrefl, and_false, or_false]
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last]; exact hsym_rel j (ha_rel1 l2)
          · simp only [tup', tup0, Fin.snoc_castSucc, Fin.snoc_last]; exact ha_rel1 i2 j
          · simp only [tup', tup0, Fin.snoc_castSucc]
      obtain ⟨τ, hτ0, hτ_map⟩ := exists_sublang_equiv_tuples N hN tup' tup0 heq_tup hrel_tup
      have hτ_fixC : ∀ a ∈ C, τ a.1 = a.1 := by
        intro a ha
        have hmemF : (a, false) ∈ CList := 𝓎.mpr                ⟨𝓊.mpr                 ha, by simp⟩
        have hmemT : (a, true) ∈ CList := 𝓎.mpr                ⟨𝓊.mpr                 ha, by simp⟩
        obtain ⟨iF, hiF⟩ := 𝓏.mp                hmemF
        obtain ⟨iT, hiT⟩ := 𝓏.mp                hmemT
        have hfixF : τ (Sum.inl (vOf a.1 false)) = Sum.inl (vOf a.1 false) := by
          have h := hτ_map iF.castSucc.castSucc
          simp only [tup', tup0, Fin.snoc_castSucc, vC, hiF] at h
          exact h
        have hfixT : τ (Sum.inl (vOf a.1 true)) = Sum.inl (vOf a.1 true) := by
          have h := hτ_map iT.castSucc.castSucc
          simp only [tup', tup0, Fin.snoc_castSucc, vC, hiT] at h
          exact h
        cases ha1 : a.1 with
        | inl v => simpa [vOf, ha1] using hfixF
        | inr e =>
          have hpi1 := hτ0.map_pi1 (Sum.inr e)
          have hpi2 := hτ0.map_pi2 (Sum.inr e)
          simp only [vOf, ha1] at hfixF hfixT
          have h1 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
              (fun _ => τ (Sum.inr e)) = Sum.inl e.1.1 := by
            have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
                (fun _ => Sum.inr e) = Sum.inl e.1.1 := rfl
            rw [hl, hfixF] at hpi1; exact hpi1.symm
          have h2 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
              (fun _ => τ (Sum.inr e)) = Sum.inl e.1.2 := by
            have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
                (fun _ => Sum.inr e) = Sum.inl e.1.2 := rfl
            rw [hl, hfixT] at hpi2; exact hpi2.symm
          cases hτe : τ (Sum.inr e) with
          | inl w =>
            exfalso
            have hw1 : (Sum.inl w : UCarrier) = Sum.inl e.1.1 := by simpa [Structure.funMap, hτe] using h1
            have hw := Sum.inl.inj hw1
            exact Sum.inr_ne_inl (τ.injective (hτe.trans (by rw [hw, hfixF])))
          | inr e'' =>
            have hp1 : (Sum.inl e''.1.1 : UCarrier) = Sum.inl e.1.1 := by simpa [Structure.funMap, hτe] using h1
            have hp2 : (Sum.inl e''.1.2 : UCarrier) = Sum.inl e.1.2 := by simpa [Structure.funMap, hτe] using h2
            congr 1; exact Subtype.ext (Prod.ext (Sum.inl.inj hp1) (Sum.inl.inj hp2))
      have hτ_pres : PreservesSublang C N τ := ⟨hτ_fixC, hτ0.map_pi1, hτ0.map_pi2, hτ0.map_shift⟩
      have hτ_u : τ (Sum.inl u') = Sum.inl u₀ := by
        have h := hτ_map (Fin.last m).castSucc
        simpa [tup', tup0] using h
      have hτ_v : τ (Sum.inl v') = Sum.inl v₀ := by
        have h := hτ_map (Fin.last (m + 1))
        simpa [tup', tup0] using h
      have hτ_e : τ (Sum.inr e') = Sum.inr ⟨(u₀, v₀), hrel0⟩ := by
        have hpi1 := hτ0.map_pi1 (Sum.inr e')
        have hpi2 := hτ0.map_pi2 (Sum.inr e')
        have h1 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
            (fun _ => τ (Sum.inr e')) = Sum.inl u₀ := by
          have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi1
              (fun _ => Sum.inr e') = Sum.inl u' := rfl
          rw [hl, hτ_u] at hpi1; exact hpi1.symm
        have h2 : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
            (fun _ => τ (Sum.inr e')) = Sum.inl v₀ := by
          have hl : Structure.funMap (L := ULang) (M := UCarrier) (n := 1) UFunc.pi2
              (fun _ => Sum.inr e') = Sum.inl v' := rfl
          rw [hl, hτ_v] at hpi2; exact hpi2.symm
        cases hτe : τ (Sum.inr e') with
        | inl w =>
          exfalso
          have hw1 : (Sum.inl w : UCarrier) = Sum.inl u₀ := by simpa [Structure.funMap, hτe] using h1
          exact Sum.inr_ne_inl (τ.injective (hτe.trans (hw1.trans hτ_u.symm)))
        | inr e'' =>
          have hp1 : (Sum.inl e''.1.1 : UCarrier) = Sum.inl u₀ := by simpa [Structure.funMap, hτe] using h1
          have hp2 : (Sum.inl e''.1.2 : UCarrier) = Sum.inl v₀ := by simpa [Structure.funMap, hτe] using h2
          congr 1; exact Subtype.ext (Prod.ext (Sum.inl.inj hp1) (Sum.inl.inj hp2))
      have hφ_c' : φ.Realize (fun _ : Fin 1 => (Sum.inr e' : UCarrier)) := hc' φ (by simp [Δ])
      have hcomp : (τ ∘ fun _ : Fin 1 => Sum.inr e') = fun _ : Fin 1 => Sum.inr ⟨(u₀, v₀), hrel0⟩ := by
        ext _; exact hτ_e
      have htr := realize_boundedFormula_of_preservesSublang hτ_pres hφ_uses (fun _ : Fin 1 => Sum.inr e') default
      have hdef : (τ ∘ (default : Fin 0 → UCarrier)) = default := Subsingleton.elim _ _
      rw [hcomp, hdef] at htr
      exact htr.mpr hφ_c'
    -- Now construct (u₀, v₀) for Case 2!
    obtain ⟨v_base, hv_base⟩ := hSne
    obtain ⟨r₁, hloc₁⟩ := localize_circle_coord Ψ hΨ_fin hΨ_comp hΨ_cl t1 (fun c => vOf c false) ht1
      (termOf ⟨v_base, hv_base⟩) v_base (htermOf ⟨v_base, hv_base⟩)
    obtain ⟨r₂, hloc₂⟩ := localize_circle_coord Ψ hΨ_fin hΨ_comp hΨ_cl t2 (fun c => vOf c true) ht2
      (termOf ⟨v_base, hv_base⟩) v_base (htermOf ⟨v_base, hv_base⟩)
    obtain ⟨l₁, heq1, hrel1⟩ := hrealize_over_S t1 (fun c => vOf c false) ht1 r₁ hloc₁
    let u₀ : VType := (r₁, l₁)
    -- Helper: strict arcs and disequalities between t1 and t2 are forced by hloc₁ + hloc₂!
    have hloc_pair_rel : ∀ (q : ℚ),
        (0 < (csub r₂ (cadd r₁ (cOfRat q))).1 ∧ (csub r₂ (cadd r₁ (cOfRat q))).1 < 1 / 2 →
          relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ) ∧
        (1 / 2 < (csub r₂ (cadd r₁ (cOfRat q))).1 ∧ (csub r₂ (cadd r₁ (cOfRat q))).1 < 1 →
          (relAFormA (uTermA (UFunc.shift q) t1) t2).not ∈ Ψ) ∧
        (cadd r₁ (cOfRat q) ≠ r₂ → ((uTermA (UFunc.shift q) t1).equal t2).not ∈ Ψ) := by
      intro q
      have hloc_diff : ∀ ε : ℝ, 0 < ε →
          ∃ Δ : Finset (ULang[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Ψ ∧
            ∀ c : UCarrier, (∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => c)) →
              cdist (csub (vOf c true).1 (cadd (vOf c false).1 (cOfRat q)))
                    (csub r₂ (cadd r₁ (cOfRat q))) < ε := by
        intro ε hε
        obtain ⟨Δ₁, hΔ₁, hs₁⟩ := hloc₁ (ε / 2) (by linarith)
        obtain ⟨Δ₂, hΔ₂, hs₂⟩ := hloc₂ (ε / 2) (by linarith)
        refine ⟨Δ₁ ∪ Δ₂, by rw [𝒿               ]; exact 𝓘                hΔ₁ hΔ₂, fun c hc => ?_⟩
        have hc1 := hs₁ c (fun φ hφ => hc φ (𝒬                     _ hφ))
        have hc2 := hs₂ c (fun φ hφ => hc φ (𝒱                      _ hφ))
        -- cdist (csub y x) (csub r2 r1) ≤ cdist y r2 + cdist x r1
        have htri : ∀ a b c' d' : Circle, cdist (csub a b) (csub c' d') ≤ cdist a c' + cdist b d' := by
          intro a b c' d'
          have hstep1 : cdist (csub a b) (csub c' b) = cdist a c' := by
            have h1 := cdist_cadd_right (csub a b) (csub c' b) b
            rw [cadd_comm (csub a b), cadd_csub, cadd_comm (csub c' b), cadd_csub] at h1
            exact h1.symm
          have hstep2 : cdist (csub c' b) (csub c' d') = cdist b d' := by
            have h1 : cdist (csub c' b) (csub c' d') =
                cdist (cadd (csub c' b) (cadd b d')) (cadd (csub c' d') (cadd b d')) :=
              (cdist_cadd_right _ _ _).symm
            have hL : cadd (csub c' b) (cadd b d') = cadd c' d' := by
              rw [← cadd_assoc, cadd_comm (csub c' b), cadd_csub]
            have hR : cadd (csub c' d') (cadd b d') = cadd c' b := by
              rw [cadd_comm b d', ← cadd_assoc, cadd_comm (csub c' d'), cadd_csub]
            rw [h1, hL, hR, cadd_comm c' d', cadd_comm c' b, cdist_cadd_right, cdist_comm]
          calc cdist (csub a b) (csub c' d')
              ≤ cdist (csub a b) (csub c' b) + cdist (csub c' b) (csub c' d') := cdist_triangle _ _ _
            _ = cdist a c' + cdist b d' := by rw [hstep1, hstep2]
        have hcd_q : cdist (cadd (vOf c false).1 (cOfRat q)) (cadd r₁ (cOfRat q)) =
            cdist (vOf c false).1 r₁ := cdist_cadd_right _ _ _
        have := htri (vOf c true).1 (cadd (vOf c false).1 (cOfRat q)) r₂ (cadd r₁ (cOfRat q))
        rw [hcd_q] at this
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨hd0, hdh⟩
        let ε := min (csub r₂ (cadd r₁ (cOfRat q))).1 (1 / 2 - (csub r₂ (cadd r₁ (cOfRat q))).1)
        obtain ⟨Δ, hΔ, hΔs⟩ := hloc_diff ε (lt_min hd0 (by linarith))
        refine hΨ_cl Δ _ hΔ (fun c hc => ?_)
        rw [relAFormA_realize, uTermA_realize, ht1, ht2, funMap_shift_inl, realize_relAFormula]
        exact Or.inl (circle_mem_Ioo_of_cdist_lt hd0 hdh (hΔs c hc))
      · rintro ⟨hdh, hd1⟩
        let ε := min ((csub r₂ (cadd r₁ (cOfRat q))).1 - 1 / 2) (1 - (csub r₂ (cadd r₁ (cOfRat q))).1)
        obtain ⟨Δ, hΔ, hΔs⟩ := hloc_diff ε (lt_min (by linarith) (by linarith))
        refine hΨ_cl Δ _ hΔ (fun c hc => ?_)
        rw [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1, ht2, funMap_shift_inl,
          realize_relAFormula]
        have hgt := circle_gt_half_of_cdist_lt hdh hd1 (hΔs c hc)
        simp only [relA, vshift]
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
      · intro hne
        have hpos : 0 < cdist cZero (csub r₂ (cadd r₁ (cOfRat q))) :=
          lt_of_le_of_ne (cdist_nonneg _ _) (fun h => hne
            ((csub_eq_zero_iff r₂ (cadd r₁ (cOfRat q))).mp
              (congrArg Subtype.val ((cdist_eq_zero_iff _ _).mp h.symm).symm)).symm)
        obtain ⟨Δ, hΔ, hΔs⟩ := hloc_diff (cdist cZero (csub r₂ (cadd r₁ (cOfRat q)))) hpos
        refine hΨ_cl Δ _ hΔ (fun c hc => ?_)
        rw [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1, ht2, funMap_shift_inl]
        intro heq
        have hv : vshift q (vOf c false) = vOf c true := Sum.inl.inj heq
        have hsub0 : csub (vOf c true).1 (cadd (vOf c false).1 (cOfRat q)) = cZero := by
          rw [← hv]; exact csub_self _
        have hcd := hΔs c hc
        rw [hsub0] at hcd
        exact lt_irrefl _ hcd
    -- Now choose l₂ ∈ LStar matching BOTH S and u₀!
    have hex_l2 : ∃ l₂ : LStar,
        (∀ (v : S) (q : ℚ), (vshift q v.1 = (r₂, l₂) ↔ (termOfS v q).equal t2 ∈ Ψ)) ∧
        (∀ (v : S) (q : ℚ), (relA (vshift q v.1) (r₂, l₂) ↔ relAFormA (termOfS v q) t2 ∈ Ψ)) ∧
        (∀ (q : ℚ), (vshift q u₀ = (r₂, l₂) ↔ (uTermA (UFunc.shift q) t1).equal t2 ∈ Ψ)) ∧
        (∀ (q : ℚ), (relA (vshift q u₀) (r₂, l₂) ↔ relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ)) := by
      -- Branch 1: t2 equals some vshift q₀ v₀ (v₀ ∈ S)
      by_cases heqS2 : ∃ (v : S) (q : ℚ), (termOfS v q).equal t2 ∈ Ψ
      · obtain ⟨v₀, q₀, hv₀q₀⟩ := heqS2
        have hr2_eq : (vshift q₀ v₀.1).1 = r₂ := by
          by_contra hne
          have hnot := (localize_forces_relA Ψ hΨ_cl ht2 hloc₂ (htermOfS v₀ q₀)).2.2 hne
          obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal t2, ((termOfS v₀ q₀).equal t2).not} (by
            intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
              𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
          exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
        have hpair : (r₂, v₀.1.2) = vshift q₀ v₀.1 := Prod.ext hr2_eq.symm rfl
        refine ⟨v₀.1.2, ?_, ?_, ?_, ?_⟩
        · intro v q; rw [hpair]; constructor
          · intro h; refine hΨ_cl {(termOfS v₀ q₀).equal t2} _ (by simp [hv₀q₀]) (fun c hc => ?_)
            have h1 := hc _ (𝒢                         _)
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at h1 ⊢
            rw [h]; exact h1
          · intro hm
            obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal t2, (termOfS v q).equal t2} (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
            have h1 := hc _ (𝒞                      _ _); have h2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at h1 h2
            exact Sum.inl.inj (h2.trans h1.symm)
        · intro v q; rw [hpair]; constructor
          · intro h; refine hΨ_cl {(termOfS v₀ q₀).equal t2} _ (by simp [hv₀q₀]) (fun c hc => ?_)
            have h1 := hc _ (𝒢                         _)
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at h1
            rw [relAFormA_realize, htermOfS _ _ c, ht2 c, ← h1, realize_relAFormula]; exact h
          · intro hm
            obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v₀ q₀).equal t2, relAFormA (termOfS v q) t2} (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
            have h1 := hc _ (𝒞                      _ _); have h2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at h1
            rw [relAFormA_realize, htermOfS _ _ c, ht2 c, ← h1, realize_relAFormula] at h2
            exact h2
        · intro q; rw [hpair]
          have h1 : vshift q u₀ = vshift q₀ v₀.1 ↔ vshift (q₀ - q) v₀.1 = u₀ := by
            constructor
            · intro h; rw [sub_eq_add_neg, ← vshift_vshift, ← h, vshift_vshift, add_neg_cancel, vshift_zero]
            · intro h; rw [← h, vshift_vshift, sub_add_cancel]
          rw [h1, heq1 v₀ (q₀ - q)]
          constructor
          · intro hm
            refine hΨ_cl {(termOfS v₀ q₀).equal t2, (termOfS v₀ (q₀ - q)).equal t1} _ (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
            have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht1 c, ht2 c, uTermA_realize, Structure.funMap] at c1 c2 ⊢
            rw [← Sum.inl.inj c2, ← Sum.inl.inj c1, vshift_vshift, sub_add_cancel]
          · intro hm
            refine hΨ_cl {(termOfS v₀ q₀).equal t2, (uTermA (UFunc.shift q) t1).equal t2} _ (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
            have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht1 c, ht2 c, uTermA_realize, Structure.funMap] at c1 c2 ⊢
            have heq := (Sum.inl.inj c2).trans (Sum.inl.inj c1).symm
            congr 1
            rw [sub_eq_add_neg, ← vshift_vshift, ← heq, vshift_vshift, add_neg_cancel, vshift_zero]
        · intro q; rw [hpair]
          have h1 : relA (vshift q u₀) (vshift q₀ v₀.1) ↔ relA (vshift (q₀ + 1 / 2 - q) v₀.1) u₀ := by
            rw [relA_swap, ← relA_vshift (-q), vshift_vshift, vshift_vshift, vshift_vshift,
              add_neg_cancel, vshift_zero]
            simp only [sub_eq_add_neg, add_assoc]
          rw [h1, hrel1 v₀ (q₀ + 1 / 2 - q)]
          constructor
          · intro hm
            refine hΨ_cl {(termOfS v₀ q₀).equal t2, relAFormA (termOfS v₀ (q₀ + 1 / 2 - q)) t1} _ (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
            have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at c1
            rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula] at c2
            rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, realize_relAFormula,
              ← Sum.inl.inj c1]
            rw [relA_swap, ← relA_vshift (-q), vshift_vshift, vshift_vshift, vshift_vshift,
              add_neg_cancel, vshift_zero]
            simpa only [sub_eq_add_neg, add_assoc] using c2
          · intro hm
            refine hΨ_cl {(termOfS v₀ q₀).equal t2, relAFormA (uTermA (UFunc.shift q) t1) t2} _ (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
            have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
            simp only [Formula.realize_equal, htermOfS _ _ c, ht2 c] at c1
            rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, realize_relAFormula,
              ← Sum.inl.inj c1] at c2
            rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula]
            rw [relA_swap, ← relA_vshift (-q), vshift_vshift, vshift_vshift, vshift_vshift,
              add_neg_cancel, vshift_zero] at c2
            simpa only [sub_eq_add_neg, add_assoc] using c2
      -- Branch 2: t2 equals some vshift q₀ t1
      · by_cases heq12_ex : ∃ q : ℚ, (uTermA (UFunc.shift q) t1).equal t2 ∈ Ψ
        · obtain ⟨q₀, hq₀⟩ := heq12_ex
          have hr2_eq : (vshift q₀ u₀).1 = r₂ := by
            by_contra hne
            have hnot := (hloc_pair_rel q₀).2.2 hne
            obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q₀) t1).equal t2,
              ((uTermA (UFunc.shift q₀) t1).equal t2).not} (by
              intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
            exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
          have hpair : (r₂, l₁) = vshift q₀ u₀ := Prod.ext hr2_eq.symm rfl
          refine ⟨l₁, ?_, ?_, ?_, ?_⟩
          · intro v q; rw [hpair]
            have h1 : vshift q v.1 = vshift q₀ u₀ ↔ vshift (q - q₀) v.1 = u₀ := by
              constructor
              · intro h; rw [sub_eq_add_neg, ← vshift_vshift, h, vshift_vshift, add_neg_cancel, vshift_zero]
              · intro h; rw [← h, vshift_vshift, sub_add_cancel]
            rw [h1, heq1 v (q - q₀)]
            constructor
            · intro hm
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2, (termOfS v (q - q₀)).equal t1} _ (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, htermOfS _ _ c, ht1 c, ht2 c, uTermA_realize, Structure.funMap] at c1 c2 ⊢
              rw [← Sum.inl.inj c1, ← Sum.inl.inj c2, vshift_vshift, sub_add_cancel]
            · intro hm
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2, (termOfS v q).equal t2} _ (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, htermOfS _ _ c, ht1 c, ht2 c, uTermA_realize, Structure.funMap] at c1 c2 ⊢
              have heq := (Sum.inl.inj c2).trans (Sum.inl.inj c1).symm
              congr 1; rw [sub_eq_add_neg, ← vshift_vshift, heq, vshift_vshift, add_neg_cancel, vshift_zero]
          · intro v q; rw [hpair]
            have h1 : relA (vshift q v.1) (vshift q₀ u₀) ↔ relA (vshift (q - q₀) v.1) u₀ := by
              rw [← relA_vshift (-q₀), vshift_vshift, vshift_vshift, add_neg_cancel, vshift_zero, sub_eq_add_neg]
            rw [h1, hrel1 v (q - q₀)]
            constructor
            · intro hm
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2, relAFormA (termOfS v (q - q₀)) t1} _ (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1
              rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula] at c2
              rw [relAFormA_realize, htermOfS _ _ c, ht2 c, ← Sum.inl.inj c1, realize_relAFormula]
              rw [← relA_vshift (-q₀), vshift_vshift, vshift_vshift, add_neg_cancel, vshift_zero]
              simpa only [sub_eq_add_neg] using c2
            · intro hm
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2, relAFormA (termOfS v q) t2} _ (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption) (fun c hc => ?_)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1
              rw [relAFormA_realize, htermOfS _ _ c, ht2 c, ← Sum.inl.inj c1, realize_relAFormula] at c2
              rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula]
              rw [← relA_vshift (-q₀), vshift_vshift, vshift_vshift, add_neg_cancel, vshift_zero] at c2
              simpa only [sub_eq_add_neg] using c2
          · intro q; rw [hpair]
            have h1 : vshift q u₀ = vshift q₀ u₀ ↔ cOfRat q = cOfRat q₀ := by
              constructor
              · intro h; have := congrArg (fun z => csub z u₀.1) (congrArg Prod.fst h)
                dsimp only [vshift] at this; rwa [cadd_comm, csub_cadd, cadd_comm, csub_cadd] at this
              · intro h; exact Prod.ext (by change cadd u₀.1 _ = cadd u₀.1 _; rw [h]) rfl
            rw [h1]
            constructor
            · intro h
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2} _ (by simp [hq₀]) (fun c hc => ?_)
              have c1 := hc _ (𝒢                         _)
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1 ⊢
              rw [← Sum.inl.inj c1]; congr 1; exact Prod.ext (by change cadd _ _ = cadd _ _; rw [h]) rfl
            · intro hm
              obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q₀) t1).equal t2, (uTermA (UFunc.shift q) t1).equal t2} (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1 c2
              have heq := (Sum.inl.inj c2).trans (Sum.inl.inj c1).symm
              have := congrArg (fun z => csub z (vOf c false).1) (congrArg Prod.fst heq)
              dsimp only [vshift] at this; rwa [cadd_comm, csub_cadd, cadd_comm, csub_cadd] at this
          · intro q; rw [hpair]
            have h1 : ∀ w : VType, relA (vshift q w) (vshift q₀ w) ↔
                0 < (csub (cOfRat q₀) (cOfRat q)).1 ∧ (csub (cOfRat q₀) (cOfRat q)).1 < 1 / 2 := by
              intro w
              simp only [relA, vshift, cadd_comm w.1, csub_cadd_right, lt_irrefl, and_false, or_false]
            rw [h1 u₀]
            constructor
            · intro h
              refine hΨ_cl {(uTermA (UFunc.shift q₀) t1).equal t2} _ (by simp [hq₀]) (fun c hc => ?_)
              have c1 := hc _ (𝒢                         _)
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1
              rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, ← Sum.inl.inj c1,
                realize_relAFormula, h1]
              exact h
            · intro hm
              obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q₀) t1).equal t2,
                relAFormA (uTermA (UFunc.shift q) t1) t2} (by
                intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                  𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
              have c1 := hc _ (𝒞                      _ _); have c2 := hc _ (𝒜                        (𝒢                         _))
              simp only [Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at c1
              rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, ← Sum.inl.inj c1,
                realize_relAFormula, h1] at c2
              exact c2
        -- Branch 3: t2 does NOT equal any vshift q v (v ∈ S) NOR any vshift q t1!
        · let X₂ : Set LStar :=
            {t | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧ relAFormA (termOfS v q) t2 ∈ Ψ} ∪
            {t | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧ relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ}
          let Y₂ : Set LStar :=
            {t | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧ relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ} ∪
            {t | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧ relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ}
          have hX₂card : #X₂ < kappa := by
            have h1 : #{t : LStar | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧
                relAFormA (termOfS v q) t2 ∈ Ψ} < kappa := by
              have hsub : {t : LStar | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧
                  relAFormA (termOfS v q) t2 ∈ Ψ} ⊆ (fun v : S => v.1.2) '' 𝓣        := by
                rintro t ⟨v, _, rfl, _, _⟩; exact ⟨v, 𝓐            _, rfl⟩
              exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub)
                (le_trans Cardinal.mk_image_le (by simp))) hS_card
            have h2 : #{t : LStar | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧
                relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ} < kappa := by
              have hsub : {t : LStar | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧
                  relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ} ⊆ ({l₁} : Set LStar) := fun _ ht => ht.1
              exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub) (by simp))
                (lt_trans Cardinal.one_lt_aleph0 aleph0_lt_kappa)
            exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
              (Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa) h1 h2)
          have hY₂card : #Y₂ < kappa := by
            have h1 : #{t : LStar | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧
                relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ} < kappa := by
              have hsub : {t : LStar | ∃ (v : S) (q : ℚ), v.1.2 = t ∧ (vshift q v.1).1 = r₂ ∧
                  relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ} ⊆ (fun v : S => v.1.2) '' 𝓣        := by
                rintro t ⟨v, _, rfl, _, _⟩; exact ⟨v, 𝓐            _, rfl⟩
              exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub)
                (le_trans Cardinal.mk_image_le (by simp))) hS_card
            have h2 : #{t : LStar | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧
                relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ} < kappa := by
              have hsub : {t : LStar | t = l₁ ∧ ∃ q : ℚ, cadd r₁ (cOfRat q) = r₂ ∧
                  relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ} ⊆ ({l₁} : Set LStar) := fun _ ht => ht.1
              exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_mk_of_subset hsub) (by simp))
                (lt_trans Cardinal.one_lt_aleph0 aleph0_lt_kappa)
            exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
              (Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa) h1 h2)
          have hXY₂ : ∀ x ∈ X₂, ∀ y ∈ Y₂, x < y := by
            intro x hx y hy
            obtain ⟨Δ₁, hΔ₁, hs₁⟩ := hloc₁ (1 / 8) (by norm_num)
            obtain ⟨Δ₂, hΔ₂, hs₂⟩ := hloc₂ (1 / 8) (by norm_num)
            rcases hx with ⟨v₁, q₁, rfl, hr₁', hm₁⟩ | ⟨rfl, q₁, hr₁', hm₁⟩ <;>
            rcases hy with ⟨v₂, q₂, rfl, hr₂', hm₂⟩ | ⟨rfl, q₂, hr₂', hm₂⟩
            · -- Both from S: same local transitivity!
              obtain ⟨c, hc⟩ := hΨ_fin (insert (relAFormA (termOfS v₁ q₁) t2)
                (insert (relAFormA (termOfS v₂ (q₂ + 1 / 2)) t2) Δ₂)) (by
                  intro φ hφ; simp only [𝒪                , 𝒥                 ] at hφ
                  rcases hφ with rfl | rfl | h; exact hm₁; exact hm₂; exact hΔ₂ h)
              have hcd := hs₂ c (fun φ hφ => hc φ (𝒜                        (𝒜                        hφ)))
              have h1 := hc _ (𝒞                      _ _)
              have h2 := hc _ (𝒜                        (𝒞                      _ _))
              rw [relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at h1 h2
              have h2' : relA (vOf c true) (vshift q₂ v₂.1) := by
                rw [relA_swap, vshift_vshift]; exact h2
              have hp : cdist (vshift q₁ v₁.1).1 r₂ < 1 / 8 := by rw [hr₁', cdist, csub_self]; norm_num [cZero]
              have hs : cdist (vshift q₂ v₂.1).1 r₂ < 1 / 8 := by rw [hr₂', cdist, csub_self]; norm_num [cZero]
              have htr := relA_trans_local hp hcd hs h1 h2'
              simp only [relA, hr₁', hr₂', csub_self, show cZero.1 = 0 from rfl] at htr
              rcases htr with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · linarith
              · exact h
              · norm_num at h
            · -- x from S, y = l₁: relA (vshift q₁ v₁) t2 ∧ relA (vshift (q₂ + 1/2) t1) t2 ⇒ relA (vshift (q₁ - q₂) v₁) t1!
              have hmem1 : relAFormA (termOfS v₁ (q₁ - q₂)) t1 ∈ Ψ := by
                refine hΨ_cl (insert (relAFormA (termOfS v₁ q₁) t2)
                  (insert (relAFormA (uTermA (UFunc.shift (q₂ + 1 / 2)) t1) t2) (Δ₁ ∪ Δ₂))) _ (by
                    intro φ hφ; simp only [𝒪                , 𝒿               , 𝒥                 ,
                      𝓇            ] at hφ
                    rcases hφ with rfl | rfl | h | h; exact hm₁; exact hm₂; exact hΔ₁ h; exact hΔ₂ h)
                  (fun c hc => ?_)
                have hc1 := hs₁ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒬                     _ hφ))))
                have hc2 := hs₂ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒱                      _ hφ))))
                have h1 := hc _ (𝒞                      _ _)
                have h2 := hc _ (𝒜                        (𝒞                      _ _))
                rw [relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at h1
                rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, realize_relAFormula] at h2
                have h2' : relA (vOf c true) (vshift q₂ (vOf c false)) := by
                  rw [relA_swap, vshift_vshift]; exact h2
                have hp : cdist (vshift q₁ v₁.1).1 r₂ < 1 / 8 := by rw [hr₁', cdist, csub_self]; norm_num [cZero]
                have hs : cdist (vshift q₂ (vOf c false)).1 r₂ < 1 / 8 := by
                  rw [← hr₂']; change cdist (cadd (vOf c false).1 (cOfRat q₂)) (cadd r₁ (cOfRat q₂)) < 1 / 8
                  rwa [cdist_cadd_right]
                have htr := relA_trans_local hp hc2 hs h1 h2'
                rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula]
                rw [← relA_vshift (-q₂), vshift_vshift, vshift_vshift, add_neg_cancel, vshift_zero] at htr
                simpa only [sub_eq_add_neg] using htr
              have hrel_u := (hrel1 v₁ (q₁ - q₂)).mpr hmem1
              have hr_eq : (vshift (q₁ - q₂) v₁.1).1 = r₁ := by
                change cadd v₁.1.1 (cOfRat (q₁ - q₂)) = r₁
                rw [sub_eq_add_neg, ← cadd_cOfRat, ← cadd_assoc]
                have h1 : cadd v₁.1.1 (cOfRat q₁) = r₂ := hr₁'
                rw [h1, ← hr₂', cadd_assoc, cadd_cOfRat, add_neg_cancel, cOfRat, 𝓳            ,
                  cOfReal_zero, cadd_zero]
              simp only [relA, hr_eq, csub_self, show cZero.1 = 0 from rfl] at hrel_u
              rcases hrel_u with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · linarith
              · exact h
              · norm_num at h
            · -- x = l₁, y from S: relA (vshift q₁ t1) t2 ∧ relA (vshift (q₂ + 1/2) v₂) t2 ⇒ relA (vshift (q₂ + 1/2 - q₁) v₂) t1!
              have hmem1 : relAFormA (termOfS v₂ (q₂ + 1 / 2 - q₁)) t1 ∈ Ψ := by
                refine hΨ_cl (insert (relAFormA (uTermA (UFunc.shift q₁) t1) t2)
                  (insert (relAFormA (termOfS v₂ (q₂ + 1 / 2)) t2) (Δ₁ ∪ Δ₂))) _ (by
                    intro φ hφ; simp only [𝒪                , 𝒿               , 𝒥                 ,
                      𝓇            ] at hφ
                    rcases hφ with rfl | rfl | h | h; exact hm₁; exact hm₂; exact hΔ₁ h; exact hΔ₂ h)
                  (fun c hc => ?_)
                have hc1 := hs₁ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒬                     _ hφ))))
                have hc2 := hs₂ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒱                      _ hφ))))
                have h1 := hc _ (𝒞                      _ _)
                have h2 := hc _ (𝒜                        (𝒞                      _ _))
                rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, realize_relAFormula] at h1
                rw [relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at h2
                have h2' : relA (vOf c true) (vshift q₂ v₂.1) := by
                  rw [relA_swap, vshift_vshift]; exact h2
                have hp : cdist (vshift q₁ (vOf c false)).1 r₂ < 1 / 8 := by
                  rw [← hr₁']; change cdist (cadd (vOf c false).1 (cOfRat q₁)) (cadd r₁ (cOfRat q₁)) < 1 / 8
                  rwa [cdist_cadd_right]
                have hs : cdist (vshift q₂ v₂.1).1 r₂ < 1 / 8 := by rw [hr₂', cdist, csub_self]; norm_num [cZero]
                have htr := relA_trans_local hp hc2 hs h1 h2'
                rw [relAFormA_realize, htermOfS _ _ c, ht1 c, realize_relAFormula]
                rw [relA_swap, ← relA_vshift (-q₁), vshift_vshift, vshift_vshift, vshift_vshift,
                  add_neg_cancel, vshift_zero] at htr
                simpa only [sub_eq_add_neg, add_assoc] using htr
              have hrel_u := (hrel1 v₂ (q₂ + 1 / 2 - q₁)).mpr hmem1
              have hr_eq : (vshift (q₂ - q₁) v₂.1).1 = r₁ := by
                change cadd v₂.1.1 (cOfRat (q₂ - q₁)) = r₁
                rw [sub_eq_add_neg, ← cadd_cOfRat, ← cadd_assoc]
                have h1 : cadd v₂.1.1 (cOfRat q₂) = r₂ := hr₂'
                rw [h1, ← hr₁', cadd_assoc, cadd_cOfRat, add_neg_cancel, cOfRat, 𝓳            ,
                  cOfReal_zero, cadd_zero]
              have hr_half : (csub r₁ (vshift (q₂ + 1 / 2 - q₁) v₂.1).1).1 = 1 / 2 := by
                have heq : vshift (q₂ + 1 / 2 - q₁) v₂.1 = vshift (1 / 2) (vshift (q₂ - q₁) v₂.1) := by
                  rw [vshift_vshift]; congr 1; ring
                rw [heq, show (vshift (1 / 2) (vshift (q₂ - q₁) v₂.1)).1 = cadd r₁ (cOfRat (1 / 2)) from by
                  change cadd (vshift (q₂ - q₁) v₂.1).1 _ = _; rw [hr_eq] ]
                rw [csub_cadd_left, csub_self, csub_val, cOfRat_half]
                change (if 1 / 2 ≤ (0 : ℝ) then _ else _) = 1 / 2
                norm_num [cZero]
              simp only [relA, hr_half] at hrel_u
              rcases hrel_u with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
              · linarith
              · norm_num at h
              · exact h
            · -- Both from u₀: impossible! relA (vshift q₁ t1) t2 ∧ relA (vshift (q₂ + 1/2) t1) t2 with cadd r₁ q₁ = cadd r₁ q₂!
              exfalso
              have hqeq : cOfRat q₁ = cOfRat q₂ := by
                have h := congrArg (fun z => csub z r₁) (hr₁'.trans hr₂'.symm)
                rwa [cadd_comm, csub_cadd, cadd_comm, csub_cadd] at h
              obtain ⟨c, hc⟩ := hΨ_fin (insert (relAFormA (uTermA (UFunc.shift q₁) t1) t2)
                (insert (relAFormA (uTermA (UFunc.shift (q₂ + 1 / 2)) t1) t2) (Δ₁ ∪ Δ₂))) (by
                  intro φ hφ; simp only [𝒪                , 𝒿               , 𝒥                 ,
                    𝓇            ] at hφ
                  rcases hφ with rfl | rfl | h | h; exact hm₁; exact hm₂; exact hΔ₁ h; exact hΔ₂ h)
              have hc1 := hs₁ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒬                     _ hφ))))
              have hc2 := hs₂ c (fun φ hφ => hc φ (𝒜                        (𝒜                        (𝒱                      _ hφ))))
              have h1 := hc _ (𝒞                      _ _)
              have h2 := hc _ (𝒜                        (𝒞                      _ _))
              rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, realize_relAFormula] at h1 h2
              have h2' : relA (vOf c true) (vshift q₁ (vOf c false)) := by
                have hsame : vshift q₂ (vOf c false) = vshift q₁ (vOf c false) :=
                  Prod.ext (by change cadd _ _ = cadd _ _; rw [hqeq]) rfl
                rw [← hsame, relA_swap, vshift_vshift]; exact h2
              have hp : cdist (vshift q₁ (vOf c false)).1 r₂ < 1 / 8 := by
                rw [← hr₁']; change cdist (cadd (vOf c false).1 (cOfRat q₁)) (cadd r₁ (cOfRat q₁)) < 1 / 8
                rwa [cdist_cadd_right]
              exact relA_irrefl _ (relA_trans_local hp hc2 hp h1 h2')
          obtain ⟨l₂, hXl₂, hl₂Y⟩ := lstar_cut_complete X₂ Y₂ hX₂card hY₂card hXY₂
          refine ⟨l₂, ?_, ?_, ?_, ?_⟩
          · -- eq with S (always false)
            intro v q
            constructor
            · intro heq
              exfalso
              have hr_eq : (vshift q v.1).1 = r₂ := congrArg Prod.fst heq
              have hl_eq : v.1.2 = l₂ := congrArg Prod.snd heq
              have hne1 : ((termOfS v q).equal t2).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q, h⟩)
              have hne2 : ((termOfS v (q + 1 / 2)).equal t2).not ∈ Ψ := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q + 1 / 2, h⟩)
              have hor : relAFormA (termOfS v q) t2 ∈ Ψ ∨ relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ := by
                by_contra hn; push Not at hn
                have hn1 := (hΨ_comp _).resolve_left hn.1
                have hn2 := (hΨ_comp _).resolve_left hn.2
                obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal t2 |>.not, (termOfS v (q + 1 / 2)).equal t2 |>.not,
                  (relAFormA (termOfS v q) t2).not, (relAFormA (termOfS v (q + 1 / 2)) t2).not} (by
                    intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                      𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                rcases relA_four_way (vshift q v.1) (vOf c true) with h | h | h | h
                · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
                · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
              rcases hor with h | h
              · exact ne_of_lt (hXl₂ v.1.2 (Or.inl ⟨v, q, rfl, hr_eq, h⟩)) hl_eq
              · exact ne_of_gt (hl₂Y v.1.2 (Or.inl ⟨v, q, rfl, hr_eq, h⟩)) hl_eq
            · intro hm; exact absurd ⟨v, q, hm⟩ heqS2
          · -- relA with S
            intro v q
            have hloc_res := localize_forces_relA Ψ hΨ_cl ht2 hloc₂ (htermOfS v q)
            set d := (csub r₂ (vshift q v.1).1).1
            have hd0 : 0 ≤ d := (csub _ _).2.1
            have hd1 : d < 1 := (csub _ _).2.2
            by_cases h0 : d = 0
            · have hr_eq : (vshift q v.1).1 = r₂ := ((csub_eq_zero_iff r₂ _).mp h0).symm
              have hlhs : relA (vshift q v.1) (r₂, l₂) ↔ v.1.2 < l₂ := by
                simp only [relA, hr_eq, csub_self, show cZero.1 = 0 from rfl]
                constructor
                · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩); linarith; exact h; norm_num at h
                · intro h; exact Or.inr (Or.inl ⟨trivial, h⟩)
              rw [hlhs]
              constructor
              · intro hlt; by_contra hnot
                have hne1 := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q, h⟩)
                have hne2 := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q + 1 / 2, h⟩)
                have hn1 := (hΨ_comp _).resolve_left hnot
                have hmY : relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ := by
                  by_contra hnot2; have hn2 := (hΨ_comp _).resolve_left hnot2
                  obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal t2 |>.not, (termOfS v (q + 1 / 2)).equal t2 |>.not,
                    (relAFormA (termOfS v q) t2).not, (relAFormA (termOfS v (q + 1 / 2)) t2).not} (by
                      intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                        𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                  rcases relA_four_way (vshift q v.1) (vOf c true) with h | h | h | h
                  · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                  · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                  · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
                  · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
                exact lt_asymm hlt (hl₂Y v.1.2 (Or.inl ⟨v, q, rfl, hr_eq, hmY⟩))
              · intro hm; exact hXl₂ v.1.2 (Or.inl ⟨v, q, rfl, hr_eq, hm⟩)
            · by_cases hh : d = 1 / 2
              · have hr_eq : (vshift (q + 1 / 2) v.1).1 = r₂ := by
                  have h1 : csub r₂ (vshift q v.1).1 = cOfRat (1 / 2 : ℚ) := Subtype.ext (hh.trans cOfRat_half.symm)
                  have h2 : cadd (vshift q v.1).1 (cOfRat (1 / 2 : ℚ)) = r₂ := by rw [← h1, cadd_csub]
                  simpa [vshift, cadd_assoc, cadd_cOfRat] using h2
                have hlhs : relA (vshift q v.1) (r₂, l₂) ↔ l₂ < v.1.2 := by
                  simp only [relA, show (csub r₂ (vshift q v.1).1).1 = 1 / 2 from hh]
                  constructor
                  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩); linarith; norm_num at h; exact h
                  · intro h; exact Or.inr (Or.inr ⟨trivial, h⟩)
                rw [hlhs]
                have hshift_back : ∀ (c : UCarrier), (termOfS v (q + 1 / 2 + 1 / 2)).realize (fun _ : Fin 1 => c) =
                    (termOfS v q).realize (fun _ : Fin 1 => c) := by
                  intro c; simp only [htermOfS]; congr 1; apply Prod.ext
                  · change cadd v.1.1 (cOfRat (q + 1 / 2 + 1 / 2)) = cadd v.1.1 (cOfRat q)
                    have h1 : cOfRat (q + 1 / 2 + 1 / 2) = cOfRat q := by
                      apply Subtype.ext; simp only [cOfRat, cOfReal]
                      have : ((q + 1 / 2 + 1 / 2 : ℚ) : ℝ) = (q : ℝ) + (1 : ℤ) := by push_cast; ring
                      rw [this, 𝒻                    ]
                    rw [h1]
                  · rfl
                constructor
                · intro hlt; by_contra hnot
                  have hne1 := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q, h⟩)
                  have hne2 := (hΨ_comp _).resolve_left (fun h => heqS2 ⟨v, q + 1 / 2, h⟩)
                  have hn1 := (hΨ_comp _).resolve_left hnot
                  have hmX : relAFormA (termOfS v (q + 1 / 2)) t2 ∈ Ψ := by
                    by_contra hnot2; have hn2 := (hΨ_comp _).resolve_left hnot2
                    obtain ⟨c, hc⟩ := hΨ_fin {(termOfS v q).equal t2 |>.not, (termOfS v (q + 1 / 2)).equal t2 |>.not,
                      (relAFormA (termOfS v q) t2).not, (relAFormA (termOfS v (q + 1 / 2)) t2).not} (by
                        intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                          𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                    rcases relA_four_way (vshift q v.1) (vOf c true) with h | h | h | h
                    · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                    · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, htermOfS _ _ c, ht2 c] at this; exact this (congrArg Sum.inl h.symm)
                    · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
                    · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, htermOfS _ _ c, ht2 c, realize_relAFormula] at this; exact this h
                  exact lt_asymm hlt (hXl₂ v.1.2 (Or.inl ⟨v, q + 1 / 2, rfl, hr_eq, hmX⟩))
                · intro hm
                  have hmY : relAFormA (termOfS v (q + 1 / 2 + 1 / 2)) t2 ∈ Ψ := by
                    refine hΨ_cl {relAFormA (termOfS v q) t2} _ (by simp [hm]) (fun c hc => ?_)
                    have h := hc _ (𝒢                         _)
                    rwa [relAFormA_realize, hshift_back c, ← relAFormA_realize]
                  exact hl₂Y v.1.2 (Or.inl ⟨v, q + 1 / 2, rfl, hr_eq, hmY⟩)
              · by_cases hlt : d < 1 / 2
                · have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
                  exact ⟨fun _ => hloc_res.1 ⟨hpos, hlt⟩, fun _ => Or.inl ⟨hpos, hlt⟩⟩
                · have hgt : 1 / 2 < d := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hh)
                  have hnot := hloc_res.2.1 ⟨hgt, hd1⟩
                  constructor
                  · intro hr; exfalso; rcases hr with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                  · intro hm; exfalso
                    obtain ⟨c, hc⟩ := hΨ_fin {relAFormA (termOfS v q) t2, (relAFormA (termOfS v q) t2).not} (by
                      intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                        𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
                    exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
          · -- eq with u₀ (always false)
            intro q
            constructor
            · intro heq
              exfalso
              have hr_eq : cadd r₁ (cOfRat q) = r₂ := congrArg Prod.fst heq
              have hl_eq : l₁ = l₂ := congrArg Prod.snd heq
              have hne1 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q, h⟩)
              have hne2 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q + 1 / 2, h⟩)
              have hor : relAFormA (uTermA (UFunc.shift q) t1) t2 ∈ Ψ ∨
                  relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ := by
                by_contra hn; push Not at hn
                have hn1 := (hΨ_comp _).resolve_left hn.1
                have hn2 := (hΨ_comp _).resolve_left hn.2
                obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q) t1).equal t2 |>.not,
                  (uTermA (UFunc.shift (q + 1 / 2)) t1).equal t2 |>.not,
                  (relAFormA (uTermA (UFunc.shift q) t1) t2).not,
                  (relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2).not} (by
                    intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                      𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                rcases relA_four_way (vshift q (vOf c false)) (vOf c true) with h | h | h | h
                · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
                · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
              rcases hor with h | h
              · exact ne_of_lt (hXl₂ l₁ (Or.inr ⟨rfl, q, hr_eq, h⟩)) hl_eq
              · exact ne_of_gt (hl₂Y l₁ (Or.inr ⟨rfl, q, hr_eq, h⟩)) hl_eq
            · intro hm; exact absurd ⟨q, hm⟩ heq12_ex
          · -- relA with u₀
            intro q
            have hloc_res := hloc_pair_rel q
            set d := (csub r₂ (cadd r₁ (cOfRat q))).1
            have hd0 : 0 ≤ d := (csub _ _).2.1
            have hd1 : d < 1 := (csub _ _).2.2
            by_cases h0 : d = 0
            · have hr_eq : cadd r₁ (cOfRat q) = r₂ := ((csub_eq_zero_iff r₂ _).mp h0).symm
              have hlhs : relA (vshift q u₀) (r₂, l₂) ↔ l₁ < l₂ := by
                simp only [relA, vshift, u₀, hr_eq, csub_self, show cZero.1 = 0 from rfl]
                constructor
                · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩); linarith; exact h; norm_num at h
                · intro h; exact Or.inr (Or.inl ⟨trivial, h⟩)
              rw [hlhs]
              constructor
              · intro hlt; by_contra hnot
                have hne1 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q, h⟩)
                have hne2 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q + 1 / 2, h⟩)
                have hn1 := (hΨ_comp _).resolve_left hnot
                have hmY : relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ := by
                  by_contra hnot2; have hn2 := (hΨ_comp _).resolve_left hnot2
                  obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q) t1).equal t2 |>.not,
                    (uTermA (UFunc.shift (q + 1 / 2)) t1).equal t2 |>.not,
                    (relAFormA (uTermA (UFunc.shift q) t1) t2).not,
                    (relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2).not} (by
                      intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                        𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                  rcases relA_four_way (vshift q (vOf c false)) (vOf c true) with h | h | h | h
                  · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                  · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                  · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
                  · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
                exact lt_asymm hlt (hl₂Y l₁ (Or.inr ⟨rfl, q, hr_eq, hmY⟩))
              · intro hm; exact hXl₂ l₁ (Or.inr ⟨rfl, q, hr_eq, hm⟩)
            · by_cases hh : d = 1 / 2
              · have hr_eq : cadd r₁ (cOfRat (q + 1 / 2)) = r₂ := by
                  have h1 : csub r₂ (cadd r₁ (cOfRat q)) = cOfRat (1 / 2 : ℚ) := Subtype.ext (hh.trans cOfRat_half.symm)
                  have h2 : cadd (cadd r₁ (cOfRat q)) (cOfRat (1 / 2 : ℚ)) = r₂ := by rw [← h1, cadd_csub]
                  rwa [cadd_assoc, cadd_cOfRat] at h2
                have hlhs : relA (vshift q u₀) (r₂, l₂) ↔ l₂ < l₁ := by
                  simp only [relA, vshift, u₀, show (csub r₂ (cadd r₁ (cOfRat q))).1 = 1 / 2 from hh]
                  constructor
                  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩); linarith; norm_num at h; exact h
                  · intro h; exact Or.inr (Or.inr ⟨trivial, h⟩)
                rw [hlhs]
                have hshift_back : ∀ (c : UCarrier), (uTermA (UFunc.shift (q + 1 / 2 + 1 / 2)) t1).realize (fun _ : Fin 1 => c) =
                    (uTermA (UFunc.shift q) t1).realize (fun _ : Fin 1 => c) := by
                  intro c; simp only [uTermA_realize, ht1 c, Structure.funMap]; congr 1; apply Prod.ext
                  · change cadd _ (cOfRat (q + 1 / 2 + 1 / 2)) = cadd _ (cOfRat q)
                    have h1 : cOfRat (q + 1 / 2 + 1 / 2) = cOfRat q := by
                      apply Subtype.ext; simp only [cOfRat, cOfReal]
                      have : ((q + 1 / 2 + 1 / 2 : ℚ) : ℝ) = (q : ℝ) + (1 : ℤ) := by push_cast; ring
                      rw [this, 𝒻                    ]
                    rw [h1]
                  · rfl
                constructor
                · intro hlt; by_contra hnot
                  have hne1 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q, h⟩)
                  have hne2 := (hΨ_comp _).resolve_left (fun h => heq12_ex ⟨q + 1 / 2, h⟩)
                  have hn1 := (hΨ_comp _).resolve_left hnot
                  have hmX : relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2 ∈ Ψ := by
                    by_contra hnot2; have hn2 := (hΨ_comp _).resolve_left hnot2
                    obtain ⟨c, hc⟩ := hΨ_fin {(uTermA (UFunc.shift q) t1).equal t2 |>.not,
                      (uTermA (UFunc.shift (q + 1 / 2)) t1).equal t2 |>.not,
                      (relAFormA (uTermA (UFunc.shift q) t1) t2).not,
                      (relAFormA (uTermA (UFunc.shift (q + 1 / 2)) t1) t2).not} (by
                        intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                          𝒦                    ] at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> assumption)
                    rcases relA_four_way (vshift q (vOf c false)) (vOf c true) with h | h | h | h
                    · have := hc _ (𝒞                      _ _); simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                    · have := hc _ (𝒜                        (𝒞                      _ _)); rw [vshift_vshift] at h; simp only [Formula.realize_not, Formula.realize_equal, uTermA_realize, ht1 c, ht2 c, Structure.funMap] at this; exact this (congrArg Sum.inl h.symm)
                    · have := hc _ (𝒜                        (𝒜                        (𝒞                      _ _))); simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
                    · have := hc _ (𝒜                        (𝒜                        (𝒜                        (𝒢                         _)))); rw [vshift_vshift] at h; simp only [Formula.realize_not, relAFormA_realize, uTermA_realize, ht1 c, ht2 c, Structure.funMap, realize_relAFormula] at this; exact this h
                  exact lt_asymm hlt (hXl₂ l₁ (Or.inr ⟨rfl, q + 1 / 2, hr_eq, hmX⟩))
                · intro hm
                  have hmY : relAFormA (uTermA (UFunc.shift (q + 1 / 2 + 1 / 2)) t1) t2 ∈ Ψ := by
                    refine hΨ_cl {relAFormA (uTermA (UFunc.shift q) t1) t2} _ (by simp [hm]) (fun c hc => ?_)
                    have h := hc _ (𝒢                         _)
                    rwa [relAFormA_realize, hshift_back c, ← relAFormA_realize]
                  exact hl₂Y l₁ (Or.inr ⟨rfl, q + 1 / 2, hr_eq, hmY⟩)
              · by_cases hlt : d < 1 / 2
                · have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
                  exact ⟨fun _ => hloc_res.1 ⟨hpos, hlt⟩, fun _ => Or.inl ⟨hpos, hlt⟩⟩
                · have hgt : 1 / 2 < d := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hh)
                  have hnot := hloc_res.2.1 ⟨hgt, hd1⟩
                  constructor
                  · intro hr; exfalso; simp only [relA, vshift, u₀] at hr; rcases hr with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                  · intro hm; exfalso
                    obtain ⟨c, hc⟩ := hΨ_fin {relAFormA (uTermA (UFunc.shift q) t1) t2,
                      (relAFormA (uTermA (UFunc.shift q) t1) t2).not} (by
                      intro φ hφ; simp only [𝒪                , 𝒩                   , 𝒥                 ,
                        𝒦                    ] at hφ; rcases hφ with rfl | rfl <;> assumption)
                    exact (hc _ (𝒜                        (𝒢                         _))) (hc _ (𝒞                      _ _))
    obtain ⟨l₂, heq2, hrel2, heq12, hrel12⟩ := hex_l2
    have hrel0 : relA u₀ (r₂, l₂) := by
      have h0 := (hrel12 0).mpr (by
        refine hΨ_cl {relAFormA t1 t2} _ (by simp [hrel_t1_t2]) (fun c hc => ?_)
        have h := hc _ (𝒢                         _)
        rw [relAFormA_realize, uTermA_realize, ht1 c, ht2 c, funMap_shift_inl, vshift_zero]
        rwa [relAFormA_realize, ht1 c, ht2 c] at h)
      rwa [vshift_zero] at h0
    exact ⟨Sum.inr ⟨(u₀, (r₂, l₂)), hrel0⟩,
      fun φ hφ => htransfer_edge u₀ (r₂, l₂) hrel0 heq1 hrel1 heq2 hrel2 heq12 hrel12 φ (hΦΨ hφ)⟩

/-- UCarrier is κ-saturated over any parameter set A with #A < κ. -/
lemma isKappaSaturated_UCarrier : IsKappaSaturated ULang UCarrier kappa := by
  intro A hA Φ hΦ
  let a0 : UCarrier := Sum.inl (cZero, lstarDefault)
  let A' : Set UCarrier := insert a0 A
  have hA' : #A' < kappa := by
    have hle : #A' ≤ #({a0} : Set UCarrier) + #A := by
      rw [show A' = ({a0} : Set UCarrier) ∪ A from rfl]
      exact Cardinal.mk_union_le _ _
    have h1 : #({a0} : Set UCarrier) < kappa := by
      rw [Cardinal.mk_singleton]
      exact lt_trans Cardinal.one_lt_aleph0 aleph0_lt_kappa
    exact lt_of_le_of_lt hle (Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_kappa) h1 hA)
  have hA'ne : A'.Nonempty := ⟨a0, 𝒶              a0 A⟩
  let incl : A → A' := fun a => ⟨a.1, Set.mem_insert_of_mem a0 a.2⟩
  let hL : ULang[[A]] →ᴸ ULang[[A']] := LHom.sumMap (LHom.id ULang) (LHom.constantsOnMap incl)
  have hExp : hL.IsExpansionOn UCarrier := by
    refine ⟨?_, ?_⟩
    · intro n f x
      cases f with
      | inl g => rfl
      | inr c =>
        cases n with
        | zero => rfl
        | succ m => exact PEmpty.elim c
    · intro n r x
      cases r with
      | inl g => exact PEmpty.elim g
      | inr g => exact Empty.elim g
  let Φ' : Set (ULang[[A']].Formula (Fin 1)) := hL.onFormula '' Φ
  have hΦ' : ∀ (Δ' : Finset (ULang[[A']].Formula (Fin 1))), (Δ' : Set _) ⊆ Φ' →
      ∃ c : UCarrier, ∀ φ' ∈ Δ', φ'.Realize (fun _ : Fin 1 => c) := by
    classical
    intro Δ' hΔ'
    let pick (φ' : ULang[[A']].Formula (Fin 1)) : ULang[[A]].Formula (Fin 1) :=
      if h : φ' ∈ Φ' then h.choose else ⊥
    let Δ : Finset (ULang[[A]].Formula (Fin 1)) := Δ'.image pick
    have hΔ : (Δ : Set _) ⊆ Φ := by
      intro φ hφ
      rcases 𝒯.mp                hφ with ⟨φ', hφ'Δ, rfl⟩
      have hm : φ' ∈ Φ' := hΔ' hφ'Δ
      simp only [pick, dif_pos hm]
      exact hm.choose_spec.1
    obtain ⟨c, hc⟩ := hΦ Δ hΔ
    refine ⟨c, fun φ' hφ'Δ => ?_⟩
    have hm : φ' ∈ Φ' := hΔ' hφ'Δ
    have hpick_mem : pick φ' ∈ Δ := 𝒯.mpr                ⟨φ', hφ'Δ, rfl⟩
    have hreal := hc (pick φ') hpick_mem
    simp only [pick, dif_pos hm] at hreal
    rw [← hm.choose_spec.2]
    exact (LHom.realize_onFormula hL hm.choose).mpr hreal
  obtain ⟨c, hc⟩ := isKappaSaturated_UCarrier_nonempty A' hA' hA'ne Φ' hΦ'
  exact ⟨c, fun φ hφ => (LHom.realize_onFormula hL φ).mp (hc (hL.onFormula φ) ⟨φ, hφ, rfl⟩)⟩

/-- UCarrier is a κ-monster model of ULang. -/
lemma isMonsterModel_UCarrier : IsMonsterModel ULang UCarrier kappa where
  nonempty := ⟨Sum.inl (cZero, lstarDefault)⟩
  regular := kappa_isRegular
  card_lt := ULang_card_lt_kappa
  saturated := isKappaSaturated_UCarrier
  stronglyHomogeneous := isStronglyKappaHomogeneous_UCarrier

end OMA_mo_486766_Proof

/-- Disproof of MathOverflow 486766: there exists a monster model whose quantifier-free
formulas are all stable, yet Autf ≠ AutAclEq. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486766.main) := by
  intro hmain
  have heq := hmain OMA_mo_486766_Proof.ULang OMA_mo_486766_Proof.UCarrier
    OMA_mo_486766_Proof.kappa
    OMA_mo_486766_Proof.isMonsterModel_UCarrier
    OMA_mo_486766_Proof.isQFStable_UCarrier
  have hmem : OMA_mo_486766_Proof.rotAut (1 / 2) ∈
      OMA.S_mo_486766.AutAclEq OMA_mo_486766_Proof.ULang OMA_mo_486766_Proof.UCarrier :=
    OMA_mo_486766_Proof.rotAut_mem_AutAclEq (1 / 2)
  rw [← heq] at hmem
  exact OMA_mo_486766_Proof.rotAut_half_not_mem_Autf hmem
