import OMAStatements.S_mo_343904

namespace OMA.P_mo_343904

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open OMA.S_mo_343904

private abbrev GCat : Type := SingleObj (Multiplicative (ZMod 2))

private abbrev BZ2 : SSet.{0} := nerve GCat

private noncomputable def baseSimp : (Δ[0] : SSet.{0}) ⟶ BZ2 :=
  SSet.const (nerveEquiv.symm (SingleObj.star _))

private noncomputable def cospanDiag : WalkingCospan ⥤ SSet.{0} :=
  cospan baseSimp baseSimp

private lemma kan_delta0 : SSet.KanComplex (Δ[0] : SSet.{0}) := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, fun j hj => ?_⟩
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private def functorOfPot {m : ℕ} (v : Fin (m + 1) → Multiplicative (ZMod 2)) :
    ComposableArrows GCat m where
  obj _ := SingleObj.star _
  map {a b} _ := (v b * (v a)⁻¹ : Multiplicative (ZMod 2))
  map_id a := by
    change v a * (v a)⁻¹ = (1 : Multiplicative (ZMod 2))
    exact mul_inv_cancel (v a)
  map_comp {a b c} _ _ := by
    change v c * (v a)⁻¹ = (v c * (v b)⁻¹) * (v b * (v a)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

private abbrev gVal {x y : GCat} (f : x ⟶ y) : Multiplicative (ZMod 2) := f

private lemma arrow_eq_pot {m : ℕ} (F : ComposableArrows GCat m) {a b : Fin (m + 1)}
    (hab : a ≤ b) :
    gVal (F.map (homOfLE hab)) =
      gVal (F.map (homOfLE (Fin.zero_le b))) *
        (gVal (F.map (homOfLE (Fin.zero_le a))))⁻¹ := by
  have hcomp : F.map (homOfLE (Fin.zero_le a)) ≫ F.map (homOfLE hab) =
      F.map (homOfLE (Fin.zero_le b)) := by
    rw [← F.map_comp]
    rfl
  rw [SingleObj.comp_as_mul] at hcomp
  rw [← hcomp]
  change gVal (F.map (homOfLE hab)) =
    (gVal (F.map (homOfLE hab)) * gVal (F.map (homOfLE (Fin.zero_le a)))) *
      (gVal (F.map (homOfLE (Fin.zero_le a))))⁻¹
  rw [mul_inv_cancel_right]

private def arrowBetween {m : ℕ} (F : ComposableArrows GCat m) (x y : Fin (m + 1)) :
    Multiplicative (ZMod 2) :=
  if hxy : x ≤ y then gVal (F.map (homOfLE hxy))
  else (gVal (F.map (homOfLE (le_of_not_ge hxy))))⁻¹

private lemma arrowBetween_mul {m : ℕ} (F : ComposableArrows GCat m) (r x y : Fin (m + 1))
    (hxy : x ≤ y) :
    gVal (F.map (homOfLE hxy)) =
      arrowBetween F r y * (arrowBetween F r x)⁻¹ := by
  have hpot : ∀ z : Fin (m + 1), arrowBetween F r z =
      gVal (F.map (homOfLE (Fin.zero_le z))) *
        (gVal (F.map (homOfLE (Fin.zero_le r))))⁻¹ := by
    intro z
    by_cases hrz : r ≤ z
    · simp only [arrowBetween, dif_pos hrz]
      exact arrow_eq_pot F hrz
    · simp only [arrowBetween, dif_neg hrz]
      have hzr : z ≤ r := le_of_not_ge hrz
      rw [arrow_eq_pot F hzr, mul_inv, inv_inv, mul_comm]
  rw [hpot y, hpot x, arrow_eq_pot F hxy]
  simp [mul_assoc, mul_left_comm, mul_comm]

private lemma arrowBetween_δ {m : ℕ} (F : ComposableArrows GCat (m + 1))
    (d : Fin (m + 2)) (c₁ c₂ : Fin (m + 1)) :
    arrowBetween (BZ2.δ d F) c₁ c₂ =
      arrowBetween F (d.succAbove c₁) (d.succAbove c₂) := by
  have hmono : c₁ ≤ c₂ ↔ d.succAbove c₁ ≤ d.succAbove c₂ := Fin.succAbove_le_succAbove_iff.symm
  by_cases h : c₁ ≤ c₂
  · have h' : d.succAbove c₁ ≤ d.succAbove c₂ := hmono.mp h
    simp only [arrowBetween, dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ d.succAbove c₁ ≤ d.succAbove c₂ := fun hh => h (hmono.mpr hh)
    simp only [arrowBetween, dif_neg h, dif_neg h']
    rfl

private lemma succAbove_inj_exists {n : ℕ} {j : Fin (n + 2)} {x : Fin (n + 2)}
    (hx : x ≠ j) : ∃ a : Fin (n + 1), j.succAbove a = x := by
  by_contra h
  push Not at h
  have hcard : (Finset.univ.image j.succAbove).card = n + 1 := by
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, Finset.card_fin]
  have hsub : Finset.univ.image j.succAbove ⊆ Finset.univ.erase j ∩ Finset.univ.erase x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne j a, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨fun heq => h a heq, Finset.mem_univ _⟩⟩
  have hcard2 := Finset.card_le_card hsub
  have hinter : (Finset.univ.erase j ∩ Finset.univ.erase x).card ≤ n := by
    have hsub2 : Finset.univ.erase j ∩ Finset.univ.erase x ⊆ (Finset.univ.erase j).erase x := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1.1, Finset.mem_univ _⟩⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hle
    exact hle
  omega

private lemma succAbove_pred_comm {n : ℕ} {p q : Fin (n + 2)} (hpq : p < q)
    (c : Fin n) :
    p.succAbove ((q.pred (Fin.ne_zero_of_lt hpq)).succAbove c) =
      q.succAbove ((p.castPred (Fin.ne_last_of_lt hpq)).succAbove c) := by
  ext
  have hpqv : p.val < q.val := Fin.lt_def.mp hpq
  have hqv : (q.pred (Fin.ne_zero_of_lt hpq)).val = q.val - 1 := rfl
  have hpv' : (p.castPred (Fin.ne_last_of_lt hpq)).val = p.val := rfl
  rcases lt_or_ge c.castSucc (q.pred (Fin.ne_zero_of_lt hpq)) with h1 | h1 <;>
    rcases lt_or_ge c.castSucc (p.castPred (Fin.ne_last_of_lt hpq)) with h2 | h2
  · simp only [Fin.succAbove, h1, h2, ↓reduceIte]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hqv, hpv'] at * <;>
      omega
  · simp only [Fin.succAbove, h1, not_lt.mpr h2, ↓reduceIte]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, hqv, hpv'] at * <;>
      omega
  · simp only [Fin.succAbove, not_lt.mpr h1, h2, ↓reduceIte]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, hqv, hpv'] at * <;>
      omega
  · simp only [Fin.succAbove, not_lt.mpr h1, not_lt.mpr h2, ↓reduceIte]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, hqv, hpv'] at * <;>
      omega

private lemma kan_bz2 : SSet.KanComplex BZ2 := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨SSet.yonedaEquiv.symm (functorOfPot fun _ => 1), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl
  | succ m =>
    have hpick : ∀ k : Fin (m + 3), k ≠ i → ∃ j : Fin (m + 3), j ≠ i ∧ j ≠ k := by
      intro k hki
      have hcard : ({i, k} : Finset (Fin (m + 3))).card ≤ 2 := Finset.card_le_two
      have hlt : ({i, k} : Finset (Fin (m + 3))).card <
          (Finset.univ : Finset (Fin (m + 3))).card := by
        rw [Finset.card_fin]
        omega
      obtain ⟨j, _, hjmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjmem
      exact ⟨j, hjmem.1, hjmem.2⟩
    let jOf : Fin (m + 3) → Fin (m + 3) := fun k =>
      if hk : k = i then if i = 0 then 1 else 0 else (hpick k hk).choose
    have hjOf_ne_i : ∀ k, jOf k ≠ i := by
      intro k
      by_cases hk : k = i
      · simp only [jOf, dif_pos hk]
        split_ifs with hi0
        · subst hi0
          intro h
          have hv := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at hv
        · exact Ne.symm hi0
      · simp only [jOf, dif_neg hk]
        exact (hpick k hk).choose_spec.1
    have hjOf_ne_self : ∀ k, k ≠ i → jOf k ≠ k := by
      intro k hk
      simp only [jOf, dif_neg hk]
      exact (hpick k hk).choose_spec.2
    let v : Fin (m + 3) → Multiplicative (ZMod 2) := fun k =>
      if hk : k = i then 1
      else
        let j := jOf k
        let F := SSet.yonedaEquiv (f j (hjOf_ne_i k))
        let a := (succAbove_inj_exists (Ne.symm (hjOf_ne_i k))).choose
        let b := (succAbove_inj_exists (Ne.symm (hjOf_ne_self k hk))).choose
        arrowBetween F a b
    refine ⟨SSet.yonedaEquiv.symm (functorOfPot v), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    have hd := SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := BZ2) (n := m + 1) (functorOfPot v) j
    rw [hd, Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun ⟨a, ha⟩ ⟨b, hb⟩ fhom => by
      have hab : (⟨a, ha⟩ : Fin (m + 2)) ≤ ⟨b, hb⟩ := leOfHom fhom
      have hfl : fhom = homOfLE hab := Subsingleton.elim _ _
      subst hfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change v (j.succAbove ⟨b, hb⟩) * (v (j.succAbove ⟨a, ha⟩))⁻¹ =
        gVal ((SSet.yonedaEquiv (f j hj)).map (homOfLE hab))
      let xa : Fin (m + 3) := j.succAbove ⟨a, ha⟩
      let xb : Fin (m + 3) := j.succAbove ⟨b, hb⟩
      let i₀ : Fin (m + 2) := (succAbove_inj_exists hj.symm).choose
      have hi₀ : j.succAbove i₀ = i := (succAbove_inj_exists hj.symm).choose_spec
      have hagree : ∀ (z : Fin (m + 3)) (az : Fin (m + 2)) (haz : j.succAbove az = z),
          arrowBetween (SSet.yonedaEquiv (f j hj)) i₀ az = v z := by
        intro z az haz
        by_cases hz : z = i
        · subst hz
          have hazi : az = i₀ := Fin.succAbove_right_injective (haz.trans hi₀.symm)
          subst hazi
          simp only [v, dif_pos rfl, arrowBetween, dif_pos (le_refl i₀)]
          exact (congrArg gVal ((SSet.yonedaEquiv (f j hj)).map_id i₀)).trans rfl
        · simp only [v, dif_neg hz]
          let k := jOf z
          have hk_i : k ≠ i := hjOf_ne_i z
          have hk_z : k ≠ z := hjOf_ne_self z hz
          let F_j := SSet.yonedaEquiv (f j hj)
          let F_k := SSet.yonedaEquiv (f k hk_i)
          let ai : Fin (m + 2) := (succAbove_inj_exists hk_i.symm).choose
          let azk : Fin (m + 2) := (succAbove_inj_exists hk_z.symm).choose
          have hai : k.succAbove ai = i := (succAbove_inj_exists hk_i.symm).choose_spec
          have hazk : k.succAbove azk = z := (succAbove_inj_exists hk_z.symm).choose_spec
          change arrowBetween F_j i₀ az = arrowBetween F_k ai azk
          by_cases hjk : j = k
          · subst hjk
            have heqi : i₀ = ai := Fin.succAbove_right_injective (hi₀.trans hai.symm)
            have heqz : az = azk := Fin.succAbove_right_injective (haz.trans hazk.symm)
            dsimp only [F_j, F_k]
            rw [heqi, heqz]
          · have hface : ∀ (p q : Fin (m + 3)) (hp : p ≠ i) (hq : q ≠ i) (hpq : p < q)
                (u₁ u₂ w₁ w₂ : Fin (m + 2))
                (hu : p.succAbove u₁ = q.succAbove w₁) (hv : p.succAbove u₂ = q.succAbove w₂),
                arrowBetween (SSet.yonedaEquiv (f p hp)) u₁ u₂ =
                  arrowBetween (SSet.yonedaEquiv (f q hq)) w₁ w₂ := by
              intro p q hp hq hpq u₁ u₂ w₁ w₂ hu hv
              let q' : Fin (m + 2) := q.pred (Fin.ne_zero_of_lt hpq)
              let p' : Fin (m + 2) := p.castPred (Fin.ne_last_of_lt hpq)
              have hpq' : p.succAbove q' = q := by
                ext
                have hqv : q'.val = q.val - 1 := rfl
                have hpqv : p.val < q.val := hpq
                simp only [Fin.succAbove]
                split_ifs with h
                · simp only [Fin.lt_def, Fin.val_castSucc] at h
                  omega
                · simp only [Fin.val_succ]
                  omega
              have hu1 : u₁ ≠ q' := fun h =>
                Fin.succAbove_ne q w₁ (by rw [← hu, h, hpq'])
              have hu2 : u₂ ≠ q' := fun h =>
                Fin.succAbove_ne q w₂ (by rw [← hv, h, hpq'])
              obtain ⟨c₁, hc₁⟩ := succAbove_inj_exists hu1
              obtain ⟨c₂, hc₂⟩ := succAbove_inj_exists hu2
              have hcomm : ∀ c : Fin (m + 1),
                  p.succAbove (q'.succAbove c) = q.succAbove (p'.succAbove c) :=
                succAbove_pred_comm hpq
              have hw1 : p'.succAbove c₁ = w₁ :=
                Fin.succAbove_right_injective (by rw [← hcomm, hc₁, hu])
              have hw2 : p'.succAbove c₂ = w₂ :=
                Fin.succAbove_right_injective (by rw [← hcomm, hc₂, hv])
              have hcompat := congr_arg SSet.yonedaEquiv (hf.δ_pred_comp p q hp hq hpq)
              change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ q') ≫ f p hp) =
                  SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ p') ≫ f q hq) at hcompat
              rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at hcompat
              calc arrowBetween (SSet.yonedaEquiv (f p hp)) u₁ u₂
                  = arrowBetween (BZ2.δ q' (SSet.yonedaEquiv (f p hp))) c₁ c₂ := by
                      rw [arrowBetween_δ (m := m) (SSet.yonedaEquiv (f p hp)) q' c₁ c₂, hc₁, hc₂]
                _ = arrowBetween (BZ2.δ p' (SSet.yonedaEquiv (f q hq))) c₁ c₂ := by
                      change arrowBetween (BZ2.map (SimplexCategory.δ q').op
                        (SSet.yonedaEquiv (f p hp))) c₁ c₂ = _
                      rw [hcompat]
                      rfl
                _ = arrowBetween (SSet.yonedaEquiv (f q hq)) w₁ w₂ := by
                      rw [arrowBetween_δ (m := m) (SSet.yonedaEquiv (f q hq)) p' c₁ c₂, hw1, hw2]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · exact hface j k hj hk_i hlt i₀ az ai azk (hi₀.trans hai.symm) (haz.trans hazk.symm)
            · exact (hface k j hk_i hj hgt ai azk i₀ az
                (hai.trans hi₀.symm) (hazk.trans haz.symm)).symm
      rw [arrowBetween_mul (SSet.yonedaEquiv (f j hj)) i₀ ⟨a, ha⟩ ⟨b, hb⟩ hab]
      rw [hagree xb ⟨b, hb⟩ rfl, hagree xa ⟨a, ha⟩ rfl])

private lemma cospan_kan : ∀ j : WalkingCospan, SSet.KanComplex (cospanDiag.obj j) :=
  fun j => match (j : Option WalkingPair) with
  | Option.some WalkingPair.left => kan_delta0
  | Option.some WalkingPair.right => kan_delta0
  | Option.none => kan_bz2

private lemma subsingleton_piZero_delta0 : Subsingleton (SSet.π₀ (Δ[0] : SSet.{0})) := by
  refine ⟨fun x y => ?_⟩
  induction x using SSet.π₀.rec with
  | mk a =>
    induction y using SSet.π₀.rec with
    | mk b =>
      congr 1
      exact SSet.stdSimplex.objEquiv.injective
        (by ext i; fin_cases i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))

private lemma subsingleton_limit_cospan :
    Subsingleton (limit (cospanDiag ⋙ SSet.π₀Functor)) := by
  refine ⟨fun a b => ?_⟩
  let f : PUnit ⟶ limit (cospanDiag ⋙ SSet.π₀Functor) := TypeCat.ofHom fun _ => a
  let g : PUnit ⟶ limit (cospanDiag ⋙ SSet.π₀Functor) := TypeCat.ofHom fun _ => b
  have h : f = g := by
    apply limit.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro _
    rcases j with _ | p
    · have wL := ConcreteCategory.congr_hom (limit.w (cospanDiag ⋙ SSet.π₀Functor)
        WalkingCospan.Hom.inl) a
      have wR := ConcreteCategory.congr_hom (limit.w (cospanDiag ⋙ SSet.π₀Functor)
        WalkingCospan.Hom.inl) b
      simp only [ConcreteCategory.comp_apply] at wL wR
      change (limit.π (cospanDiag ⋙ SSet.π₀Functor) WalkingCospan.one) a =
        (limit.π (cospanDiag ⋙ SSet.π₀Functor) WalkingCospan.one) b
      rw [← wL, ← wR]
      congr 1
      exact @Subsingleton.elim _ subsingleton_piZero_delta0 _ _
    · cases p
      · exact @Subsingleton.elim _ subsingleton_piZero_delta0 _ _
      · exact @Subsingleton.elim _ subsingleton_piZero_delta0 _ _
  exact ConcreteCategory.congr_hom h PUnit.unit

private def edgeVal (e : BZ2 _⦋1⦌) : Multiplicative (ZMod 2) :=
  e.map' 0 1 (by decide)

private lemma bz2_face_mul (σ : BZ2 _⦋2⦌) :
    edgeVal (BZ2.δ 1 σ) = edgeVal (BZ2.δ 0 σ) * edgeVal (BZ2.δ 2 σ) := by
  have h := σ.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  have hcomp : homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2) =
      homOfLE (by decide : (0 : Fin 3) ≤ 2) := rfl
  have hm : gVal (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
      σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) =
      gVal (σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) *
        gVal (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := rfl
  rw [hcomp] at h
  have hd1 : edgeVal (BZ2.δ 1 σ) = gVal (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))) := rfl
  have hd0 : edgeVal (BZ2.δ 0 σ) = gVal (σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) := rfl
  have hd2 : edgeVal (BZ2.δ 2 σ) = gVal (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := rfl
  rw [hd1, hd0, hd2]
  exact (congrArg gVal h).trans hm

private noncomputable def eL : (nerve (Over WalkingCospan.one)) _⦋1⦌ :=
  ComposableArrows.mk₁ (Over.homMk (U := Over.mk WalkingCospan.Hom.inl)
    (V := Over.mk (𝟙 WalkingCospan.one)) WalkingCospan.Hom.inl)

private noncomputable def eR : (nerve (Over WalkingCospan.one)) _⦋1⦌ :=
  ComposableArrows.mk₁ (Over.homMk (U := Over.mk WalkingCospan.Hom.inr)
    (V := Over.mk (𝟙 WalkingCospan.one)) WalkingCospan.Hom.inr)

private noncomputable def c01 : (Δ[0] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

private noncomputable def invHolim (α : (holim cospanDiag) _⦋0⦌) : Multiplicative (ZMod 2) :=
  edgeVal (((α.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eL, c01⟩) *
    (edgeVal (((α.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eR, c01⟩))⁻¹

private lemma edgeVal_const_baseSimp (x : (Δ[0] : SSet.{0}) _⦋1⦌) :
    edgeVal ((baseSimp.app (op ⦋1⦌)) x) = 1 := by
  rfl

private lemma over_one_hom_eq {U V : Over WalkingCospan.one} (f g : U ⟶ V) : f = g := by
  apply Over.OverMorphism.ext
  have h : ∀ {a b : WalkingCospan} (x y : a ⟶ b), x = y := fun {a b} x y => by
    change WidePullbackShape.Hom a b at x y
    cases x <;> cases y <;> rfl
  exact h f.left g.left

private noncomputable def d001 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩)

private noncomputable def d011 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩)

private lemma d001_δ1_eq :
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 1).op d001 =
      (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 1).op d011 :=
  SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> decide)

private lemma d001_δ2_eq :
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 2).op d001 =
      (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1)).app (op ⦋1⦌) c01 :=
  SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> decide)

private lemma d001_δ0_eq :
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 0).op d001 =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> decide)

private lemma d011_δ0_eq :
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 0).op d011 =
      (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0)).app (op ⦋1⦌) c01 :=
  SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> decide)

private lemma d011_δ2_eq :
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 1) 2).op d011 =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> decide)

private lemma invHolim_sound {α₀ α₁ : (holim cospanDiag) _⦋0⦌}
    (e : (holim cospanDiag).Edge α₀ α₁) :
    invHolim α₀ = invHolim α₁ := by
  let H : holimWeight WalkingCospan ⦋1⦌ ⟶ cospanDiag := e.edge
  have hside : ∀ (j : WalkingCospan)
      (hj : j = WalkingCospan.left ∨ j = WalkingCospan.right)
      (fj : j ⟶ WalkingCospan.one),
      let eSide : (nerve (Over WalkingCospan.one)) _⦋1⦌ :=
        ComposableArrows.mk₁ (Over.homMk (U := Over.mk fj)
          (V := Over.mk (𝟙 WalkingCospan.one)) fj)
      edgeVal (((α₁.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩) =
        edgeVal (((H.app WalkingCospan.one).app (op ⦋1⦌))
          ⟨(nerve (Over WalkingCospan.one)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (nerveEquiv.symm (Over.mk (𝟙 WalkingCospan.one))),
           SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) *
        edgeVal (((α₀.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩) := by
    intro j hj fj eSide
    let uSide : (nerve (Over WalkingCospan.one)) _⦋1⦌ :=
      (nerve (Over WalkingCospan.one)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveEquiv.symm (Over.mk fj))
    let uOne : (nerve (Over WalkingCospan.one)) _⦋1⦌ :=
      (nerve (Over WalkingCospan.one)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveEquiv.symm (Over.mk (𝟙 WalkingCospan.one)))
    let p₀₁₁ : (nerve (Over WalkingCospan.one)) _⦋2⦌ :=
      ComposableArrows.mk₂ (Over.homMk (U := Over.mk fj)
        (V := Over.mk (𝟙 WalkingCospan.one)) fj) (𝟙 (Over.mk (𝟙 WalkingCospan.one)))
    let p₀₀₁ : (nerve (Over WalkingCospan.one)) _⦋2⦌ :=
      ComposableArrows.mk₂ (𝟙 (Over.mk fj))
        (Over.homMk (U := Over.mk fj) (V := Over.mk (𝟙 WalkingCospan.one)) fj)
    let d₀₀₁ : (Δ[1] : SSet.{0}) _⦋2⦌ := d001
    let d₀₁₁ : (Δ[1] : SSet.{0}) _⦋2⦌ := d011
    let σ₁ : BZ2 _⦋2⦌ := ((H.app WalkingCospan.one).app (op ⦋2⦌)) ⟨p₀₁₁, d₀₀₁⟩
    let σ₂ : BZ2 _⦋2⦌ := ((H.app WalkingCospan.one).app (op ⦋2⦌)) ⟨p₀₀₁, d₀₁₁⟩
    have h₁ := bz2_face_mul σ₁
    have h₂ := bz2_face_mul σ₂
    have hd1 : BZ2.δ 1 σ₁ = BZ2.δ 1 σ₂ := by
      have hn1 := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 1).op ⟨p₀₁₁, d₀₀₁⟩
      have hn2 := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 1).op ⟨p₀₀₁, d₀₁₁⟩
      change (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 1).op
          (((H.app WalkingCospan.one).app (op ⦋1 + 1⦌)) ⟨p₀₁₁, d₀₀₁⟩) =
        (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 1).op
          (((H.app WalkingCospan.one).app (op ⦋1 + 1⦌)) ⟨p₀₀₁, d₀₁₁⟩)
      rw [← hn1, ← hn2]
      congr 1
      apply Prod.ext
      · refine ComposableArrows.ext ?_ ?_
        · rintro ⟨i, hi⟩; change i < 2 at hi; interval_cases i <;> rfl
        · intro i hi
          change i < 1 at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact over_one_hom_eq _ _
      · exact d001_δ1_eq
    have h1_δ2 : BZ2.δ 2 σ₁ = ((α₀.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩ := by
      have hsrc : (holim cospanDiag).δ 1 H = α₀ := e.src_eq
      rw [← hsrc]
      have hn := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 2).op ⟨p₀₁₁, d₀₀₁⟩
      change (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 2).op
        (((H.app WalkingCospan.one).app (op ⦋1 + 1⦌)) ⟨p₀₁₁, d₀₀₁⟩) = _
      rw [← hn]
      have hrhs : ((((holim cospanDiag).δ 1 H).app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩ =
          ((H.app WalkingCospan.one).app (op ⦋1⦌))
            ⟨eSide, (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1)).app (op ⦋1⦌) c01⟩ := rfl
      change _ = ((((holim cospanDiag).δ 1 H).app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩
      rw [hrhs]
      apply congrArg ((H.app WalkingCospan.one).app (op ⦋1⦌))
      apply Prod.ext
      · refine ComposableArrows.ext ?_ ?_
        · rintro ⟨i, hi⟩; change i < 2 at hi; interval_cases i <;> rfl
        · intro i hi
          change i < 1 at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact over_one_hom_eq _ _
      · exact d001_δ2_eq
    have h1_δ0 : BZ2.δ 0 σ₁ = ((H.app WalkingCospan.one).app (op ⦋1⦌))
        ⟨uOne, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
      have hn := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 0).op ⟨p₀₁₁, d₀₀₁⟩
      change (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 0).op
        (((H.app WalkingCospan.one).app (op ⦋1 + 1⦌)) ⟨p₀₁₁, d₀₀₁⟩) = _
      rw [← hn]
      apply congrArg ((H.app WalkingCospan.one).app (op ⦋1⦌))
      apply Prod.ext
      · refine ComposableArrows.ext ?_ ?_
        · rintro ⟨i, hi⟩
          change i < 2 at hi
          interval_cases i <;> rfl
        · intro i hi
          change i < 1 at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact over_one_hom_eq _ _
      · exact d001_δ0_eq
    have h2_δ0 : BZ2.δ 0 σ₂ = ((α₁.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩ := by
      have htgt : (holim cospanDiag).δ 0 H = α₁ := e.tgt_eq
      rw [← htgt]
      have hn := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 0).op ⟨p₀₀₁, d₀₁₁⟩
      change (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 0).op
        (((H.app WalkingCospan.one).app (op ⦋1 + 1⦌)) ⟨p₀₀₁, d₀₁₁⟩) = _
      rw [← hn]
      have hrhs : ((((holim cospanDiag).δ 0 H).app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩ =
          ((H.app WalkingCospan.one).app (op ⦋1⦌))
            ⟨eSide, (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0)).app (op ⦋1⦌) c01⟩ := rfl
      change _ = ((((holim cospanDiag).δ 0 H).app WalkingCospan.one).app (op ⦋1⦌)) ⟨eSide, c01⟩
      rw [hrhs]
      apply congrArg ((H.app WalkingCospan.one).app (op ⦋1⦌))
      apply Prod.ext
      · refine ComposableArrows.ext ?_ ?_
        · rintro ⟨i, hi⟩
          change i < 2 at hi
          interval_cases i <;> rfl
        · intro i hi
          change i < 1 at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact over_one_hom_eq _ _
      · exact d011_δ0_eq
    have h2_δ2 : edgeVal (BZ2.δ 2 σ₂) = 1 := by
      have hn := NatTrans.naturality_apply (H.app WalkingCospan.one)
        (SimplexCategory.δ (n := 1) 2).op ⟨p₀₀₁, d₀₁₁⟩
      have hδ2 : BZ2.δ 2 σ₂ = ((H.app WalkingCospan.one).app (op ⦋1⦌))
          ⟨uSide, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
        change (cospanDiag.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 2).op
          (((H.app WalkingCospan.one).app (op ⦋2⦌)) ⟨p₀₀₁, d₀₁₁⟩) = _
        rw [← hn]
        congr 1
        apply Prod.ext
        · refine ComposableArrows.ext ?_ ?_
          · rintro ⟨i, hi⟩
            change i < 2 at hi
            interval_cases i <;> rfl
          · intro i hi
            change i < 1 at hi
            have hi0 : i = 0 := by omega
            subst hi0
            rfl
        · exact d011_δ2_eq
      rw [hδ2]
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (H.naturality fj).symm (op ⦋1⦌))
        ⟨(nerve (Over j)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (nerveEquiv.symm (Over.mk (𝟙 j))), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
      simp only [NatTrans.comp_app] at hnat
      have harg : ((holimWeight WalkingCospan ⦋1⦌).map fj).app (op ⦋1⦌)
          ⟨(nerve (Over j)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (nerveEquiv.symm (Over.mk (𝟙 j))), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ =
          ⟨uSide, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
        apply Prod.ext
        · have hn_nerve := NatTrans.naturality_apply (nerveMap (Over.map fj))
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm (Over.mk (𝟙 j)))
          change ((nerveMap (Over.map fj)).app (op ⦋1⦌))
              ((nerve (Over j)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                (nerveEquiv.symm (Over.mk (𝟙 j)))) = uSide
          rw [hn_nerve]
          have h0 : ((nerveMap (Over.map fj)).app (op ⦋0⦌))
              (nerveEquiv.symm (Over.mk (𝟙 j))) = nerveEquiv.symm (Over.mk fj) := by
            change (nerveMap (Over.map fj)).app (op ⦋0⦌)
                (ComposableArrows.mk₀ (Over.mk (𝟙 j))) =
              ComposableArrows.mk₀ (Over.mk fj)
            rw [nerveMap_app_mk₀]
            have hmk : (Over.map fj).obj (Over.mk (𝟙 j)) = Over.mk fj := by
              change Over.mk (𝟙 j ≫ fj) = Over.mk fj
              rw [Category.id_comp]
            rw [hmk]
          dsimp [uSide]
          rw [h0]
        · rfl
      have heq1 : ((H.app WalkingCospan.one).app (op ⦋1⦌))
          ⟨uSide, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ =
          ((cospanDiag.map fj).app (op ⦋1⦌))
            (((H.app j).app (op ⦋1⦌))
              ⟨(nerve (Over j)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                (nerveEquiv.symm (Over.mk (𝟙 j))), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) := by
        rw [← harg]
        exact hnat.symm
      rw [heq1]
      rcases hj with rfl | rfl
      · have hfj : fj = WalkingCospan.Hom.inl := Subsingleton.elim _ _
        subst hfj
        exact edgeVal_const_baseSimp _
      · have hfj : fj = WalkingCospan.Hom.inr := Subsingleton.elim _ _
        subst hfj
        exact edgeVal_const_baseSimp _
    rw [← h2_δ0]
    have hmul2 : edgeVal (BZ2.δ 0 σ₂) = edgeVal (BZ2.δ 1 σ₂) := by
      rw [h₂, h2_δ2, mul_one]
    rw [hmul2, ← hd1, h₁, h1_δ0, h1_δ2]
  have hL := hside WalkingCospan.left (Or.inl rfl) WalkingCospan.Hom.inl
  have hR := hside WalkingCospan.right (Or.inr rfl) WalkingCospan.Hom.inr
  change edgeVal (((α₀.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eL, c01⟩) *
      (edgeVal (((α₀.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eR, c01⟩))⁻¹ =
    edgeVal (((α₁.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eL, c01⟩) *
      (edgeVal (((α₁.app WalkingCospan.one).app (op ⦋1⦌)) ⟨eR, c01⟩))⁻¹
  dsimp only [eL, eR] at hL hR ⊢
  rw [hL, hR]
  have hcancel : ∀ a b c : Multiplicative (ZMod 2), (c * a) * (c * b)⁻¹ = a * b⁻¹ := by
    intro a b c
    rw [mul_inv_rev, mul_comm b⁻¹ c⁻¹, ← mul_assoc, mul_comm c a, mul_inv_cancel_right]
  exact (hcancel _ _ _).symm

private def isWCLeft (x : WalkingCospan) : Bool :=
  match (x : Option WalkingPair) with
  | Option.some WalkingPair.left => true
  | _ => false

private def potOverOne (g : Multiplicative (ZMod 2)) (U : Over WalkingCospan.one) :
    Multiplicative (ZMod 2) :=
  if isWCLeft U.left then g⁻¹ else 1

private def overOneFunctor (g : Multiplicative (ZMod 2)) :
    Over WalkingCospan.one ⥤ GCat where
  obj _ := SingleObj.star _
  map {U V} _ := potOverOne g V * (potOverOne g U)⁻¹
  map_id U := mul_inv_cancel (potOverOne g U)
  map_comp {U V W} _ _ := by
    change potOverOne g W * (potOverOne g U)⁻¹ =
      (potOverOne g W * (potOverOne g V)⁻¹) * (potOverOne g V * (potOverOne g U)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

private noncomputable def projFstOne (g : Multiplicative (ZMod 2)) :
    (holimWeight WalkingCospan ⦋0⦌).obj WalkingCospan.one ⟶ BZ2 where
  app Δ := TypeCat.ofHom fun p => (nerveMap (overOneFunctor g)).app Δ p.1
  naturality Δ₁ Δ₂ f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p, _⟩
    exact ConcreteCategory.congr_hom ((nerveMap (overOneFunctor g)).naturality f) p

private noncomputable def mkHolimPt (g : Multiplicative (ZMod 2)) : (holim cospanDiag) _⦋0⦌ where
  app j :=
    match (j : Option WalkingPair) with
    | Option.some WalkingPair.left => SSet.stdSimplex.isTerminalObj₀.from _
    | Option.some WalkingPair.right => SSet.stdSimplex.isTerminalObj₀.from _
    | Option.none => projFstOne g
  naturality j₁ j₂ f := by
    change WidePullbackShape.Hom j₁ j₂ at f
    cases f with
    | id =>
      change (holimWeight WalkingCospan ⦋0⦌).map (𝟙 j₁) ≫ _ = _ ≫ cospanDiag.map (𝟙 j₁)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    | term x =>
      cases x with
      | left =>
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        rintro ⟨p, q⟩
        dsimp [cospanDiag, projFstOne]
        change ((nerveMap (overOneFunctor g)).app k)
            ((nerveMap (Over.map WalkingCospan.Hom.inl)).app k p) =
          (baseSimp.app k) q
        refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
        · simp only [SingleObj.id_as_one, eqToHom_refl]
          have hobj : ∀ idx : Fin ((unop k).len + 1),
              ((Over.map WalkingCospan.Hom.inl).obj (p.obj idx)).left = WalkingCospan.left := by
            intro idx
            change (p.obj idx).left = WalkingCospan.left
            have hm := (p.obj idx).hom
            rcases hx : (p.obj idx).left with _ | (_ | _)
            · rw [hx] at hm; change WidePullbackShape.Hom _ _ at hm; cases hm
            · rfl
            · rw [hx] at hm; change WidePullbackShape.Hom _ _ at hm; cases hm
          change potOverOne g ((Over.map WalkingCospan.Hom.inl).obj (p.obj ⟨i + 1, by omega⟩)) *
              (potOverOne g ((Over.map WalkingCospan.Hom.inl).obj (p.obj ⟨i, by omega⟩)))⁻¹ =
            (1 : Multiplicative (ZMod 2))
          simp [potOverOne, hobj, isWCLeft]
      | right =>
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        rintro ⟨p, q⟩
        dsimp [cospanDiag, projFstOne]
        change ((nerveMap (overOneFunctor g)).app k)
            ((nerveMap (Over.map WalkingCospan.Hom.inr)).app k p) =
          (baseSimp.app k) q
        refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
        · simp only [SingleObj.id_as_one, eqToHom_refl]
          have hobj : ∀ idx : Fin ((unop k).len + 1),
              ((Over.map WalkingCospan.Hom.inr).obj (p.obj idx)).left = WalkingCospan.right := by
            intro idx
            change (p.obj idx).left = WalkingCospan.right
            have hm := (p.obj idx).hom
            rcases hx : (p.obj idx).left with _ | (_ | _)
            · rw [hx] at hm; change WidePullbackShape.Hom _ _ at hm; cases hm
            · rw [hx] at hm; change WidePullbackShape.Hom _ _ at hm; cases hm
            · rfl
          change potOverOne g ((Over.map WalkingCospan.Hom.inr).obj (p.obj ⟨i + 1, by omega⟩)) *
              (potOverOne g ((Over.map WalkingCospan.Hom.inr).obj (p.obj ⟨i, by omega⟩)))⁻¹ =
            (1 : Multiplicative (ZMod 2))
          simp [potOverOne, hobj, isWCLeft]

private lemma invHolim_mkHolimPt (g : Multiplicative (ZMod 2)) :
    invHolim (mkHolimPt g) = g := by
  dsimp [invHolim, edgeVal, mkHolimPt, projFstOne]
  have hL : edgeVal (((nerveMap (overOneFunctor g)).app (op ⦋1⦌)) eL) = g := by
    change potOverOne g (Over.mk (𝟙 WalkingCospan.one)) *
        (potOverOne g (Over.mk WalkingCospan.Hom.inl))⁻¹ = g
    simp [potOverOne, isWCLeft]
  have hR : edgeVal (((nerveMap (overOneFunctor g)).app (op ⦋1⦌)) eR) = 1 := by
    change potOverOne g (Over.mk (𝟙 WalkingCospan.one)) *
        (potOverOne g (Over.mk WalkingCospan.Hom.inr))⁻¹ = 1
    simp [potOverOne, isWCLeft]
  change edgeVal (((nerveMap (overOneFunctor g)).app (op ⦋1⦌)) eL) *
      (edgeVal (((nerveMap (overOneFunctor g)).app (op ⦋1⦌)) eR))⁻¹ = g
  rw [hL, hR, inv_one, mul_one]

theorem disproof : ¬ (type_of% @OMA.S_mo_343904.main) := by
  intro hmain
  have hbij := hmain WalkingCospan cospanDiag cospan_kan
  let x₀ : SSet.π₀ (holim cospanDiag) := SSet.π₀.mk (mkHolimPt 1)
  let x₁ : SSet.π₀ (holim cospanDiag) := SSet.π₀.mk (mkHolimPt (Multiplicative.ofAdd 1))
  have hsub := subsingleton_limit_cospan
  have heq : x₀ = x₁ := hbij.injective (Subsingleton.elim _ _)
  let fInv : SSet.π₀ (holim cospanDiag) → Multiplicative (ZMod 2) :=
    SSet.π₀.lift invHolim (fun _ _ e => invHolim_sound e)
  have hval := congr_arg fInv heq
  dsimp [fInv, x₀, x₁] at hval
  rw [invHolim_mkHolimPt, invHolim_mkHolimPt] at hval
  exact absurd hval (by decide)

end OMA.P_mo_343904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343904.main) :=
  OMA.P_mo_343904.disproof
