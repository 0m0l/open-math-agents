import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-! Partial proof of the degree-nine case by matching absorption. -/

open Finset
open scoped Classical

namespace E19NineCritical

open private vizing_shift_fan swapOpt_inj kempe_unique_free_endpoint free_color_of_deg_lt
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

private lemma fan_reaches {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (he₀ : ({u, v₀} : Finset (Fin n)) ∉ E'')

    (α : Fin C) (hαu : ∀ z, col u z ≠ some α)
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀) (hfinj : Function.Injective f) (hfne : ∀ i, f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C) (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β)
    (hbad : ¬ ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E'') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂)) :
    Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u (f (Fin.last k)) := by
  classical
  by_cases hβu : ∀ z, col u z ≠ some β
  · exact (hbad (vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk)).elim
  · push Not at hβu
    obtain ⟨w, hwβ⟩ := hβu
    have hαβ : α ≠ β := fun h => hαu w (h ▸ hwβ)
    let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
    let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
    have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
      intro x y hxy
      refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
      show col y x = some α ∨ col y x = some β
      rwa [hsymm]
    let swapC : Fin C → Fin C := fun γ => if γ = α then β else if γ = β then α else γ
    let col2 : Fin n → Fin n → Option (Fin C) := fun x y =>
      if Reach x ∧ (col x y = some α ∨ col x y = some β) then
        match col x y with | none => none | some γ => some (swapC γ)
      else col x y
    have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
      intro x y
      dsimp only [col2]
      by_cases hxy : col x y = some α ∨ col x y = some β
      · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
        rw [hsymm x y]
        by_cases hrx : Reach x
        · have hry : Reach y := (hreach_edge x y hxy).mp hrx
          simp only [hrx, hry, hyx, and_self, ↓reduceIte]
        · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
          simp only [hrx, hry, false_and, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, hsymm]
    have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
      intro x y
      rw [← hsupp x y]
      dsimp only [col2]
      split_ifs with h
      · cases hcz : col x y <;> simp
      · rfl
    have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h1 h2'
      dsimp only [col2] at h1 h2'
      by_cases hrx : Reach x
      · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some δ => some (swapC δ) else col x y) =
            (match col x y with | none => none | some δ => some (swapC δ)) := by
          intro y
          by_cases hc : col x y = some α ∨ col x y = some β
          · simp [hrx, hc]
          · simp only [hrx, hc, and_false, ↓reduceIte]
            cases hcy : col x y with
            | none => rfl
            | some δ =>
              have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
              have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
              simp [swapC, hd1, hd2]
        rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
        have heq : col x y₁ = col x y₂ := by
          cases hcy1 : col x y₁ with
          | none => rw [hcy1] at h1; cases h1
          | some δ₁ =>
            cases hcy2 : col x y₂ with
            | none => rw [hcy2] at h2'; cases h2'
            | some δ₂ =>
              rw [hcy1] at h1; rw [hcy2] at h2'
              have hs := Option.some.inj (h1.trans h2'.symm)
              congr 1
              dsimp only [swapC] at hs
              by_cases h1a : δ₁ = α
              · rw [if_pos h1a] at hs
                by_cases h2a : δ₂ = α
                · exact h1a.trans h2a.symm
                · rw [if_neg h2a] at hs
                  by_cases h2b : δ₂ = β
                  · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                  · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
              · rw [if_neg h1a] at hs
                by_cases h1b : δ₁ = β
                · rw [if_pos h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · exact h1b.trans h2b.symm
                    · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                · rw [if_neg h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (h1b hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · rw [if_pos h2b] at hs; exact (h1a hs).elim
                    · rw [if_neg h2b] at hs; exact hs
        cases hcy1 : col x y₁ with
        | none => rw [hcy1] at h1; cases h1
        | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
      · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
        exact hprop x y₁ y₂ γ h1 h2'
    have hβu2 : ∀ z, col2 u z ≠ some β := by
      intro z hz
      have hru : Reach u := Relation.ReflTransGen.refl
      dsimp only [col2] at hz
      by_cases hc : col u z = some α ∨ col u z = some β
      · rw [if_pos ⟨hru, hc⟩] at hz
        rcases hc with h1 | h2'
        · exact hαu z h1
        · rw [h2'] at hz
          have hval := Option.some.inj hz
          dsimp only [swapC] at hval
          rw [if_neg hαβ.symm, if_pos rfl] at hval
          exact hαβ hval
      · rw [if_neg (by tauto)] at hz
        exact hc (Or.inr hz)
    have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
      intro x y γ h1 h2' hxy
      dsimp only [col2]
      have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
        rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
      rw [if_neg (fun h => hnot h.2), hxy]
    have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
      intro x γ h1 h2' hfree z hz
      dsimp only [col2] at hz
      split_ifs at hz with h
      · rcases h.2 with ha | hb
        · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
        · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
      · exact hfree z hz

    by_contra hnr_k
    change ¬ Reach (f (Fin.last k)) at hnr_k
    have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
      intro z hz; dsimp only [col2] at hz
      simp only [hnr_k, false_and, ↓reduceIte] at hz
      exact hβk z hz
    apply hbad
    by_cases hw_in : ∃ j : Fin (k + 1), f j = w
    swap
    · refine vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne ?_ β hβu2 hβk2
      intro i
      obtain ⟨γ, hγ, hfree⟩ := hfan i
      have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
      have hγβ : γ ≠ β := fun h => hw_in ⟨i.succ, hprop u _ _ β (h ▸ hγ) hwβ⟩
      exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ,
        hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
    obtain ⟨j, rfl⟩ := hw_in
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf0] at hwβ
      exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hjk, hsymm] at hwβ
      exact hβk u hwβ
    let j_prev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
    have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
      obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
      rw [hjp_succ] at hγ
      have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
      exact hγβ ▸ hfree
    by_cases hr_jp : Reach (f j_prev.castSucc)
    · have hfan2 : ∀ i : Fin k, ∃ γ : Fin C, col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
        intro i
        by_cases hij : i = j_prev
        · subst hij
          refine ⟨α, ?_, ?_⟩
          · rw [hjp_succ]
            dsimp only [col2]
            rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
            simp [swapC, hαβ.symm]
          · intro z hz
            dsimp only [col2] at hz
            by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
            · rw [if_pos ⟨hr_jp, hcz⟩] at hz
              rcases hcz with ha | hb
              · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
              · exact hβ_jprev z hb
            · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
        · obtain ⟨γ, hγ, hfree⟩ := hfan i
          have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
          have hγβ : γ ≠ β := by
            intro h
            have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
            have hseq : i.succ = j := hfinj hfeq
            have := congrArg Fin.val hseq
            have hjpv := congrArg Fin.val hjp_succ
            exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
          exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
    · let k' := j_prev.val
      let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
      have hf'inj : Function.Injective f' := fun a b hab => by
        have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
          congrArg Fin.val (hfinj hab)
        exact Fin.ext hveq
      have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
      have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
      have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
        rw [hf'last]; intro z hz; dsimp only [col2] at hz
        simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
      have hfan'2 : ∀ i : Fin k', ∃ γ : Fin C, col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
        intro i
        let i' : Fin k := ⟨i.val, by omega⟩
        obtain ⟨γ, hγ, hfree⟩ := hfan i'
        have hsucc_eq : f' i.succ = f i'.succ := rfl
        have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
        have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
        have hγβ : γ ≠ β := by
          intro h
          have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
          have hseq := congrArg Fin.val (hfinj hfeq)
          have hi_lt : i.val < j_prev.val := i.isLt
          have hjp_val : j_prev.val = j.val - 1 := rfl
          simp [i', Fin.succ] at hseq
          omega
        rw [hsucc_eq, hcast_eq]
        exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2


private abbrev PairSet (n : ℕ) := Finset (Finset (Fin n))

private def MatrixColor {n : ℕ} (E : PairSet n) (C : ℕ) : Prop :=
  ∃ col : Fin n → Fin n → Option (Fin C),
    (∀ x y, col x y = col y x) ∧
    (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E) ∧
    (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)

private def misses {n C : ℕ} (col : Fin n → Fin n → Option (Fin C)) (v : Fin n) :
    Finset (Fin C) :=
  Finset.univ.filter fun c => ∀ w, col v w ≠ some c

private lemma misses_card_lower {n C : ℕ} (E : PairSet n)
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x,y} : Finset (Fin n)) ∈ E)
    (h2 : ∀ e ∈ E, e.card = 2) (v : Fin n) :
    C ≤ (misses col v).card + (E.filter fun e => v ∈ e).card := by
  let P := Finset.univ.filter fun w => (col v w).isSome
  let used := P.biUnion fun w => (col v w).toFinset
  have hm : misses col v = Finset.univ \ used := by
    ext c
    simp only [misses, used, P, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_biUnion, Option.mem_toFinset]
    exact ⟨fun hf ⟨w, _, hw⟩ => hf w hw,
      fun hf w hw => hf ⟨w, by simp [hw], hw⟩⟩
  have hcard : used.card ≤ P.card := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s := P) (g := fun _ => (1 : ℕ))
      (fun w _ => by cases col v w <;> simp))
  have hp : P.card ≤ (E.filter fun e => v ∈ e).card := by
    refine Finset.card_le_card_of_injOn (fun w => ({v, w} : Finset (Fin n))) ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨(hsupp v w).mp (Finset.mem_filter.mp hw).2, by simp⟩
    · intro a ha b _ hab
      have hva : a ≠ v := by
        intro h
        subst a
        have := h2 _ ((hsupp v v).mp (Finset.mem_filter.mp ha).2)
        simp at this
      change ({v,a} : Finset (Fin n)) = {v,b} at hab
      have : a ∈ ({v,b} : Finset (Fin n)) := hab ▸ (by simp : a ∈ ({v,a} : Finset (Fin n)))
      simpa [hva] using this
  have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin C)) used
  rw [Finset.univ_inter, Finset.card_fin, ← hm] at this
  omega

private def FanEnd {n C : ℕ} (col : Fin n → Fin n → Option (Fin C)) (u v w : Fin n) : Prop :=
  ∃ (k : ℕ) (f : Fin (k+1) → Fin n), f 0 = v ∧ f (Fin.last k) = w ∧ Function.Injective f ∧
    (∀ i, f i ≠ u) ∧
    (∀ i : Fin k, ∃ γ, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)

private lemma fan_start {n C : ℕ} (col : Fin n → Fin n → Option (Fin C))
    {u v : Fin n} (huv : u ≠ v) : FanEnd col u v v :=
  ⟨0, fun _ => v, rfl, rfl, fun a b _ => Fin.ext (by omega), fun _ => huv.symm, Fin.elim0⟩

private lemma fan_extend {n C : ℕ} {col : Fin n → Fin n → Option (Fin C)}
    {u v w z : Fin n} (hw : FanEnd col u v w) (hzu : z ≠ u)
    {γ : Fin C} (hz : col u z = some γ) (hγ : ∀ t, col w t ≠ some γ) :
    FanEnd col u v z := by
  obtain ⟨k, f, hf0, hfw, hfi, hfu, hf⟩ := hw
  by_cases he : ∃ j, f j = z
  · obtain ⟨j, hj⟩ := he
    let g : Fin (j.val+1) → Fin n := fun i => f ⟨i.val, by omega⟩
    refine ⟨j.val, g, hf0, ?_, ?_, fun i => hfu _, fun i => ?_⟩
    · exact hj
    · intro a b h
      exact Fin.ext (congrArg (fun i : Fin (k+1) => i.val) (hfi h))
    · exact hf ⟨i.val, by omega⟩
  · let g : Fin (k+2) → Fin n := Fin.snoc f z
    refine ⟨k+1, g, by simp [g, hf0], by simp [g], ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases (motive := fun a => g a = g b → a = b) ?_ (fun a => ?_) a
      · refine Fin.lastCases (motive := fun b => g (Fin.last (k+1)) = g b → Fin.last (k+1) = b)
          (fun _ => rfl) (fun b h => ?_) b
        exact (he ⟨b, by simpa [g] using h.symm⟩).elim
      · refine Fin.lastCases (motive := fun b => g a.castSucc = g b → a.castSucc = b)
          (fun h => ?_) (fun b h => ?_) b
        · exact (he ⟨a, by simpa [g] using h⟩).elim
        · exact congrArg Fin.castSucc (hfi (by simpa [g] using h))
    · intro i
      exact Fin.lastCases (by simpa [g] using hzu) (fun j => by simpa [g] using hfu j) i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hs : (Fin.last k).succ = Fin.last (k+1) := Fin.ext rfl
        rw [hs]
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc, hfw]
        exact (show ∃ δ, col u z = some δ ∧ ∀ t, col w t ≠ some δ from ⟨γ, hz, hγ⟩)
      · have hs : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [hs, show j.castSucc.castSucc = j.castSucc.castSucc from rfl]
        simpa only [g, Fin.snoc_castSucc] using hf j

set_option maxHeartbeats 1000000 in
private lemma fan_tight_neighbors {n C : ℕ} (E : PairSet n)
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x,y} : Finset (Fin n)) ∈ E)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E, e.card = 2)
    {u v : Fin n} (huv : u ≠ v) (hnot : ({u,v} : Finset (Fin n)) ∉ E)
    (hu : (E.filter fun e => u ∈ e).card < C)
    (hbad : ¬ MatrixColor (insert ({u,v} : Finset (Fin n)) E) C) :
    (misses col v).card ≤
      (E.filter fun e => ∃ w, e = ({u,w} : Finset (Fin n)) ∧ C ≤ (E.filter fun a => w ∈ a).card).card := by
  obtain ⟨α, hα⟩ := free_color_of_deg_lt E col hsupp h2 u hu
  let S := Finset.univ.filter (FanEnd col u v)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fan_start col huv⟩
  have hreach {w : Fin n} (hw : w ∈ S) {β : Fin C} (hβ : β ∈ misses col w) :
      Relation.ReflTransGen (fun a b => col a b = some α ∨ col a b = some β) u w := by
    obtain ⟨k, f, hf0, rfl, hfi, hfu, hf⟩ := (Finset.mem_filter.mp hw).2
    exact fan_reaches E col hsymm hsupp hprop h2 u v huv hnot α hα k f hf0 hfi hfu hf β
      (Finset.mem_filter.mp hβ).2 hbad
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (misses col) := by
    intro w hw z hz hwz
    refine Finset.disjoint_left.mpr fun β hb1 hb2 => ?_
    have hwne : w ≠ u := by
      obtain ⟨k, f, _, rfl, _, hf, _⟩ := (Finset.mem_filter.mp hw).2
      exact hf _
    have hzne : z ≠ u := by
      obtain ⟨k, f, _, rfl, _, hf, _⟩ := (Finset.mem_filter.mp hz).2
      exact hf _
    have hab : α ≠ β := by
      rintro rfl
      have rr := hreach hw hb1
      cases rr with
      | refl => exact hwne rfl
      | tail rr hs =>
          -- The first step from the center would use its missing color.
          have hconst : ∀ t, Relation.ReflTransGen
              (fun a b => col a b = some α ∨ col a b = some α) u t → t = u := by
            intro t ht
            induction ht with
            | refl => rfl
            | tail _ ht ih =>
                rcases ht with ht | ht <;> exact (hα _ (ih ▸ ht)).elim
          exact hwne (hconst _ (.tail rr hs))
    exact hwz (kempe_unique_free_endpoint col hsymm hprop u α β hab hα w z hwne hzne
      (hreach hw hb1) (hreach hz hb2) (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2)
  have htargets (β : Fin C) (hb : β ∈ S.biUnion (misses col)) :
      ∃ w ∈ S.erase v, col u w = some β := by
    obtain ⟨z, hz, hbz⟩ := Finset.mem_biUnion.mp hb
    have hfree := (Finset.mem_filter.mp hbz).2
    obtain ⟨k, f, hf0, rfl, hfi, hfu, hf⟩ := (Finset.mem_filter.mp hz).2
    by_contra! hn
    have hex : ∃ w, col u w = some β := by
      by_contra! hh
      exact hbad (vizing_shift_fan E col hsymm hsupp hprop h2 u v huv hnot k f hf0 hfi hfu hf β hh hfree)
    obtain ⟨w, hw⟩ := hex
    have hE := (hsupp u w).mp (by simp [hw])
    have hwu : w ≠ u := by
      rintro rfl
      have := h2 _ hE
      simp at this
    have hwv : w ≠ v := fun he => hnot (he ▸ hE)
    exact hn w (Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fan_extend ⟨k, f, hf0, rfl, hfi, hfu, hf⟩ hwu hw hfree⟩⟩) hw
  have hcard : (S.biUnion (misses col)).card ≤ (S.erase v).card := by
    let g : ↑(S.biUnion (misses col)) → ↑(S.erase v) := fun a =>
      ⟨(htargets a.1 a.2).choose, (htargets a.1 a.2).choose_spec.1⟩
    have hi : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      have hh := congrArg (fun x : ↑(S.erase v) => col u x.1) h
      dsimp [g] at hh
      exact Option.some.inj ((htargets a.1 a.2).choose_spec.2.symm.trans
        (hh.trans (htargets b.1 b.2).choose_spec.2))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi
  let T := (S.erase v).filter fun w => C ≤ (E.filter fun e => w ∈ e).card
  have hsum := Finset.card_biUnion hdisj
  rw [← Finset.add_sum_erase S (fun w => (misses col w).card) hvS] at hsum
  have hB : ((S.erase v) \ T).card ≤ ∑ w ∈ S.erase v, (misses col w).card := by
    calc ((S.erase v) \ T).card = ∑ _w ∈ (S.erase v) \ T, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ (S.erase v) \ T, (misses col w).card := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hw' := Finset.mem_sdiff.mp hw
        have hlt : (E.filter fun e => w ∈ e).card < C := by
          by_contra! hh
          exact hw'.2 (Finset.mem_filter.mpr ⟨hw'.1, hh⟩)
        have := misses_card_lower E col hsupp h2 w
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have hpart := Finset.card_sdiff_add_card_inter (S.erase v) T
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hpart
  change ((S.erase v) \ T).card + T.card = (S.erase v).card at hpart
  have hsmall : (misses col v).card ≤ T.card := by omega
  refine hsmall.trans (Finset.card_le_card_of_injOn (fun w => ({u,w} : Finset (Fin n))) ?_ ?_)
  · intro w hw
    obtain ⟨hwS, hwd⟩ := Finset.mem_filter.mp hw
    have hwv := Finset.ne_of_mem_erase hwS
    obtain ⟨k, f, hf0, rfl, _, _, hf⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwS)).2
    have hk : 0 < k := by
      by_contra! hh
      have he : Fin.last k = 0 := Fin.ext (by simp [Fin.last]; omega)
      exact hwv (by rw [he, hf0])
    let i : Fin k := ⟨k-1, by omega⟩
    obtain ⟨γ, hγ, _⟩ := hf i
    have hi : i.succ = Fin.last k := Fin.ext (by simp [i, Fin.succ, Fin.last]; omega)
    rw [hi] at hγ
    exact Finset.mem_filter.mpr ⟨(hsupp u _).mp (by rw [hγ]; rfl), _, rfl, hwd⟩
  · intro w hw z _ he
    have hwu : w ≠ u := by
      obtain ⟨k, f, _, rfl, _, hf, _⟩ := (Finset.mem_filter.mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1)).2
      exact hf _
    change ({u,w} : Finset (Fin n)) = {u,z} at he
    have hh : w ∈ ({u,z} : Finset (Fin n)) := he ▸ (by simp : w ∈ ({u,w} : Finset (Fin n)))
    simpa [hwu] using hh

private abbrev neighbors (E : PairSet 12) (v : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter fun w => ({v,w} : Finset (Fin 12)) ∈ E

private lemma mem_neighbors {E : PairSet 12} {v w : Fin 12} :
    w ∈ neighbors E v ↔ ({v,w} : Finset (Fin 12)) ∈ E := by simp

private lemma neighbors_symm {E : PairSet 12} {v w : Fin 12} :
    w ∈ neighbors E v ↔ v ∈ neighbors E w := by
  rw [mem_neighbors, mem_neighbors, Finset.pair_comm]

private lemma edge_ne {E : PairSet 12} (h2 : ∀ e ∈ E, e.card = 2) {v w : Fin 12}
    (he : ({v,w} : Finset (Fin 12)) ∈ E) : v ≠ w := by
  rintro rfl
  have := h2 _ he
  simp at this

private lemma degree_eq (E : PairSet 12) (h2 : ∀ e ∈ E, e.card = 2) (v : Fin 12) :
    (E.filter fun e => v ∈ e).card = (neighbors E v).card := by
  have hi : (neighbors E v).image (fun w => ({v,w} : Finset (Fin 12))) =
      E.filter (fun e => v ∈ e) := by
    ext e
    constructor
    · rintro he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨mem_neighbors.mp hw, by simp⟩
    · rintro he
      obtain ⟨hE,hv⟩ := Finset.mem_filter.mp he
      obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (h2 _ hE)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_image.mpr ⟨_,mem_neighbors.mpr hE,rfl⟩
      · exact Finset.mem_image.mpr ⟨_,mem_neighbors.mpr (by rwa [Finset.pair_comm]),Finset.pair_comm _ _⟩
  rw [← hi]
  apply Finset.card_image_of_injOn
  intro a ha b _ hh
  change ({v,a} : Finset (Fin 12)) = {v,b} at hh
  have hh' : a ∈ ({v,b} : Finset (Fin 12)) := hh ▸ (by simp : a ∈ ({v,a} : Finset (Fin 12)))
  simpa [(edge_ne h2 (mem_neighbors.mp ha)).symm] using hh'

private lemma matrix_edge_color {E : PairSet 12} {k : ℕ}
    (h2 : ∀ e ∈ E, e.card = 2) (h : MatrixColor E k) :
    ∃ c : E → Fin k, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b := by
  obtain ⟨col,hs,hsup,hp⟩ := h
  have hget (a : E) : ∃ c : Fin k, ∀ x y, a.1 = ({x,y} : Finset (Fin 12)) → col x y = some c := by
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp (h2 _ a.2)
    have hxye := (hsup x y).mpr (he ▸ a.2)
    cases hc : col x y with
    | none => simp [hc] at hxye
    | some c =>
      refine ⟨c, fun u v huv => ?_⟩
      have hu : u ∈ a.1 := huv ▸ (by simp : u ∈ ({u,v} : Finset (Fin 12)))
      have hv : v ∈ a.1 := huv ▸ (by simp : v ∈ ({u,v} : Finset (Fin 12)))
      have hne : u ≠ v := edge_ne h2 (huv ▸ a.2)
      simp only [he,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact (hne rfl).elim
      · exact hc
      · exact (hs _ _).trans hc
      · exact (hne rfl).elim
  have hrep (a : E) (x : Fin 12) (hx : x ∈ a.1) :
      ∃ y, a.1 = ({x,y} : Finset (Fin 12)) := by
    obtain ⟨u,v,_,he⟩ := Finset.card_eq_two.mp (h2 _ a.2)
    simp only [he,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨_, he⟩
    · exact ⟨_, he.trans (Finset.pair_comm _ _)⟩
  refine ⟨fun a => (hget a).choose, fun a b hab hmeet hc => ?_⟩
  obtain ⟨x,hx⟩ := hmeet
  obtain ⟨y,hy⟩ := hrep a x (Finset.mem_inter.mp hx).1
  obtain ⟨z,hz⟩ := hrep b x (Finset.mem_inter.mp hx).2
  change (hget a).choose = (hget b).choose at hc
  have hyz := hp x y z _ ((hget a).choose_spec x y hy) (hc.symm ▸ (hget b).choose_spec x z hz)
  exact hab (Subtype.ext (hy.trans (hyz ▸ hz.symm)))

private abbrev graphDegree (E : PairSet 12) (v : Fin 12) :=
  (E.filter fun e => v ∈ e).card

private abbrev graphTight (E : PairSet 12) :=
  Finset.univ.filter fun v => graphDegree E v = 7

private abbrev tightNbrs (E : PairSet 12) (v : Fin 12) := neighbors E v ∩ graphTight E

private lemma critical_bound {E : PairSet 12} (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v, graphDegree E v ≤ 7) (hbad : ¬ MatrixColor E 7)
    (hgood : ∀ e ∈ E, MatrixColor (E.erase e) 7)
    {x y : Fin 12} (he : ({x,y} : Finset (Fin 12)) ∈ E) :
    8 ≤ graphDegree E y + ((tightNbrs E x).erase y).card := by
  let F := E.erase ({x,y} : Finset (Fin 12))
  have hF2 (e : Finset (Fin 12)) (hm : e ∈ F) := h2 e (Finset.mem_of_mem_erase hm)
  have hxyn := edge_ne h2 he
  obtain ⟨col,hs,hsup,hp⟩ := hgood _ he
  have hsiz (v : Fin 12) (hv : v ∈ ({x,y} : Finset (Fin 12))) :
      graphDegree F v + 1 = graphDegree E v := by
    have hfil : F.filter (fun a => v ∈ a) = (E.filter fun a => v ∈ a).erase {x,y} := by
      ext a
      simp only [F,Finset.mem_filter,Finset.mem_erase]
      tauto
    change (F.filter fun a => v ∈ a).card + 1 = (E.filter fun a => v ∈ a).card
    rw [hfil]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he,hv⟩)
  have hu : graphDegree F x < 7 := by have := hsiz x (by simp); have := hdeg x; omega
  have hf : ¬ MatrixColor (insert ({x,y} : Finset (Fin 12)) F) 7 := by
    simpa [F,Finset.insert_erase he] using hbad
  have hh := fan_tight_neighbors F col hs hsup hp hF2 hxyn (Finset.notMem_erase _ _) hu hf
  have hy := misses_card_lower F col hsup hF2 y
  have hy' := hsiz y (by simp)
  let A := F.filter fun a => ∃ w, a = ({x,w} : Finset (Fin 12)) ∧ 7 ≤ graphDegree F w
  have ha : A.card ≤ ((tightNbrs E x).erase y).card := by
    have hg (a : Finset (Fin 12)) (ha : a ∈ A) :
        ∃ w ∈ (tightNbrs E x).erase y, a = ({x,w} : Finset (Fin 12)) := by
      obtain ⟨haF,w,rfl,hw⟩ := Finset.mem_filter.mp ha
      have hFE := Finset.mem_of_mem_erase haF
      have hwd : graphDegree F w ≤ graphDegree E w :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      refine ⟨w,Finset.mem_erase.mpr ⟨?_,Finset.mem_inter.mpr
        ⟨mem_neighbors.mpr hFE,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := hdeg w; omega⟩⟩⟩,rfl⟩
      intro e
      subst w
      exact Finset.notMem_erase _ _ haF
    let T := (tightNbrs E x).erase y
    let g : ↑A → ↑T := fun a => ⟨(hg a.1 a.2).choose,(hg a.1 a.2).choose_spec.1⟩
    have hi : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have hv := congrArg (fun z : ↑T => z.1) hab
      change (hg a.1 a.2).choose = (hg b.1 b.2).choose at hv
      exact (hg a.1 a.2).choose_spec.2.trans (hv ▸ (hg b.1 b.2).choose_spec.2.symm)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi
  change (misses col y).card ≤ A.card at hh
  change 7 ≤ (misses col y).card + graphDegree F y at hy
  omega

private lemma core_min_degree {E : PairSet 12} (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v, graphDegree E v ≤ 7) (hbad : ¬ MatrixColor E 7)
    (hgood : ∀ e ∈ E, MatrixColor (E.erase e) 7)
    {x : Fin 12} (hx : x ∈ graphTight E) :
    2 ≤ (tightNbrs E x).card := by
  have h := (Finset.mem_filter.mp hx).2
  have hb (y : Fin 12) (hy : y ∈ neighbors E x) :=
    critical_bound h2 hdeg hbad hgood (mem_neighbors.mp hy)
  by_cases hnon : (tightNbrs E x).Nonempty
  · obtain ⟨y,hy⟩ := hnon
    have hbc := hb y (Finset.mem_inter.mp hy).1
    have hy7 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    have := Finset.card_erase_add_one hy
    omega
  · have hxn : 0 < (neighbors E x).card := by rw [← degree_eq E h2 x]; change 0 < graphDegree E x; rw [h]; decide
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hxn
    have hbc := hb y hy
    have hz : tightNbrs E x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
    simp [hz] at hbc
    have := hdeg y
    omega

end E19NineCritical

namespace E19NineAbsorption

private abbrev Block := Finset (Fin 12)
private abbrev Assignment := Finset (Block × Fin 5)

private def large (L : Finset Block) := L.filter fun b => 3 ≤ b.card

private def degree (L : Finset Block) (v : Fin 12) :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private def Valid (L : Finset Block) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ L) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private def residual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private def used (C : Assignment) (v : Fin 12) : Finset (Fin 5) :=
  (C.filter fun p => v ∈ p.1).image Prod.snd

private lemma pair_from_mem {e : Block} (h2 : e.card = 2) {x : Fin 12} (hx : x ∈ e) :
    ∃ y ∈ e, x ≠ y ∧ e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨v, by simp, huv, rfl⟩
  · have : x = v := mem_singleton.mp hx
    subst x
    exact ⟨u, by simp, huv.symm, pair_comm u v⟩

private def rdeg (M : Finset Block) (C : Assignment) (v : Fin 12) : ℕ :=
  ((residual M C).filter fun e => v ∈ e).card

private def tight (M : Finset Block) (C : Assignment) : Block :=
  univ.filter fun v => rdeg M C v = 7

private def highTight (M : Finset Block) (C : Assignment) : Block :=
  (tight M C).filter fun v => degree M v = 9

open E19NineCritical

private theorem residual_color {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hfull : (large L |>.biUnion id).card = 12)
    {C : Assignment} (hC : Valid M C) (hdeg : ∀ v, rdeg M C v ≤ 7)
    (htwo : (highTight M C).card ≤ 2)
    (hsat : ∀ e ∈ residual M C, ∀ i : Fin 5, ∃ x ∈ e, i ∈ used C x) :
    MatrixColor (residual M C) 7 := by
  let R := residual M C
  have hpairR (e : Block) (he : e ∈ R) : e.card = 2 :=
    (mem_filter.mp (mem_sdiff.mp he).1).2
  have budget (v : Fin 12) :
      (used C v).card + rdeg M C v ≤ 10 ∧
      (degree M v ≠ 9 → (used C v).card + rdeg M C v ≤ 9) := by
    have hd : degree M v ≤ 9 := (card_le_card (filter_subset_filter _ hML)).trans
      (E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hfull v)
    have hn : degree M v + 2 * (L.filter (fun e => 3 ≤ e.card ∧ v ∈ e)).card ≤ 11 :=
      E19H4Analytic.deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
    have ha := card_le_card (filter_subset_filter (fun e => 3 ≤ e.card ∧ v ∈ e) hML)
    have hb := E19FiveColorAbsorption.used_bound M C hC (fun a ha => hsize a (hML ha)) v
    change (used C v).card + rdeg M C v ≤
      (M.filter (fun e => 3 ≤ e.card ∧ v ∈ e)).card + degree M v at hb
    exact ⟨by omega, fun h => by omega⟩
  have cover (x y : Fin 12) (he : ({x,y} : Block) ∈ R) :
      (univ : Finset (Fin 5)) ⊆ used C x ∪ used C y := by
    intro i _
    obtain ⟨z,hz,hi⟩ := hsat _ he i
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi
  by_contra hbadR
  let P (k : ℕ) := ∃ E ⊆ R, E.card = k ∧ ¬ MatrixColor E 7
  have hex : ∃ k, P k := ⟨R.card,R,Subset.rfl,rfl,hbadR⟩
  obtain ⟨E,hER,hcard,hbad⟩ := Nat.find_spec hex
  have hgood (e : Block) (he : e ∈ E) : MatrixColor (E.erase e) 7 := by
    by_contra h
    have hm := Nat.find_min' hex ⟨E.erase e,(erase_subset _ _).trans hER,rfl,h⟩
    have := card_erase_add_one he
    omega
  have hpair (e : Block) (he : e ∈ E) : e.card = 2 := hpairR e (hER he)
  have hle (v : Fin 12) : graphDegree E v ≤ rdeg M C v :=
    card_le_card (filter_subset_filter _ hER)
  have hd (v : Fin 12) : graphDegree E v ≤ 7 := (hle v).trans (hdeg v)
  let B := graphTight E
  have hB (v : Fin 12) (hv : v ∈ B) : graphDegree E v = 7 := (mem_filter.mp hv).2
  have hr (v : Fin 12) (hv : v ∈ B) : rdeg M C v = 7 := by
    have := hB v hv
    have := hle v
    have := hdeg v
    omega
  have hBne : B.Nonempty := by
    by_contra h
    have he0 : E.Nonempty := by
      by_contra he
      have he' := not_nonempty_iff_eq_empty.mp he
      subst E
      exact hbad ⟨fun _ _ => none,fun _ _ => rfl,fun _ _ => by simp,fun _ _ _ _ h => by cases h⟩
    obtain ⟨e,he⟩ := he0
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (hpair _ he)
    have hh := critical_bound hpair hd hbad hgood he
    change 8 ≤ graphDegree E y + ((neighbors E x ∩ B).erase y).card at hh
    have hb := not_nonempty_iff_eq_empty.mp h
    rw [hb, inter_empty, erase_empty, card_empty] at hh
    have := hd y
    omega
  have hthree (x : Fin 12) (hx : x ∈ B) (hx9 : degree M x ≠ 9) :
      3 ≤ (neighbors E x ∩ B).card := by
    have hmin := core_min_degree hpair hd hbad hgood hx
    change 2 ≤ (neighbors E x ∩ B).card at hmin
    by_contra! hsmall
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (neighbors E x ∩ B).card by omega)
    obtain ⟨hyN,hyB⟩ := mem_inter.mp hy
    have hxy := mem_neighbors.mp hyN
    have disj : Disjoint (neighbors E x) (neighbors E y) := by
      refine disjoint_left.mpr fun z hzx hzy => ?_
      have hxz := mem_neighbors.mp hzx
      have hyz := mem_neighbors.mp hzy
      have hcrit := critical_bound hpair hd hbad hgood hxz
      have hcount := card_le_card (erase_subset z (neighbors E x ∩ B))
      change 8 ≤ graphDegree E z + ((neighbors E x ∩ B).erase z).card at hcrit
      have hz6 : 6 ≤ rdeg M C z := by have := hle z; omega
      have hz4 : (used C z).card ≤ 4 := by have := (budget z).1; omega
      have hs : (univ : Finset (Fin 5)) ⊆ used C z := by
        intro i _
        by_contra hi
        have hix : i ∈ used C x := (mem_union.mp (cover x z (hER hxz) (mem_univ _))).resolve_right hi
        have hiy : i ∈ used C y := (mem_union.mp (cover y z (hER hyz) (mem_univ _))).resolve_right hi
        have hx2 : (used C x).card ≤ 2 := by have := (budget x).2 hx9; have := hr x hx; omega
        have hy3 : (used C y).card ≤ 3 := by have := (budget y).1; have := hr y hyB; omega
        have hunion := card_le_card (cover x y (hER hxy))
        have hadd := card_union_add_card_inter (used C x) (used C y)
        have hiPos := card_pos.mpr (show (used C x ∩ used C y).Nonempty from
          ⟨i,mem_inter.mpr ⟨hix,hiy⟩⟩)
        simp only [card_univ,Fintype.card_fin] at hunion
        omega
      have := card_le_card hs
      simp only [card_univ,Fintype.card_fin] at this
      omega
    have htot := card_le_card (subset_univ (neighbors E x ∪ neighbors E y))
    rw [card_union_of_disjoint disj, ← degree_eq E hpair x, ← degree_eq E hpair y] at htot
    change graphDegree E x + graphDegree E y ≤ (univ : Block).card at htot
    rw [hB x hx, hB y hyB, card_univ, Fintype.card_fin] at htot
    omega
  have hHigh (x : Fin 12) (hx : x ∈ B) : x ∈ highTight M C := by
    have hx7 := hr x hx
    by_cases hx9 : degree M x = 9
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx7⟩,hx9⟩
    have hx2 : (used C x).card ≤ 2 := by have := (budget x).2 hx9; omega
    have hsub : neighbors E x ∩ B ⊆ highTight M C := by
      intro y hy
      obtain ⟨hyN,hyB⟩ := mem_inter.mp hy
      have hy7 := hr y hyB
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy7⟩,?_⟩
      by_contra hy9
      have hy2 : (used C y).card ≤ 2 := by have := (budget y).2 hy9; omega
      have hh := (card_le_card (cover x y (hER (mem_neighbors.mp hyN)))).trans (card_union_le _ _)
      simp only [card_univ,Fintype.card_fin] at hh
      omega
    have := (card_le_card hsub).trans htwo
    have := hthree x hx hx9
    omega
  obtain ⟨x,hx⟩ := hBne
  have hmin := core_min_degree hpair hd hbad hgood hx
  change 2 ≤ (neighbors E x ∩ B).card at hmin
  have hsub : neighbors E x ∩ B ⊆ B.erase x := by
    intro y hy
    obtain ⟨hyN,hyB⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨(edge_ne hpair (mem_neighbors.mp hyN)).symm,hyB⟩
  have hb := card_le_card hsub
  have hc := (card_le_card (show B ⊆ highTight M C from hHigh)).trans htwo
  have he := card_erase_add_one hx
  omega

private theorem finish_of_assignment {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hfull : (large L |>.biUnion id).card = 12)
    {C₀ : Assignment} (hC₀ : Valid M C₀) (hcover₀ : large M ⊆ C₀.image Prod.fst)
    (hbound₀ : ∀ v, rdeg M C₀ v ≤ 7) (htwo₀ : (highTight M C₀).card ≤ 2) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨C,hC,hsub,hsat⟩ := E19FiveColorAbsorption.saturate M C₀ hC₀
  have hImg := image_subset_image (f := Prod.fst) hsub
  have hcover := hcover₀.trans hImg
  have hres : residual M C ⊆ residual M C₀ := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨he,fun hh => hn (hImg hh)⟩
  have hmon (v : Fin 12) : rdeg M C v ≤ rdeg M C₀ v :=
    card_le_card (filter_subset_filter _ hres)
  have hbound (v : Fin 12) := (hmon v).trans (hbound₀ v)
  have ht : tight M C ⊆ tight M C₀ := by
    intro w hw
    have h := (mem_filter.mp hw).2
    change rdeg M C w = 7 at h
    exact mem_filter.mpr ⟨mem_univ _,by have := hmon w; have := hbound₀ w; omega⟩
  have hT : highTight M C ⊆ highTight M C₀ := filter_subset_filter _ ht
  have htwo := (card_le_card hT).trans htwo₀
  obtain ⟨c2,hc2⟩ := matrix_edge_color
    (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2)
    (residual_color hML hsize hlin hcov hfull hC hbound htwo hsat)
  have hresidual (a : M) (ha : a.1 ∉ C.image Prod.fst) : a.1 ∈ residual M C := by
    have hs := hsize a.1 (hML a.property)
    have hn : ¬ 3 ≤ a.1.card := fun h => ha (hcover (mem_filter.mpr ⟨a.property,h⟩))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨a.property,by omega⟩,ha⟩
  have find (e : Block) (he : e ∈ C.image Prod.fst) : ∃ i : Fin 5, (e,i) ∈ C := by
    obtain ⟨⟨f,i⟩,hf,rfl⟩ := mem_image.mp he
    exact ⟨i,hf⟩
  let c (a : M) : Fin 12 :=
    if ha : a.1 ∈ C.image Prod.fst then
      ⟨(find _ ha).choose.val,by have := (find _ ha).choose.isLt; omega⟩
    else
      ⟨5 + (c2 ⟨a.1,hresidual a ha⟩).val,by have := (c2 ⟨a.1,hresidual a ha⟩).isLt; omega⟩
  refine ⟨c,fun A B hne hmeet heq => ?_⟩
  have hv := congrArg Fin.val heq
  by_cases hA : A.1 ∈ C.image Prod.fst <;> by_cases hB : B.1 ∈ C.image Prod.fst
  · simp only [c,dif_pos hA,dif_pos hB] at hv
    have hn : (A.val,(find _ hA).choose) ≠ (B.val,(find _ hB).choose) :=
      fun e => hne (Subtype.ext (congrArg Prod.fst e))
    have hd := (hC.2 _ (find _ hA).choose_spec _ (find _ hB).choose_spec hn).2 (Fin.ext hv)
    obtain ⟨v,hv⟩ := hmeet
    exact disjoint_left.mp hd (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · simp only [c,dif_pos hA,dif_neg hB] at hv
    have := (find _ hA).choose.isLt
    omega
  · simp only [c,dif_neg hA,dif_pos hB] at hv
    have := (find _ hB).choose.isLt
    omega
  · simp only [c,dif_neg hA,dif_neg hB] at hv
    exact hc2 ⟨_,hresidual A hA⟩ ⟨_,hresidual B hB⟩
      (fun e => hne (Subtype.ext (congrArg (fun a : ↥(residual M C) => a.val) e))) hmeet (Fin.ext (by omega))

private theorem finish_of_full_assignment {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hfull : (large L |>.biUnion id).card = 12)
    {C : Assignment} (hC : Valid L C) (hcover : large L ⊆ C.image Prod.fst)
    (hbound : ∀ v, rdeg L C v ≤ 7) (htwo : (highTight L C).card ≤ 2) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c,hc⟩ := finish_of_assignment Subset.rfl hsize hlin hcov hfull hC hcover hbound htwo
  let f : M → L := fun A => ⟨A.1,hML A.2⟩
  exact ⟨fun A => c (f A), fun A B hne hm =>
    hc (f A) (f B) (fun he => hne (Subtype.ext (congrArg (fun a : ↥L => a.val) he))) hm⟩

end E19NineAbsorption


namespace E19Profile

open Finset

private structure Shape where
  size : Nat
  high : Nat
  deriving Inhabited, DecidableEq, Repr

private abbrev Lane := List Shape
private abbrev Profile := List Lane

private def shapes : List Shape :=
  [⟨3,0⟩,⟨3,1⟩,⟨3,2⟩,⟨3,3⟩,⟨4,0⟩,⟨4,1⟩,⟨4,2⟩,⟨4,3⟩,⟨4,4⟩]

private def Shape.code (a : Shape) : Nat := 4 * (a.size - 3) + a.high

private def Shape.mass (a : Shape) : Nat := (a.size - a.high).choose 2

private def Shape.cost (a : Shape) : Nat := a.size.choose 2 - 1

private def footprint (l : Lane) : Nat := (l.map Shape.size).sum

private def totalHigh (l : Lane) : Nat := (l.map Shape.high).sum

private def lowMass (l : Lane) : Nat := (l.map Shape.mass).sum

private def cost (l : Lane) : Nat := (l.map Shape.cost).sum

private def hasQuad (l : Lane) : Bool := l.any (fun a => a.size == 4)

private def laneKey (l : Lane) : Nat :=
  10000 * cost l + l.foldl (fun acc a => 10 * acc + a.code + 1) 0

private def laneLists : Nat → Nat → Nat → List Lane
  | 0, _, _ => [[]]
  | n+1, s, k =>
    [] :: (shapes.filter (fun a => k ≤ a.code && a.size ≤ s)).flatMap
      (fun a => (laneLists n (s-a.size) a.code).map (a :: ·))

private def lanes : List Lane := (laneLists 4 12 0).filter (! ·.isEmpty)

private def profiles (low : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → List Profile
  | 0, n, _, _, _, q => if n == 0 && q then [[]] else []
  | n+1, h, m, w, k, q =>
    (lanes.filter (fun l => k ≤ laneKey l && totalHigh l ≤ h && lowMass l ≤ m &&
      (n+1)*cost l ≤ w && footprint l - totalHigh l ≤ low &&
      (n != 0 || (totalHigh l == h && (q || hasQuad l))))).flatMap
      fun l => (profiles low n (h-totalHigh l) (m-lowMass l) (w-cost l) (laneKey l)
        (q || hasQuad l)).map (l :: ·)

private def casesFor (h : Nat) : List Profile := profiles (12-h) 5 h ((12-h).choose 2) 30 0 false

private structure High where
  lane : Nat
  group : Nat
  size : Nat
  availableLow : Nat
  deriving Inhabited, DecidableEq, Repr

private def highVertices (p : Profile) : List High :=
  p.zipIdx.flatMap fun (l,c) =>
    l.zipIdx.flatMap fun (s,g) => List.replicate s.high ⟨c,g,s.size,s.size-s.high⟩

private def freeLow (p : Profile) (n : Nat) (i : Nat) : Nat :=
  n - (footprint p[i]! - totalHigh p[i]!)

private structure Action where
  lane : Nat
  anchor : Nat
  other : Option Nat
  deriving Inhabited, DecidableEq, Repr

private def Action.hits (a : Action) (v : Nat) : Bool := a.anchor == v || a.other == some v

private def hitCount (as : List Action) (v : Nat) : Nat := as.countP (fun a => a.hits v)

private def LowAction (a : Action) : Bool := a.other.isNone

private def AnchorStep (vs : List High) (f : Nat → Nat) (as : List Action) (a : Action) : Bool :=
  let x := vs[a.anchor]!
  let free := fun v => x.lane != a.lane &&
    as.all (fun b => b.lane != a.lane || !b.hits v)
  a.lane < 5 && a.anchor < vs.length && free a.anchor &&
  match a.other with
  | none =>
    x.availableLow + as.countP (fun b => b.other.isNone && b.anchor == a.anchor) +
      as.countP (fun b => b.other.isNone && b.lane == a.lane) < f a.lane
  | some w =>
    let y := vs[w]!
    w < vs.length && y.lane != a.lane && (x.lane != y.lane || x.group != y.group) &&
      as.all (fun b => (!b.hits w || b.lane != a.lane) || false) &&
      as.all (fun b => !b.hits w || !b.hits a.anchor)

private def CheckSteps (v : List High) (f : Nat → Nat) : List Action → List Action → Bool
  | _, [] => true
  | pre, a :: as => AnchorStep v f pre a && CheckSteps v f (a :: pre) as

private def GoodHits (v : List High) (as : List Action) : Bool :=
  (List.range v.length).all (fun i => (if v[i]!.size == 3 then 2 else 1) ≤ hitCount as i) &&
    ((List.range v.length).countP (fun i => v[i]!.size == 3 && hitCount as i == 2) ≤ 2)

private def Accept (p : Profile) (as : List Action) : Bool :=
  let vs := highVertices p
  CheckSteps vs (freeLow p (12-vs.length)) [] as && GoodHits vs as

end E19Profile

namespace E19Profile

lemma shape_mem (a : Shape) (hs : a.size = 3 ∨ a.size = 4) (hh : a.high ≤ a.size) :
    a ∈ shapes := by
  obtain ⟨s,h⟩ := a
  simp only at hs hh
  rcases hs with rfl | rfl <;> interval_cases h <;> decide

lemma laneLists_complete (l : Lane) (n s k : Nat)
    (hn : l.length ≤ n) (hs : footprint l ≤ s)
    (hm : ∀ a ∈ l, a ∈ shapes)
    (hk : ∀ a ∈ l, k ≤ a.code)
    (hp : l.Pairwise (fun a b => a.code ≤ b.code)) :
    l ∈ laneLists n s k := by
  induction l generalizing n s k with
  | nil => cases n <;> simp [laneLists]
  | cons a l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ha : a ∈ a :: l := List.mem_cons_self
      have hl : ∀ b ∈ l, b ∈ a :: l := fun _ hb => List.mem_cons_of_mem _ hb
      have h1 := (List.pairwise_cons.mp hp).1
      have h2 := (List.pairwise_cons.mp hp).2
      simp only [footprint, List.map_cons, List.sum_cons] at hs
      simp only [List.length_cons] at hn
      have hmem := ih n (s-a.size) a.code (by omega)
        (by simpa [footprint] using (show (l.map Shape.size).sum ≤ s-a.size by omega))
        (fun b hb => hm b (hl b hb)) h1 h2
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨_,hmem,rfl⟩⟩)
      exact List.mem_filter.mpr ⟨hm a ha, by simp [hk a ha, show a.size ≤ s by omega]⟩

lemma lanes_complete (l : Lane) (h0 : l ≠ []) (hn : l.length ≤ 4)
    (hs : footprint l ≤ 12)
    (hm : ∀ a ∈ l, a ∈ shapes) (hp : l.Pairwise (fun a b => a.code ≤ b.code)) :
    l ∈ lanes :=
  List.mem_filter.mpr ⟨laneLists_complete l 4 12 0 hn hs hm (fun _ _ => Nat.zero_le _) hp,
    by cases l <;> simp_all⟩

private lemma mul_length_le_sum (p : Profile) (c : Nat)
    (h : ∀ b ∈ p, c ≤ cost b) :
    p.length * c ≤ (p.map cost).sum := by
  induction p with
  | nil => simp
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

lemma profiles_complete (p : Profile) (low h m w k : Nat) (q : Bool)
    (hh : (p.map totalHigh).sum = h) (hm : (p.map lowMass).sum ≤ m)
    (hw : (p.map cost).sum ≤ w)
    (hk : ∀ a ∈ p, k ≤ laneKey a)
    (hp : p.Pairwise (fun a b => laneKey a ≤ laneKey b))
    (hcost : p.Pairwise (fun a b => cost a ≤ cost b))
    (hq : q = true ∨ ∃ a ∈ p, hasQuad a = true)
    (hg : ∀ a ∈ p, a ∈ lanes ∧ footprint a - totalHigh a ≤ low) :
    p ∈ profiles low p.length h m w k q := by
  induction p generalizing h m w k q with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hh
    have hq' : q = true := hq.resolve_right (by simp)
    simp [profiles, ← hh,hq']
  | cons a p ih =>
    have ha : a ∈ a :: p := List.mem_cons_self
    have hp' : ∀ b ∈ p, b ∈ a :: p := fun _ hb => List.mem_cons_of_mem _ hb
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hh hm hw ⊢
    have hsum := mul_length_le_sum p (cost a) (List.pairwise_cons.mp hcost).1
    have hh' : (p.map totalHigh).sum = h-totalHigh a := by omega
    have hm' : (p.map lowMass).sum ≤ m-lowMass a := by omega
    have hw' : (p.map cost).sum ≤ w-cost a := by omega
    have hq' : (q || hasQuad a) = true ∨ ∃ a ∈ p, hasQuad a = true := by
      rcases hq with hq | ⟨b,hb,hbq⟩
      · exact Or.inl (by simp [hq])
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl (by simp [hbq])
        · exact Or.inr ⟨_,hb,hbq⟩
    have hlast : (p.length != 0 || (totalHigh a == h && (q || hasQuad a))) = true := by
      cases p with
      | nil => simpa [← hh,hq'.resolve_right (by simp)]
      | cons b p => simp
    have hpred : a ∈ lanes.filter (fun l => k ≤ laneKey l && totalHigh l ≤ h && lowMass l ≤ m &&
      (p.length+1)*cost l ≤ w && footprint l - totalHigh l ≤ low &&
      (p.length != 0 || (totalHigh l == h && (q || hasQuad l)))) := by
      apply List.mem_filter.mpr
      refine ⟨(hg a ha).1,?_⟩
      simp [hk a ha, show totalHigh a ≤ h by omega, show lowMass a ≤ m by omega,
        show (p.length+1)*cost a ≤ w by rw [Nat.add_mul]; omega,
        (hg a ha).2, hlast]
    have hrest := ih (h-totalHigh a) (m-lowMass a) (w-cost a) (laneKey a) (q || hasQuad a)
      hh' hm' hw' (List.pairwise_cons.mp hp).1 (List.pairwise_cons.mp hp).2
      (List.pairwise_cons.mp hcost).2 hq' (fun b hb => hg b (hp' b hb))
    exact List.mem_flatMap.mpr ⟨a,hpred,List.mem_map.mpr ⟨p,hrest,rfl⟩⟩

end E19Profile

namespace E19NineNormalize

open Finset E19Profile E19NineAbsorption
open scoped Classical

private def high (L : Finset Block) := (univ : Block).filter fun x => 8 ≤ degree L x

private def shape (L : Finset Block) (b : Block) : Shape :=
  ⟨b.card,(b ∩ high L).card⟩

private def weight (b : Block) := b.card.choose 2 - 1

private def members (C : Assignment) (i : Fin 5) :=
  (C.filter fun q => q.2 = i).image Prod.fst

private lemma members_iff {C : Assignment} {i : Fin 5} {b : Block} :
    b ∈ members C i ↔ (b,i) ∈ C := by
  constructor
  · intro hb
    obtain ⟨⟨a,j⟩,h,rfl⟩ := mem_image.mp hb
    have ⟨hC,hJ⟩ := mem_filter.mp h
    change j = i at hJ
    subst j
    exact hC
  · intro hb
    exact mem_image.mpr ⟨(b,i),mem_filter.mpr ⟨hb,rfl⟩,rfl⟩

private lemma less_of_lane_key {a b : Lane}
    (ha : a ∈ lanes) (hb : b ∈ lanes) (hle : laneKey a ≤ laneKey b) :
    cost a ≤ cost b := by
  have hcode (a : Lane) (ha : a ∈ lanes) :
      a.foldl (fun acc q => 10*acc+q.code+1) 0 < 10000 := by
    -- This is a closed check on the bounded list of lane shapes.
    have H : lanes.all (fun l =>
        l.foldl (fun acc q => 10*acc+q.code+1) 0 < 10000) = true := by decide +kernel
    simpa using List.all_eq_true.mp H a ha
  have h₁ := hcode a ha
  have h₂ := hcode b hb
  simp only [laneKey] at hle
  omega

private theorem numeric_profile (L : Finset Block) (C : Assignment)
    (hC : Valid L C) (hc : large L ⊆ C.image Prod.fst)
    (hcl : ∀ q ∈ C, q.1 ∈ large L)
    (hne : ∀ i : Fin 5, (members C i).Nonempty)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 12, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (h4 : ∀ b ∈ L, b.card ≤ 4) (hquad : ∃ b ∈ L, b.card = 4)
    (h36 : 36 ≤ L.card) (hfull : ((large L).biUnion id).card = 12) :
    ∃ (ls : List (Fin 5 × List Block)) (p : Profile),
      ls.length = 5 ∧ ls.Pairwise (fun a b => a.1 ≠ b.1) ∧
      (∀ q ∈ ls, q.2.Nodup ∧ q.2.toFinset = members C q.1) ∧
      p = ls.map (fun q => q.2.map (shape L)) ∧ p ∈ casesFor (high L).card := by
  let W : Block := univ \ high L
  let B := large L
  let S := members C
  have hS (i : Fin 5) : S i ⊆ B :=
    fun _ hb => hcl _ (members_iff.mp hb)
  have hdis (i : Fin 5) : (S i : Set Block).PairwiseDisjoint id := by
    intro a ha b hb hab
    exact (hC.2 _ (members_iff.mp ha) _ (members_iff.mp hb)
      (fun e => hab (congrArg Prod.fst e))).2 rfl
  have hSdis : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun b hi hj => ?_
    have hn : (b,i) ≠ (b,j) := fun h => hij (congrArg Prod.snd h)
    exact (hC.2 _ (members_iff.mp hi) _ (members_iff.mp hj) hn).1 rfl
  have hSB : (univ : Finset (Fin 5)).biUnion S = B := by
    apply le_antisymm
    · intro b hb
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact hS i hi
    · intro b hb
      obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp (hc hb)
      exact mem_biUnion.mpr ⟨i,mem_univ _,members_iff.mpr ha⟩
  have hpairH : (B : Set Block).PairwiseDisjoint (fun b => b ∩ high L) := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx8 := (mem_filter.mp (mem_inter.mp hx).2).2
    obtain ⟨hu,_⟩ :=
      E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hfull x hx8
    have hsub : ({a,b} : Finset Block) ⊆ B.filter (fun b => x ∈ b) :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨ha,(mem_inter.mp hx).1⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,(mem_inter.mp hy).1⟩)⟩
    have hle := card_le_card hsub
    rw [card_pair hab] at hle
    change 2 ≤ (B.filter fun b => x ∈ b).card at hle
    change (B.filter fun b => x ∈ b).card = 1 at hu
    omega
  have hHB : B.biUnion (fun b => b ∩ high L) = high L := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,_,hx⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hx).2
    · intro hx
      obtain ⟨b,hb,hxb⟩ := E19H3R1Analytic.mem_support_of_full_support_12 L hfull x
      exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hxb,hx⟩⟩
  have hsH : (∑ b ∈ B, (shape L b).high) = (high L).card := by
    rw [← hHB,card_biUnion hpairH]
    exact sum_congr rfl (fun b _ => by simp [shape])
  have hW : W.card = 12-(high L).card := by
    simp [W,card_sdiff_of_subset (subset_univ _)]
  have hsM : (∑ b ∈ B, (shape L b).mass) ≤ W.card.choose 2 := by
    have he (b : Block) : (shape L b).mass = (b ∩ W).card.choose 2 := by
      have heq : b ∩ W = b \ high L := by ext x; simp [W]
      have hsum := card_sdiff_add_card_inter b (high L)
      have hdiff : b.card - (b ∩ high L).card = (b \ high L).card := by omega
      simp [Shape.mass,shape,heq,hdiff]
    calc (∑ b ∈ B, (shape L b).mass)
        = ∑ b ∈ B, (b ∩ W).card.choose 2 := sum_congr rfl fun b _ => he b
      _ ≤ ∑ b ∈ L, (b ∩ W).card.choose 2 := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ b ∈ L with 2 ≤ (b ∩ W).card, (b ∩ W).card.choose 2 := by
        symm
        apply sum_filter_of_ne
        intro b hb hne
        by_contra! hlt
        exact hne (Nat.choose_eq_zero_of_lt hlt)
      _ = W.card.choose 2 := E19H4Analytic.sum_choose_two_inter L W hlin hcov
  have hsC : (∑ b ∈ B, (shape L b).cost) ≤ 30 := by
    have h1 := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
    change (∑ b ∈ L, weight b) + L.card = 66 at h1
    have h2 : (∑ b ∈ B, (shape L b).cost) ≤ ∑ b ∈ L, weight b :=
      sum_le_sum_of_subset (filter_subset _ _)
    omega
  let blocks (i : Fin 5) :=
    (S i).toList.mergeSort (fun a b => (shape L a).code ≤ (shape L b).code)
  let l (i : Fin 5) := (blocks i).map (shape L)
  let order := (univ : Finset (Fin 5)).toList.mergeSort (fun a b => laneKey (l a) ≤ laneKey (l b))
  let ls := order.map (fun i => (i,blocks i))
  let p := order.map l
  have hmOrder : order.Perm (univ : Finset (Fin 5)).toList :=
    List.mergeSort_perm _ _
  have hlOrder : order.length = 5 := by rw [hmOrder.length_eq,length_toList,card_univ,Fintype.card_fin]
  have hnOrder : order.Nodup := hmOrder.nodup_iff.mpr (nodup_toList _)
  have hmBlocks (i : Fin 5) : (blocks i).Perm (S i).toList := List.mergeSort_perm _ _
  have hnBlocks (i : Fin 5) : (blocks i).Nodup := (hmBlocks i).nodup_iff.mpr (nodup_toList _)
  have hsBlocks (i : Fin 5) : (blocks i).toFinset = S i := by
    ext b
    rw [List.mem_toFinset,(hmBlocks i).mem_iff,mem_toList]
  have hsizes (i : Fin 5) (b : Block) (hb : b ∈ blocks i) : 3 ≤ b.card ∧ b.card ≤ 4 := by
    have hb' := hS i ((hmBlocks i).mem_iff.mp hb |> mem_toList.mp)
    exact ⟨(mem_filter.mp hb').2,h4 b (mem_filter.mp hb').1⟩
  have ofListSum {α : Type} (F : Finset α) (f : α → Nat) :
      (F.toList.map f).sum = ∑ b ∈ F, f b := by
    change (F.val.toList.map f).sum = (F.val.map f).sum
    rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]
  have hsumBlock (i : Fin 5) (f : Block → Nat) :
      ((blocks i).map f).sum = ∑ b ∈ S i, f b := by
    rw [((hmBlocks i).map f).sum_eq, ofListSum]
  have hsumGlobal (g : Shape → Nat) :
      ((p.map fun a => (a.map g).sum)).sum = ∑ b ∈ B, g (shape L b) := by
    let f := fun i : Fin 5 => ((l i).map g).sum
    have hf (i : Fin 5) : f i = ∑ b ∈ S i, g (shape L b) := by
      change (((blocks i).map (shape L)).map g).sum = _
      rw [List.map_map,hsumBlock]
      rfl
    change ((order.map l).map (fun a => (a.map g).sum)).sum = _
    rw [List.map_map]
    change (order.map f).sum = _
    rw [(hmOrder.map f).sum_eq,ofListSum]
    simp_rw [hf]
    rw [← sum_biUnion hSdis,hSB]
  have hBsize (i : Fin 5) : footprint (l i) ≤ 12 := by
    have h1 := (card_le_card (subset_univ ((S i).biUnion id)))
    rw [card_biUnion (hdis i), card_univ, Fintype.card_fin] at h1
    change (((blocks i).map (shape L)).map Shape.size).sum ≤ 12
    simp only [List.map_map,Function.comp_def,shape]
    rw [hsumBlock]
    exact h1
  have hLanes (i : Fin 5) : l i ∈ lanes := by
    refine lanes_complete _ ?_ ?_ (hBsize i) ?_ ?_
    · intro he
      have hs : 0 < (S i).card := (hne i).card_pos
      have hn := (hmBlocks i).length_eq
      rw [length_toList] at hn
      have h0 := congrArg List.length he
      change ((blocks i).map (shape L)).length = 0 at h0
      rw [List.length_map,hn] at h0
      omega
    · have he (xs : List Block) (hh : ∀ b ∈ xs, 3 ≤ b.card) :
          3 * xs.length ≤ (xs.map Finset.card).sum := by
        induction xs with
        | nil => simp
        | cons b ys ih =>
          have hb := hh b List.mem_cons_self
          have hy := ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))
          simp only [List.length_cons,List.map_cons,List.sum_cons]
          omega
      have hr := he (blocks i) (fun b hb => (hsizes i b hb).1)
      have hl := hBsize i
      change (l i).length ≤ 4
      rw [show (l i).length = (blocks i).length by simp [l]]
      simp only [footprint,l,List.map_map,Function.comp_def,shape] at hl
      change ((blocks i).map Finset.card).sum ≤ 12 at hl
      omega
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hb3,hb4⟩ := hsizes i b hb
      exact shape_mem _ (by dsimp [shape]; omega) (card_le_card inter_subset_left)
    · have hsort := List.pairwise_mergeSort
        (le := fun a b : Block => decide ((shape L a).code ≤ (shape L b).code))
        (fun _ _ _ h₁ h₂ => decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
        (fun a b => by simpa using (le_total (shape L a).code (shape L b).code))
        (S i).toList
      simpa [l,blocks,List.pairwise_map] using hsort
  have hLaneLow (i : Fin 5) : footprint (l i) - totalHigh (l i) ≤ W.card := by
    have hd : (S i : Set Block).PairwiseDisjoint (fun b => b ∩ W) :=
      fun a ha b hb hne => (hdis i ha hb hne).mono inter_subset_left inter_subset_left
    have hcard := card_le_card (show (S i).biUnion (fun b => b ∩ W) ⊆ W by
      intro x hx
      obtain ⟨b,_,hxb⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxb).2)
    rw [card_biUnion hd] at hcard
    have he (b : Block) : (b ∩ W).card + (b ∩ high L).card = b.card := by
      have h : b ∩ W = b \ high L := by ext x; simp [W]
      simpa [h] using card_sdiff_add_card_inter b (high L)
    have hs : (∑ b ∈ S i, ((b ∩ W).card + (b ∩ high L).card)) =
        (∑ b ∈ S i, b.card) := sum_congr rfl (fun b _ => he b)
    rw [sum_add_distrib] at hs
    simp only [footprint,totalHigh,l,List.map_map,Function.comp_def,shape,hsumBlock]
    omega
  have ho : p.Pairwise (fun a b => laneKey a ≤ laneKey b) := by
    have hsort := List.pairwise_mergeSort
      (le := fun a b : Fin 5 => decide (laneKey (l a) ≤ laneKey (l b)))
      (fun _ _ _ h₁ h₂ => decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b => by simpa using (le_total (laneKey (l a)) (laneKey (l b))))
      (univ : Finset (Fin 5)).toList
    simpa [p,order,List.pairwise_map] using hsort
  have hall (a : Lane) (ha : a ∈ p) : a ∈ lanes ∧ footprint a - totalHigh a ≤ W.card := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨hLanes i,hLaneLow i⟩
  have hcost : p.Pairwise (fun a b => cost a ≤ cost b) :=
    List.Pairwise.imp_of_mem (fun {a b} ha hb h => less_of_lane_key (hall a ha).1 (hall b hb).1 h) ho
  have hQ : ∃ a ∈ p, hasQuad a = true := by
    obtain ⟨b,hb,h4b⟩ := hquad
    have hbB : b ∈ B := mem_filter.mpr ⟨hb,by omega⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hSB.symm ▸ hbB)
    have hio : i ∈ order := hmOrder.mem_iff.mpr (mem_toList.mpr (mem_univ i))
    refine ⟨l i,List.mem_map_of_mem hio,List.any_eq_true.mpr ⟨shape L b,?_ ,by simp [shape,h4b]⟩⟩
    exact List.mem_map_of_mem ((hmBlocks i).mem_iff.mpr (mem_toList.mpr hi))
  have hlen : p.length = 5 := by simp [p,hlOrder]
  have hpCases : p ∈ casesFor (high L).card := by
    unfold casesFor
    rw [← hlen,← hW]
    apply profiles_complete p W.card (high L).card (W.card.choose 2) 30 0 false
    · exact (hsumGlobal Shape.high).trans hsH
    · exact (hsumGlobal Shape.mass).trans_le hsM
    · exact (hsumGlobal Shape.cost).trans_le hsC
    · exact fun _ _ => Nat.zero_le _
    · exact ho
    · exact hcost
    · exact Or.inr hQ
    · exact hall
  refine ⟨ls,p,by simp [ls,hlOrder],?_,?_,by simp [ls,p,l,List.map_map,Function.comp_def],hpCases⟩
  · simpa [ls,List.pairwise_map] using List.nodup_iff_pairwise_ne.mp hnOrder
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨hnBlocks i,hsBlocks i⟩

end E19NineNormalize


namespace E19NineReplay

open Finset E19Profile
open scoped Classical

open E19NineAbsorption

private def highPoints (L : Finset Block) := (univ : Block).filter fun v => 8 ≤ degree L v

private def lowFree (L : Finset Block) (C : Assignment) (i : Fin 5) :=
  ((univ : Block) \ highPoints L).filter fun v => i ∉ used C v

private structure Model (L : Finset Block) (C : Assignment) (p : Profile) where
  point : Nat → Fin 12
  color : Nat → Fin 5
  color_injective : Set.InjOn color (Set.Iio 5)
  group : Nat → Block
  injective : Set.InjOn point (Set.Iio (highVertices p).length)
  enumerates : ∀ x, x ∈ highPoints L ↔ ∃ i < (highVertices p).length, point i = x
  block : ∀ i < (highVertices p).length,
    group i ∈ large L ∧ point i ∈ group i ∧
    (highVertices p)[i]!.size + degree L (point i) = 12 ∧
    ∀ x, ({point i,x} : Block) ∈ L ↔ x ∉ group i
  actualSize : ∀ i < (highVertices p).length, (highVertices p)[i]!.size = (group i).card
  lowInBlock : ∀ i < (highVertices p).length,
    ((group i) \ highPoints L).card ≤ (highVertices p)[i]!.availableLow
  different : ∀ i < (highVertices p).length, ∀ j < (highVertices p).length,
    ((highVertices p)[i]!.lane ≠ (highVertices p)[j]!.lane ∨
      (highVertices p)[i]!.group ≠ (highVertices p)[j]!.group) → point j ∉ group i
  blocked : ∀ i < (highVertices p).length, ∀ c < 5,
    color c ∈ used C (point i) → c = (highVertices p)[i]!.lane
  freeBound : ∀ c < 5, freeLow p (12-(highVertices p).length) c ≤ (lowFree L C (color c)).card

private lemma insert_valid {L : Finset Block} {C : Assignment} (hC : Valid L C)
    (p : Block × Fin 5) (hp : p.1 ∈ L)
    (compat : ∀ q ∈ C, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    Valid L (insert p C) :=
  ⟨fun q hq => (mem_insert.mp hq).elim (fun h => h.symm ▸ hp) (hC.1 q),
    fun q hq r hr hne => by
      rcases mem_insert.mp hq with e | hq
      · subst q
        rcases mem_insert.mp hr with e | hr
        · exact (hne e.symm).elim
        · exact compat r hr
      · rcases mem_insert.mp hr with e | hr
        · subst r
          exact ⟨(compat q hq).1.symm,fun h => ((compat q hq).2 h.symm).symm⟩
        · exact hC.2 q hq r hr hne⟩

private lemma used_of_mem {C : Assignment} {e : Block} {i : Fin 5} {x : Fin 12}
    (he : (e,i) ∈ C) (hx : x ∈ e) : i ∈ used C x :=
  mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨he,hx⟩,rfl⟩

private def colorOf {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (a : Action) : Fin 5 := m.color a.lane

private def toEntry {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (e : Action × Fin 12) : Block × Fin 5 :=
  ({m.point e.1.anchor,e.2},colorOf m e.1)

private def assignment {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (log : List (Action × Fin 12)) : Assignment :=
  C ∪ log.toFinset.image (toEntry m)

private def GoodRow {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (e : Action × Fin 12) :=
  e.1.lane < 5 ∧ e.1.anchor < (highVertices p).length ∧
  match e.1.other with
  | none => e.2 ∉ highPoints L
  | some n => n < (highVertices p).length ∧ m.point n = e.2

private lemma row_hitting {L : Finset Block} {C : Assignment} {p : Profile}
    {m : Model L C p} {e : Action × Fin 12}
    (he : GoodRow m e) {x : Nat} (hx : x < (highVertices p).length) :
    m.point x ∈ (toEntry m e).1 ↔ e.1.hits x = true := by
  obtain ⟨a,y⟩ := e
  have ha := he.2.1
  have hAnchor : m.point x = m.point a.anchor ↔ x = a.anchor :=
    ⟨m.injective hx ha,congrArg m.point⟩
  have hReal : m.point x ∈ highPoints L := (m.enumerates _).mpr ⟨x,hx,rfl⟩
  have hRow := he.2.2
  change m.point x ∈ ({m.point a.anchor,y} : Block) ↔ a.hits x = true
  simp only [mem_insert,mem_singleton,Action.hits,Bool.or_eq_true,beq_iff_eq]
  rcases eq : a.other with _ | n
  · simp only [eq] at hRow
    have hne : m.point x ≠ y := fun h => hRow (h ▸ hReal)
    simp [hAnchor,hne,eq_comm]
  · have hY : n < (highVertices p).length ∧ m.point n = y := by simpa [eq] using hRow
    rw [← hY.2]
    have ha' : m.point x = m.point n ↔ x = n :=
      ⟨m.injective hx hY.1,congrArg m.point⟩
    simp [hAnchor,ha',eq_comm]

private lemma pair_used_by_log {L : Finset Block} {C : Assignment} {p : Profile}
    (_m : Model L C p) (ρ : List (Action × Fin 12)) (pre : List Action)
    (hρ : ρ.map Prod.fst = pre) (pred : Action → Bool) :
    (((ρ.filter fun a => pred a.1).map Prod.snd).toFinset).card ≤ pre.countP pred := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, ← hρ, List.countP_map]
  exact List.countP_eq_length_filter.symm.le

private lemma absent_if_greedy {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (hC : ∀ q ∈ C, 3 ≤ q.1.card)
    (as : List (Action × Fin 12)) (pre : List Action) (hs : as.map Prod.fst = pre)
    (hgood : ∀ e ∈ as, GoodRow m e) {a : Action}
    (htest : AnchorStep (highVertices p) (freeLow p (12-(highVertices p).length)) pre a = true) :
    ∃ y, ({m.point a.anchor,y} : Block) ∈ L ∧ m.point a.anchor ≠ y ∧ GoodRow m (a,y) ∧
      ∀ t ∈ assignment m as, ({m.point a.anchor,y} : Block) ≠ t.1 ∧
        (colorOf m a = t.2 → Disjoint ({m.point a.anchor,y} : Block) t.1) := by
  let V := highVertices p
  let x := m.point a.anchor
  let B := m.group a.anchor
  let i := colorOf m a
  have htest' := htest
  simp only [AnchorStep, Bool.and_eq_true, decide_eq_true_eq, Bool.and_assoc] at htest'
  obtain ⟨hi,ha,hnd,hfree,hsecond⟩ := htest'
  have hn := m.block a.anchor ha
  have hxHi : x ∈ highPoints L := (m.enumerates _).mpr ⟨a.anchor,ha,rfl⟩
  have hcX : i ∉ used C x := by
    intro h
    have hEq := (m.blocked a.anchor ha a.lane hi h).symm
    exact (show (highVertices p)[a.anchor]!.lane ≠ a.lane from by simpa using hnd) hEq
  have line_eq {e : Action × Fin 12} (he : e ∈ as) (hcol : i = (toEntry m e).2) :
      e.1.lane = a.lane := by
    have hl := (hgood e he).1
    exact m.color_injective hl hi hcol.symm
  have xfree {e : Action × Fin 12} (he : e ∈ as) (hh : i = (toEntry m e).2) :
      x ∉ (toEntry m e).1 := by
    intro hm
    have hat := row_hitting (hgood e he) ha |>.mp hm
    have hmem : e.1 ∈ pre := hs ▸ List.mem_map_of_mem he
    have h := List.all_eq_true.mp hfree e.1 hmem
    simp [line_eq he hh,hat] at h
  have choose :
      ∃ y, y ∉ B ∧ GoodRow m (a,y) ∧ i ∉ used C y ∧
        (∀ e ∈ as, i = (toEntry m e).2 → y ∉ (toEntry m e).1) ∧
        (∀ e ∈ as, ({x,y} : Block) ≠ (toEntry m e).1) := by
    cases hout : a.other with
    | none =>
      have hd :
          V[a.anchor]!.availableLow + pre.countP (fun b => b.other.isNone && b.anchor == a.anchor) +
          pre.countP (fun b => b.other.isNone && b.lane == a.lane) <
          freeLow p (12-V.length) a.lane := by simpa [V,hout] using hsecond
      let P₁ := ((as.filter fun e => e.1.other.isNone && e.1.anchor == a.anchor).map Prod.snd).toFinset
      let P₂ := ((as.filter fun e => e.1.other.isNone && e.1.lane == a.lane).map Prod.snd).toFinset
      let F := (B \ highPoints L) ∪ P₁ ∪ P₂
      have hP₁ := pair_used_by_log m as pre hs (fun b => b.other.isNone && b.anchor == a.anchor)
      have hP₂ := pair_used_by_log m as pre hs (fun b => b.other.isNone && b.lane == a.lane)
      have hsize₁ : P₁.card ≤ _ := hP₁
      have hsize₂ : P₂.card ≤ _ := hP₂
      have hB : (B \ highPoints L).card ≤ V[a.anchor]!.availableLow := m.lowInBlock a.anchor ha
      have hcap := m.freeBound a.lane hi
      change freeLow p (12-V.length) a.lane ≤ (lowFree L C i).card at hcap
      have hF := card_union_le ((B \ highPoints L) ∪ P₁) P₂
      have hF' := card_union_le (B \ highPoints L) P₁
      obtain ⟨y,hy,hyF⟩ := exists_mem_notMem_of_card_lt_card
        (s := F) (t := lowFree L C i) (by unfold F; omega)
      have ⟨hyLow,hyFree⟩ := mem_filter.mp hy
      have hyHi := (mem_sdiff.mp hyLow).2
      have hyB : y ∉ B := fun hb => hyF (mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨hb,hyHi⟩)))
      have hyOther {e : Action × Fin 12} (he : e ∈ as) (hye : y ∈ (toEntry m e).1) :
          e.2 = y ∧ e.1.other = none := by
        have hyne : y ≠ m.point e.1.anchor := fun h =>
          hyHi (h.symm ▸ (m.enumerates _).2 ⟨e.1.anchor,(hgood e he).2.1,rfl⟩)
        have heq : y = e.2 := by simpa [toEntry,hyne] using hye
        have hb := (hgood e he).2.2
        cases hz : e.1.other with
        | none => exact ⟨heq.symm,rfl⟩
        | some n =>
          have hn : n < V.length ∧ m.point n = e.2 := by simpa [hz,V] using hb
          exact (hyHi ((m.enumerates _).2 ⟨n,hn.1,hn.2.trans heq.symm⟩)).elim
      refine ⟨y,hyB,⟨hi,ha,by simpa [hout] using hyHi⟩,hyFree,fun e he hcolor hyemp => ?_,?_⟩
      · have ⟨hy',ho⟩ := hyOther he hyemp
        have hh : y ∈ P₂ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,
          List.mem_filter.mpr ⟨he,by simp [ho,line_eq he hcolor]⟩,hy'⟩)
        exact hyF (mem_union_right _ hh)
      · intro e he heq
        have ⟨hy',ho⟩ := hyOther he (heq ▸ (show y ∈ ({x,y} : Block) by simp))
        have hxa : x = m.point e.1.anchor := by
          have hx' : x ∈ (toEntry m e).1 := heq ▸ (show x ∈ ({x,y} : Block) by simp)
          have hxy : x ≠ y := fun h => hyHi (h ▸ hxHi)
          simpa [toEntry,hy',hxy] using hx'
        have hxa' := m.injective ha (hgood e he).2.1 hxa
        have hh : y ∈ P₁ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,
          List.mem_filter.mpr ⟨he,by simp [ho,hxa']⟩,hy'⟩)
        exact hyF (mem_union_left _ (mem_union_right _ hh))
    | some t =>
      have hspec := hsecond
      simp only [hout, Bool.and_eq_true, decide_eq_true_eq] at hspec
      obtain ⟨ht,hnd',hd,hf',hnp⟩ := hspec
      have hY : m.point t ∉ B := m.different a.anchor ha t ht (by simpa [Bool.or_eq_true] using hd)
      have hcY : i ∉ used C (m.point t) := by
        intro hc
        have hEq := (m.blocked t ht a.lane hi hc).symm
        exact (show (highVertices p)[t]!.lane ≠ a.lane from by simpa using hnd') hEq
      refine ⟨m.point t,hY,⟨hi,ha,by rw [hout]; exact ⟨ht,rfl⟩⟩,hcY,?_,?_⟩
      · intro e he hec hY
        have hh := row_hitting (hgood e he) ht |>.mp hY
        have hmem : e.1 ∈ pre := hs ▸ List.mem_map_of_mem he
        have hh' := List.all_eq_true.mp hf' e.1 hmem
        simp [hh,line_eq he hec] at hh'
      · intro e he heq
        have h1 := row_hitting (hgood e he) ha |>.mp
          (heq ▸ (show x ∈ ({x,m.point t} : Block) by simp))
        have h2 := row_hitting (hgood e he) ht |>.mp
          (heq ▸ (show m.point t ∈ ({x,m.point t} : Block) by simp))
        have hmem : e.1 ∈ pre := hs ▸ List.mem_map_of_mem he
        have hh := List.all_eq_true.mp hnp e.1 hmem
        simp [h1,h2] at hh
  obtain ⟨y,hyB,hyRow,hyFree,hyLog,hyDistinct⟩ := choose
  have hxy : x ≠ y := fun h => hyB (h ▸ hn.2.1)
  refine ⟨y,(hn.2.2.2 y).mpr hyB,hxy,hyRow,fun q hq => ?_⟩
  rcases mem_union.mp hq with hq | hq
  · refine ⟨fun he => ?_,fun he => ?_⟩
    · have hq' := hC q hq
      rw [← he,card_pair hxy] at hq'
      omega
    · refine disjoint_left.mpr fun w hw hwq => ?_
      have hwu : i ∈ used C w := by cases q; subst_vars; exact used_of_mem hq hwq
      rcases mem_insert.mp hw with rfl | hw
      · exact hcX hwu
      · have := mem_singleton.mp hw
        exact hyFree (this ▸ hwu)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    have hei := List.mem_toFinset.mp he
    refine ⟨hyDistinct e hei,fun hcol => disjoint_left.mpr fun w hw hwe => ?_⟩
    rcases mem_insert.mp hw with rfl | hw
    · exact xfree hei hcol hwe
    · have := mem_singleton.mp hw
      exact hyLog e hei hcol (this ▸ hwe)

private lemma residual_le_degree (L : Finset Block) (C : Assignment) (x : Fin 12) :
    rdeg L C x ≤ degree L x := by
  unfold rdeg degree
  rw [show (E19NineAbsorption.residual L C).filter (fun e => x ∈ e) =
    _ from E19FiveColorAbsorption.residual_degree L C x]
  exact card_le_card sdiff_subset

private lemma add_pair_deg {L : Finset Block} {C : Assignment} {e : Block} {i : Fin 5}
    (hL : e ∈ L) (h2 : e.card = 2) (hne : ∀ q ∈ C, e ≠ q.1) (x : Fin 12) :
    rdeg L (insert (e,i) C) x + (if x ∈ e then 1 else 0) = rdeg L C x := by
  have him : e ∉ C.image Prod.fst := by
    intro hh
    obtain ⟨q,hq,he⟩ := mem_image.mp hh
    exact hne q hq he.symm
  have hres : residual L (insert (e,i) C) = (residual L C).erase e := by
    ext b
    simp only [E19NineAbsorption.residual, image_insert, mem_sdiff, mem_insert, mem_erase]
    tauto
  have hfilter : ((residual L C).erase e).filter (fun b => x ∈ b) =
      ((residual L C).filter fun b => x ∈ b).erase e := by ext b; simp only [mem_erase,mem_filter]; tauto
  unfold rdeg
  rw [hres,hfilter]
  by_cases hx : x ∈ e
  · rw [if_pos hx]
    exact card_erase_add_one (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hL,h2⟩,him⟩,hx⟩)
  · have hno : e ∉ (E19NineAbsorption.residual L C).filter (fun b => x ∈ b) :=
      fun h => hx (mem_filter.mp h).2
    rw [if_neg hx,add_zero,erase_eq_of_notMem hno]

private lemma run_steps {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (hC : ∀ q ∈ C, 3 ≤ q.1.card)
    (todo : List Action) (pre : List Action) (log : List (Action × Fin 12))
    (hlog : log.map Prod.fst = pre) (hgood : ∀ e ∈ log, GoodRow m e)
    (hvalid : Valid L (assignment m log))
    (hcounts : ∀ j < (highVertices p).length,
      rdeg L (assignment m log) (m.point j) + hitCount pre j = degree L (m.point j))
    (hstep : CheckSteps (highVertices p) (freeLow p (12-(highVertices p).length)) pre todo = true) :
    ∃ D : Assignment, Valid L D ∧ C ⊆ D ∧
      ∀ j < (highVertices p).length,
        rdeg L D (m.point j) + (hitCount pre j + hitCount todo j) = degree L (m.point j) := by
  induction todo generalizing pre log with
  | nil =>
    exact ⟨assignment m log,hvalid,subset_union_left,by simpa [hitCount] using hcounts⟩
  | cons a as ih =>
    simp only [CheckSteps,Bool.and_eq_true] at hstep
    obtain ⟨ha,has⟩ := hstep
    obtain ⟨y,hy,hne,hrow,hcomp⟩ := absent_if_greedy m hC log pre hlog hgood ha
    let e := ({m.point a.anchor,y} : Block)
    let entry := (e,colorOf m a)
    let log' := (a,y) :: log
    have hnew : assignment m log' = insert entry (assignment m log) := by
      ext q
      simp only [assignment,log',List.toFinset_cons,image_insert,toEntry,entry,e,mem_union,mem_insert]
      tauto
    have hval' : Valid L (assignment m log') := hnew.symm ▸ insert_valid hvalid entry hy hcomp
    have hcounts' (j : Nat) (hj : j < (highVertices p).length) :
        rdeg L (assignment m log') (m.point j) + hitCount (a :: pre) j = degree L (m.point j) := by
      have hrd := add_pair_deg (i := colorOf m a) hy (card_pair hne)
        (fun q hq => (hcomp q hq).1) (m.point j)
      have hs := hcounts j hj
      have hr := row_hitting hrow hj
      have hh : m.point j ∈ e ↔ a.hits j = true := hr
      rw [hnew]
      change rdeg L (insert (e,colorOf m a) (assignment m log)) _ + _ = _
      change rdeg L (insert (e,colorOf m a) (assignment m log)) (m.point j) +
        (if m.point j ∈ e then 1 else 0) = rdeg L (assignment m log) (m.point j) at hrd
      cases hh' : a.hits j with
      | false =>
        have hmem : m.point j ∉ e := fun he => by have := hh.mp he; simp [hh'] at this
        rw [if_neg hmem] at hrd
        simp [hitCount,hh'] at hs ⊢
        omega
      | true =>
        rw [if_pos (hh.mpr hh')] at hrd
        simp only [hitCount,List.countP_cons,hh',ite_true,Nat.add_comm] at hs ⊢
        omega
    obtain ⟨D,hD,hsub,heq⟩ := ih (a::pre) log' (by simp [log',hlog])
      (fun q hq => (List.mem_cons.mp hq).elim (fun he => he.symm ▸ hrow) (hgood q))
      hval' hcounts' has
    refine ⟨D,hD,hsub,fun j hj => ?_⟩
    have hh := heq j hj
    cases he : a.hits j <;> simp [hitCount,List.countP_cons,he] at * <;> omega

private theorem realizes_certificate {L : Finset Block} {C : Assignment} {p : Profile}
    (m : Model L C p) (hvalid : Valid L C) (hc : large L ⊆ C.image Prod.fst)
    (hC : ∀ q ∈ C, 3 ≤ q.1.card)
    (as : List Action) (haccept : Accept p as = true) :
    ∃ D : Assignment, Valid L D ∧ large L ⊆ D.image Prod.fst ∧
      (∀ x, rdeg L D x ≤ 7) ∧ (highTight L D).card ≤ 2 := by
  let V := highVertices p
  simp only [Accept,Bool.and_eq_true,GoodHits] at haccept
  obtain ⟨hstep,hhits₁,hhits₂⟩ := haccept
  have hD0 : assignment m [] = C := by simp [assignment]
  have hr0 (x : Fin 12) : rdeg L C x = degree L x := by
    unfold rdeg degree
    rw [show (E19NineAbsorption.residual L C).filter (fun e => x ∈ e) =
      _ from E19FiveColorAbsorption.residual_degree L C x]
    refine congrArg Finset.card (sdiff_eq_left.mpr ?_)
    rw [disjoint_left]
    intro e he hec
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hec
    have h2 := (mem_filter.mp he).2.1
    have h3 := hC q hq
    omega
  obtain ⟨D,hD,hsub,hcount⟩ := run_steps m hC as [] [] rfl (by simp) (hD0.symm ▸ hvalid)
    (by simp [hitCount,hD0,hr0]) hstep
  refine ⟨D,hD,hc.trans (image_subset_image hsub),fun x => ?_,?_⟩
  · by_cases hx : x ∈ highPoints L
    · obtain ⟨j,hj,rfl⟩ := (m.enumerates x).mp hx
      have hd : V[j]!.size + degree L (m.point j) = 12 := (m.block j hj).2.2.1
      have hh := hcount j hj
      have hn := (mem_filter.mp hx).2
      have h0 := List.all_eq_true.mp hhits₁ j (List.mem_range.mpr hj)
      have h0' : (if V[j]!.size = 3 then 2 else 1) ≤ hitCount as j := by simpa using h0
      have hsize := (mem_filter.mp (m.block j hj).1).2
      have hsize' : 3 ≤ V[j]!.size := by
        exact (m.actualSize j hj).symm ▸ hsize
      have hh' : rdeg L D (m.point j) + hitCount as j = degree L (m.point j) := by
        simpa only [hitCount,List.countP_nil,zero_add] using hh
      split_ifs at h0' <;> omega
    · have hb := residual_le_degree L D x
      have hh : ¬ 8 ≤ degree L x := fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
      omega
  · let pred := fun j => V[j]!.size == 3 && hitCount as j == 2
    let S := ((List.range V.length).filter pred).toFinset
    have hCard : S.card ≤ 2 := by
      have h0 := hhits₂
      change decide ((List.range V.length).countP pred ≤ 2) = true at h0
      exact (List.toFinset_card_le _).trans (by rw [← List.countP_eq_length_filter]; exact of_decide_eq_true h0)
    have hSub : highTight L D ⊆ S.image m.point := by
      intro x hx
      have hd9 := (mem_filter.mp hx).2
      have hr7 := (mem_filter.mp (mem_filter.mp hx).1).2
      change rdeg L D x = 7 at hr7
      have hxH : x ∈ highPoints L := mem_filter.mpr ⟨mem_univ _,by omega⟩
      obtain ⟨j,hj,rfl⟩ := (m.enumerates x).mp hxH
      have hd : V[j]!.size + degree L (m.point j) = 12 := (m.block j hj).2.2.1
      have hh : rdeg L D (m.point j) + hitCount as j = degree L (m.point j) := by
        simpa only [hitCount,List.countP_nil,zero_add] using hcount j hj
      have hpred : pred j = true := by
        have hv : V[j]!.size = 3 := by omega
        have hc : hitCount as j = 2 := by omega
        change (V[j]!.size == 3 && hitCount as j == 2) = true
        rw [hv,hc]
        rfl
      exact mem_image.mpr ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr hj,hpred⟩),rfl⟩
    exact (card_le_card hSub).trans (card_image_le.trans hCard)

end E19NineReplay


namespace E19NineReplay

open Finset E19Profile E19NineAbsorption
open scoped Classical

private theorem color_of_numeric_certificate {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hfull : (large L |>.biUnion id).card = 12)
    {C : Assignment} {p : Profile}
    (m : Model L C p) (hvalid : Valid L C) (hc : large L ⊆ C.image Prod.fst)
    (hC : ∀ q ∈ C, 3 ≤ q.1.card)
    (as : List Action) (haccept : Accept p as = true) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨D,hD,hcover,hbound,htwo⟩ := realizes_certificate m hvalid hc hC as haccept
  exact finish_of_full_assignment hML hsize hlin hcov hfull hD hcover hbound htwo

end E19NineReplay

namespace E19NineReplay

open Finset E19Profile E19NineAbsorption E19NineNormalize
open scoped Classical

private noncomputable def highRows (L : Finset Block) (ls : List (Fin 5 × List Block)) :
    List (High × (Block × Fin 12)) :=
  ls.zipIdx.flatMap fun (q,c) =>
    q.2.zipIdx.flatMap fun (b,g) =>
      (b ∩ highPoints L).toList.map fun x =>
        (⟨c,g,b.card,(b \ highPoints L).card⟩,b,x)

private lemma highRows_profile (L : Finset Block) (ls : List (Fin 5 × List Block)) :
    (highRows L ls).map Prod.fst =
      highVertices (ls.map fun q => q.2.map (shape L)) := by
  simp only [highRows,highVertices,List.zipIdx_map,List.flatMap_map,List.map_flatMap,Prod.map]
  apply List.flatMap_congr
  intro q _
  rcases q with ⟨⟨j,bs⟩,c⟩
  simp only [List.zipIdx_map,List.flatMap_map,List.map_flatMap,Prod.map]
  apply List.flatMap_congr
  intro b _
  rcases b with ⟨b,g⟩
  rw [List.map_map]
  change (List.map (fun _ => (⟨c,g,b.card,(b \ highPoints L).card⟩ : High))
    (b ∩ highPoints L).toList) = List.replicate (shape L b).high
      ⟨c,g,(shape L b).size,(shape L b).size-(shape L b).high⟩
  have he := card_sdiff_add_card_inter b (high L)
  have he' : b.card - (b ∩ high L).card = (b \ high L).card := by omega
  simp [shape, show highPoints L = high L from rfl, he']

private lemma unique_high_block {L : Finset Block}
    (hs : ∀ b ∈ L, 2 ≤ b.card)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Fin 12, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (hf : ((large L).biUnion id).card = 12)
    {x : Fin 12} (hx : x ∈ highPoints L)
    {b d : Block} (hb : b ∈ large L) (hd : d ∈ large L) (hxb : x ∈ b) (hxd : x ∈ d) :
    b = d := by
  have h8 := (mem_filter.mp hx).2
  have h := (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hs hl hc hf x h8).1
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have hb' : b ∈ (large L).filter (fun e => x ∈ e) := mem_filter.mpr ⟨hb,hxb⟩
  have hd' : d ∈ (large L).filter (fun e => x ∈ e) := mem_filter.mpr ⟨hd,hxd⟩
  change (large L).filter (fun b => x ∈ b) = {a} at ha
  rw [ha,mem_singleton] at hb' hd'
  exact hb'.trans hd'.symm

private lemma make_model {L : Finset Block} {C : Assignment}
    (hC : Valid L C) (hcover : large L ⊆ C.image Prod.fst)
    (hcl : ∀ q ∈ C, q.1 ∈ large L)
    (hs : ∀ b ∈ L, 2 ≤ b.card)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Fin 12, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (hf : ((large L).biUnion id).card = 12)
    (ls : List (Fin 5 × List Block))
    (hlen : ls.length = 5) (hcolors : ls.Pairwise (fun a b => a.1 ≠ b.1))
    (hblocks : ∀ q ∈ ls, q.2.Nodup ∧ q.2.toFinset = members C q.1) :
    Nonempty (Model L C (ls.map fun q => q.2.map (shape L))) := by
  let p := ls.map fun q => q.2.map (shape L)
  let R := highRows L ls
  let W : Block := univ \ highPoints L
  let color : Nat → Fin 5 := fun c => (ls[c]!).1
  have hentry {q : Fin 5 × List Block} (hq : q ∈ ls) {b : Block} (hb : b ∈ q.2) :
      (b,q.1) ∈ C :=
    members_iff.mp ((hblocks q hq).2 ▸ List.mem_toFinset.mpr hb)
  have hcolor : Set.InjOn color (Set.Iio 5) := by
    intro i hi j hj he
    have hi' : i < ls.length := hlen.symm ▸ hi
    have hj' : j < ls.length := hlen.symm ▸ hj
    have hn : (ls.map Prod.fst).Nodup := by simpa [List.Nodup,List.pairwise_map] using hcolors
    have h := hn.injective_get (a₁ := ⟨i,by simpa using hi'⟩)
      (a₂ := ⟨j,by simpa using hj'⟩)
    exact congrArg Fin.val (h (by simpa [color,getElem!_pos,hi',hj'] using he))
  have hunique {x : Fin 12} (hx : x ∈ highPoints L)
      {b d : Block} (hb : b ∈ large L) (hd : d ∈ large L) (hxb : x ∈ b) (hxd : x ∈ d) :
      b = d := unique_high_block hs hl hc hf hx hb hd hxb hxd
  have hR : R.map Prod.fst = highVertices p := highRows_profile L ls
  have hRlen : R.length = (highVertices p).length := by
    rw [← hR,List.length_map]
  have hrow {r : High × (Block × Fin 12)} (hr : r ∈ R) :
      r.1.lane < 5 ∧
      (r.2.1,color r.1.lane) ∈ C ∧
      r.2.2 ∈ r.2.1 ∧ r.2.2 ∈ highPoints L ∧
      r.1.size = r.2.1.card ∧ r.1.availableLow = (r.2.1 \ highPoints L).card ∧
      ∃ hc' : r.1.lane < ls.length,
        (ls[r.1.lane]'hc').2[r.1.group]? = some r.2.1 := by
    obtain ⟨⟨q,c⟩,hq,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨b,g⟩,hb,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have ⟨hci,hqval⟩ := List.mem_zipIdx' hq
    have ⟨hgi,hbval⟩ := List.mem_zipIdx' hb
    have hqmem : q ∈ ls := hqval ▸ List.getElem_mem hci
    have hbmem : b ∈ q.2 := hbval ▸ List.getElem_mem hgi
    obtain ⟨hxb,hxH⟩ := mem_inter.mp (mem_toList.mp hx)
    refine ⟨hlen ▸ hci,?_,hxb,hxH,rfl,rfl,hci,?_⟩
    · change (b,ls[c]!.1) ∈ C
      rw [getElem!_pos ls c hci,← hqval]
      exact hentry hqmem hbmem
    · change ls[c].2[g]? = some b
      rw [← hqval,List.getElem?_eq_getElem hgi,← hbval]
  have hnodup : (R.map fun r => r.2.2).Nodup := by
    simp only [R,highRows,List.map_flatMap,List.map_map]
    change (ls.zipIdx.flatMap fun (q,_) => q.2.zipIdx.flatMap fun (b,_) =>
      List.map id (b ∩ highPoints L).toList).Nodup
    simp only [List.map_id]
    apply List.nodup_flatMap.mpr
    constructor
    · rintro ⟨q,c⟩ hq
      have ⟨hci,hqval⟩ := List.mem_zipIdx' hq
      have hqmem : q ∈ ls := hqval ▸ List.getElem_mem hci
      apply List.nodup_flatMap.mpr
      constructor
      · rintro ⟨b,g⟩ _
        exact nodup_toList (b ∩ highPoints L)
      · have hp := (List.nodup_zipIdx_map_snd q.2)
        have hp' : q.2.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
          simpa only [List.Nodup,List.pairwise_map] using hp
        apply hp'.imp_of_mem
        rintro ⟨a,i⟩ ⟨b,j⟩ ha hb hij x hxa hxb
        obtain ⟨hi,hia⟩ := List.mem_zipIdx' ha
        obtain ⟨hj,hjb⟩ := List.mem_zipIdx' hb
        have ha' : a ∈ q.2 := hia ▸ List.getElem_mem hi
        have hb' : b ∈ q.2 := hjb ▸ List.getElem_mem hj
        have ⟨hxa',hx⟩ := mem_inter.mp (mem_toList.mp hxa)
        have hxb' := (mem_inter.mp (mem_toList.mp hxb)).1
        have he := hunique hx (hcl _ (hentry hqmem ha')) (hcl _ (hentry hqmem hb')) hxa' hxb'
        exact hij (congrArg Fin.val ((hblocks q hqmem).1.injective_get
          (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (hia.symm.trans (he.trans hjb))))
    · have hp := (List.nodup_zipIdx_map_snd ls)
      have hp' : ls.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
        simpa only [List.Nodup,List.pairwise_map] using hp
      apply hp'.imp_of_mem
      rintro ⟨q,i⟩ ⟨r,j⟩ hq hr hij x hxq hxr
      obtain ⟨⟨a,u⟩,ha,hxa⟩ := List.mem_flatMap.mp hxq
      obtain ⟨⟨b,v⟩,hb,hxb⟩ := List.mem_flatMap.mp hxr
      obtain ⟨hi,hiq⟩ := List.mem_zipIdx' hq
      obtain ⟨hj,hjr⟩ := List.mem_zipIdx' hr
      obtain ⟨hu,hua⟩ := List.mem_zipIdx' ha
      obtain ⟨hv,hvb⟩ := List.mem_zipIdx' hb
      have hqmem : q ∈ ls := hiq ▸ List.getElem_mem hi
      have hrmem : r ∈ ls := hjr ▸ List.getElem_mem hj
      have hamem : a ∈ q.2 := hua ▸ List.getElem_mem hu
      have hbmem : b ∈ r.2 := hvb ▸ List.getElem_mem hv
      have haq := hentry hqmem hamem
      have hbr := hentry hrmem hbmem
      have hne : q.1 ≠ r.1 := by
        intro h
        have hi5 : i < 5 := hlen ▸ hi
        have hj5 : j < 5 := hlen ▸ hj
        apply hij (hcolor hi5 hj5 ?_)
        change ls[i]!.1 = ls[j]!.1
        rw [getElem!_pos ls i hi,getElem!_pos ls j hj,← hiq,← hjr]
        exact h
      have ⟨hxa',hx⟩ := mem_inter.mp (mem_toList.mp hxa)
      have hxb' := (mem_inter.mp (mem_toList.mp hxb)).1
      exact (hC.2 _ haq _ hbr (fun he => hne (congrArg Prod.snd he))).1
        (hunique hx (hcl _ haq) (hcl _ hbr) hxa' hxb')
  have hpoints : (R.map fun r => r.2.2).toFinset = highPoints L := by
    ext x
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact (hrow hr).2.2.2.1
    · intro hx
      obtain ⟨b,hb,hxb⟩ := E19H3R1Analytic.mem_support_of_full_support_12 L hf x
      obtain ⟨⟨a,i⟩,hai,rfl⟩ := mem_image.mp (hcover hb)
      have hi : i ∈ ls.map Prod.fst := by
        have hnd : (ls.map Prod.fst).Nodup := by simpa [List.Nodup,List.pairwise_map] using hcolors
        have hh : (ls.map Prod.fst).toFinset.card = 5 := by simp [List.toFinset_card_of_nodup hnd,hlen]
        have he : (ls.map Prod.fst).toFinset = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by simp [hh])
        exact List.mem_toFinset.mp (he ▸ mem_univ i)
      obtain ⟨q,hq,hqi⟩ := List.mem_map.mp hi
      have ham : a ∈ q.2 := List.mem_toFinset.mp ((hblocks q hq).2.symm ▸
        members_iff.mpr (hqi.symm ▸ hai))
      obtain ⟨c,hc',hq'⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨g,hg,ha'⟩ := List.mem_iff_getElem.mp ham
      refine ⟨(⟨c,g,a.card,(a \ highPoints L).card⟩,a,x),?_,rfl⟩
      refine List.mem_flatMap.mpr ⟨(q,c), List.mem_zipIdx_iff_getElem?.mpr ?_,?_⟩
      · simp [List.getElem?_eq_getElem hc',hq']
      refine List.mem_flatMap.mpr ⟨(a,g), List.mem_zipIdx_iff_getElem?.mpr ?_,?_⟩
      · simp [List.getElem?_eq_getElem hg,ha']
      exact List.mem_map.mpr ⟨x,mem_toList.mpr (mem_inter.mpr ⟨hxb,hx⟩),rfl⟩
  have hcard : (highVertices p).length = (highPoints L).card := by
    rw [← hRlen, ← hpoints,List.toFinset_card_of_nodup hnodup,List.length_map]
  let row (i : Nat) := R[i]!
  have hrMem (i : Nat) (hi : i < (highVertices p).length) : row i ∈ R := by
    have hi' := hRlen.symm ▸ hi
    simpa only [row,getElem!_pos R i hi'] using List.getElem_mem hi'
  have hrShape (i : Nat) (hi : i < (highVertices p).length) :
      (row i).1 = (highVertices p)[i]! := by
    have hi' := hRlen.symm ▸ hi
    rw [← hR]
    simp [row,getElem!_pos,hi']
  refine ⟨{
    color := color
    color_injective := hcolor
    point := fun i => (row i).2.2
    group := fun i => (row i).2.1
    injective := ?_
    enumerates := ?_
    block := ?_
    actualSize := ?_
    lowInBlock := ?_
    different := ?_
    blocked := ?_
    freeBound := ?_ }⟩
  · intro i hi j hj he
    have hi' : i < R.length := hRlen.symm ▸ hi
    have hj' : j < R.length := hRlen.symm ▸ hj
    exact congrArg Fin.val (hnodup.injective_get (a₁ := ⟨i,by simpa using hi'⟩)
      (a₂ := ⟨j,by simpa using hj'⟩) (by simpa [row,getElem!_pos,hi',hj'] using he))
  · intro x
    rw [← hpoints,List.mem_toFinset,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,he⟩
      have hi' : i < R.length := by simpa using hi
      exact ⟨i,hRlen ▸ hi',by simpa [row,getElem!_pos,hi'] using he⟩
    · rintro ⟨i,hi,he⟩
      have hi' := hRlen.symm ▸ hi
      exact ⟨i,by simpa using hi',by simpa [row,getElem!_pos,hi'] using he⟩
  · intro i hi
    obtain ⟨_,hq,hxb,hx,hsz,_,_⟩ := hrow (hrMem i hi)
    have hb := hcl _ hq
    have h8 := (mem_filter.mp hx).2
    have hd := (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hs hl hc hf _ h8).2 _ hb hxb
    refine ⟨hb,hxb,by rw [← hrShape i hi,hsz]; exact hd,?_⟩
    intro y
    let x := (row i).2.2
    let b := (row i).2.1
    change b ∈ large L at hb
    change x ∈ b at hxb
    change x ∈ highPoints L at hx
    change ({x,y} : Block) ∈ L ↔ y ∉ b
    constructor
    · intro he hy
      by_cases hxy : x = y
      · have := hs _ he
        simp [hxy] at this
      · have hn : ({x,y} : Block) ≠ b := by
          have := (mem_filter.mp hb).2
          intro h
          rw [← h,card_pair hxy] at this
          omega
        have hsub : ({x,y} : Block) ⊆ ({x,y} : Block) ∩ b := by
          intro w hw
          exact mem_inter.mpr ⟨hw,(mem_insert.mp hw).elim
            (fun h => h.symm ▸ hxb) (fun h => (mem_singleton.mp h).symm ▸ hy)⟩
        have ht := card_le_card hsub
        rw [card_pair hxy] at ht
        have := hl _ he _ (mem_filter.mp hb).1 hn
        omega
    · intro hy
      have hxy : x ≠ y := fun he => hy (he ▸ hxb)
      obtain ⟨e,he,hxe,hye⟩ := hc x y hxy
      by_cases he2 : e.card = 2
      · have heq : ({x,y} : Block) = e :=
          eq_of_subset_of_card_le
            (insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr hye⟩)
            (by rw [he2,card_pair hxy])
        exact heq.symm ▸ he
      · have heB : e ∈ large L := mem_filter.mpr ⟨he,by have := hs e he; omega⟩
        exact (hy (hunique hx heB hb hxe hxb ▸ hye)).elim
  · intro i hi
    rw [← hrShape i hi]
    exact (hrow (hrMem i hi)).2.2.2.2.1
  · intro i hi
    rw [← hrShape i hi]
    exact (hrow (hrMem i hi)).2.2.2.2.2.1.symm.le
  · intro i hi j hj hne hx
    rw [← hrShape i hi,← hrShape j hj] at hne
    obtain ⟨hi5,hiC,_,_,_,_,hri⟩ := hrow (hrMem i hi)
    obtain ⟨hj5,hjC,hxj,hxH,_,_,hrj⟩ := hrow (hrMem j hj)
    have hEq := hunique hxH (hcl _ hiC) (hcl _ hjC) hx hxj
    have hpair : ((row i).2.1,color (row i).1.lane) =
        ((row j).2.1,color (row j).1.lane) := by
      by_contra hn
      exact (hC.2 _ hiC _ hjC hn).1 hEq
    have hLane := hcolor hi5 hj5 (congrArg Prod.snd hpair)
    have hGroup : (row i).1.group = (row j).1.group := by
      obtain ⟨hic,hei⟩ := hri
      obtain ⟨hjc,hej⟩ := hrj
      let bs := (ls[(row i).1.lane]'hic).2
      have heq : (ls[(row j).1.lane]'hjc).2 = bs := by
        have hh (k : Nat) (hk : k < ls.length) : ls[k]? = some ls[k] :=
          List.getElem?_eq_getElem hk
        have hhj := (hh _ hjc).symm.trans ((congrArg (fun k => ls[k]?) hLane).symm.trans (hh _ hic))
        exact congrArg Prod.snd (Option.some.inj hhj)
      rw [heq] at hej
      have hdup := (hblocks _ (List.getElem_mem hic)).1
      have he : bs[(row i).1.group]? = bs[(row j).1.group]? := hei.trans (congrArg some hEq) |>.trans hej.symm
      by_contra hn
      have hlt (k : Nat) (a : Block) (hk : bs[k]? = some a) : k < bs.length := by
        by_contra! hge
        simp [List.getElem?_eq_none hge] at hk
      rcases lt_or_gt_of_ne hn with hij | hji
      · exact (List.nodup_iff_getElem?_ne_getElem?.mp hdup _ _ hij (hlt _ _ hej)) he
      · exact (List.nodup_iff_getElem?_ne_getElem?.mp hdup _ _ hji (hlt _ _ hei)) he.symm
    exact hne.elim (fun h => h hLane) (fun h => h hGroup)
  · intro i hi c hc5 hu
    rw [← hrShape i hi]
    obtain ⟨hi5,hiC,hxb,hxH,_,_,_⟩ := hrow (hrMem i hi)
    obtain ⟨⟨b,k⟩,hk,he⟩ := mem_image.mp hu
    change k = color c at he
    subst k
    obtain ⟨hbC,hxb'⟩ := mem_filter.mp hk
    have hEq := hunique hxH (hcl _ hbC) (hcl _ hiC) hxb' hxb
    have hk : color c = color (row i).1.lane := by
      by_contra hn
      exact (hC.2 _ hbC _ hiC (fun h => hn (congrArg Prod.snd h))).1 hEq
    exact hcolor hc5 hi5 hk
  · intro c hc5
    have hci : c < ls.length := hlen.symm ▸ hc5
    let q := ls[c]'hci
    have hq : q ∈ ls := List.getElem_mem _
    have hpc : p[c]! = q.2.map (shape L) := by simp [p,q,hci]
    have hcol : color c = q.1 := congrArg Prod.fst (getElem!_pos ls c hci)
    let Z := q.2.toFinset.biUnion (fun b => b ∩ W)
    have hsub : Z ⊆ W := fun x hx => by
      obtain ⟨b,_,hxb⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxb).2
    have hfree : lowFree L C (color c) = W \ Z := by
      ext x
      change x ∈ W.filter (fun y => color c ∉ used C y) ↔ x ∈ W \ Z
      simp only [mem_filter,hcol]
      change (x ∈ W ∧ q.1 ∉ used C x) ↔ x ∈ W \ Z
      rw [show x ∈ W \ Z ↔ x ∈ W ∧ x ∉ Z from mem_sdiff]
      apply and_congr_right
      intro hx
      apply not_congr
      constructor
      · intro hu
        obtain ⟨⟨b,k⟩,hbk,he⟩ := mem_image.mp hu
        change k = q.1 at he
        subst k
        obtain ⟨hbC,hxb⟩ := mem_filter.mp hbk
        exact mem_biUnion.mpr ⟨b,(hblocks q hq).2.symm ▸ members_iff.mpr hbC,
          mem_inter.mpr ⟨hxb,hx⟩⟩
      · intro hu
        obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hu
        exact used_of_mem (hentry hq (List.mem_toFinset.mp hb)) (mem_inter.mp hxb).1
    have hz : Z.card ≤ ∑ b ∈ q.2.toFinset, (b ∩ W).card := card_biUnion_le
    have hsum (f : Block → Nat) : (q.2.map f).sum = ∑ b ∈ q.2.toFinset, f b := by
      have hm : (q.2.toFinset).val = (q.2 : Multiset Block) :=
        (List.toFinset_val _).trans (congrArg (fun xs : List Block => (xs : Multiset Block)) (List.dedup_eq_self.mpr (hblocks q hq).1))
      change (q.2.map f).sum = ((q.2.toFinset).val.map f).sum
      rw [hm,Multiset.map_coe,Multiset.sum_coe]
    have hsplit (b : Block) : (b ∩ W).card + (b ∩ high L).card = b.card := by
      have he : b ∩ W = b \ high L := by ext x; simp [W,highPoints,high]
      simpa [he] using card_sdiff_add_card_inter b (high L)
    have hsum' : (∑ b ∈ q.2.toFinset, (b ∩ W).card) +
        (∑ b ∈ q.2.toFinset, (b ∩ high L).card) = ∑ b ∈ q.2.toFinset, b.card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun b _ => hsplit b)
    have hw : W.card = 12-(highVertices p).length := by
      simp [W,card_sdiff_of_subset (subset_univ _),hcard]
    change freeLow p (12-(highVertices p).length) c ≤ (lowFree L C (color c)).card
    rw [hfree, card_sdiff_of_subset hsub, ← hw]
    unfold freeLow
    rw [hpc]
    simp only [footprint,totalHigh,List.map_map,Function.comp_apply,shape,hsum]
    omega

end E19NineReplay

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

open Finset E19Profile E19NineAbsorption E19NineNormalize E19NineReplay
open scoped Classical

/-- Lane-key tuples that require the actual incidence of low points. -/
private def narrowCases : List (Nat × List Nat) :=
  [(1,[20001,20002,60111,60111,90115]),
   (1,[20001,20002,60111,60111,120155]),
   (1,[20001,20002,60111,90115,90115]),
   (1,[20001,40012,60111,60111,90115]),
   (1,[20001,40012,60111,60111,120155]),
   (1,[20001,40012,60111,90115,90115]),
   (1,[20001,60111,60111,60111,70025]),
   (1,[20001,60111,60111,60111,90125]),
   (1,[20001,60111,60111,60112,90115]),
   (1,[20001,60111,60111,70025,90115]),
   (1,[20002,40011,60111,60111,90115]),
   (1,[20002,40011,60111,60111,120155]),
   (1,[20002,40011,60111,90115,90115]),
   (1,[20002,50005,60111,60111,60111]),
   (1,[20002,50005,60111,60111,90115]),
   (1,[20002,60111,60111,60111,70015]),
   (1,[20002,60111,60111,60111,90115]),
   (1,[20002,60111,60111,60111,100055]),
   (1,[20002,60111,60111,70015,90115]),
   (1,[40011,40012,60111,60111,90115]),
   (1,[40011,60111,60111,60111,70025]),
   (1,[40012,50005,60111,60111,60111]),
   (1,[40012,50005,60111,60111,90115]),
   (1,[40012,60111,60111,60111,70015]),
   (1,[50005,60111,60111,60111,60112]),
   (1,[50005,60111,60111,60111,70025]),
   (1,[50006,60111,60111,60111,60111]),
   (2,[20001,20003,60111,60111,90115]),
   (2,[20001,20003,60111,60111,100055]),
   (2,[20001,20003,60111,90115,90115]),
   (2,[20001,20003,60111,90115,100055]),
   (2,[20001,40013,60111,60111,90115]),
   (2,[20001,40013,60111,60111,100055]),
   (2,[20001,40013,60111,90115,90115]),
   (2,[20001,60111,60111,60111,70035]),
   (2,[20001,60111,60111,60111,90135]),
   (2,[20001,60111,60111,60113,90115]),
   (2,[20001,60111,60111,60113,100055]),
   (2,[20001,60111,60111,70035,90115]),
   (2,[20002,60111,60111,60111,90116]),
   (2,[20002,60111,60111,60111,90125]),
   (2,[20002,60111,60111,60112,90115]),
   (2,[20002,60111,60111,60112,100055]),
   (2,[20003,40011,60111,60111,90115]),
   (2,[20003,40011,60111,60111,100055]),
   (2,[20003,40011,60111,90115,90115]),
   (2,[20003,50005,60111,60111,60111]),
   (2,[20003,50005,60111,60111,90115]),
   (2,[20003,50005,60111,60111,100055]),
   (2,[20003,60111,60111,60111,70015]),
   (2,[20003,60111,60111,60111,90115]),
   (2,[20003,60111,60111,60111,100055]),
   (2,[20003,60111,60111,70015,70015]),
   (2,[20003,60111,60111,70015,90115]),
   (2,[40011,40013,60111,60111,90115]),
   (2,[40011,40013,60111,60111,100055]),
   (2,[40011,60111,60111,60111,70035]),
   (2,[40013,50005,60111,60111,60111]),
   (2,[40013,50005,60111,60111,90115]),
   (2,[40013,60111,60111,60111,70015]),
   (2,[40013,60111,60111,70015,70015]),
   (2,[40022,60111,60111,60111,70015]),
   (2,[50005,60111,60111,60111,60113]),
   (2,[50005,60111,60111,60111,70035]),
   (2,[50007,60111,60111,60111,60111]),
   (2,[50007,60111,60111,60111,70015]),
   (3,[20001,20001,60111,60111,70045]),
   (3,[20001,20001,60111,60111,90145]),
   (3,[20001,20001,60111,60111,120455]),
   (3,[20001,20004,50005,60111,60111]),
   (3,[20001,20004,60111,60111,70015]),
   (3,[20001,20004,60111,60111,100055]),
   (3,[20001,20004,60111,70015,100055]),
   (3,[20001,20004,60111,100055,100055]),
   (3,[20001,40011,60111,60111,70045]),
   (3,[20001,40011,60111,60111,90145]),
   (3,[20001,40014,50005,60111,60111]),
   (3,[20001,40014,60111,60111,70015]),
   (3,[20001,40014,60111,60111,100055]),
   (3,[20001,40014,60111,70015,100055]),
   (3,[20001,50005,60111,60111,60114]),
   (3,[20001,50005,60111,60111,70045]),
   (3,[20001,50005,60111,60111,81114]),
   (3,[20001,50005,60111,60111,90145]),
   (3,[20001,60111,60111,60111,70045]),
   (3,[20001,60111,60111,60114,70015]),
   (3,[20001,60111,60111,70015,70045]),
   (3,[20003,60111,60111,60111,90116]),
   (3,[20003,60111,60111,60111,100056]),
   (3,[20003,60111,60111,60112,70015]),
   (3,[20003,60111,60111,70015,90116]),
   (3,[20004,40011,40011,60111,100055]),
   (3,[20004,40011,50005,60111,60111]),
   (3,[20004,40011,60111,60111,70015]),
   (3,[20004,40011,60111,60111,100055]),
   (3,[20004,40011,60111,70015,70015]),
   (3,[20004,40011,60111,70015,100055]),
   (3,[20004,50005,50005,60111,60111]),
   (3,[20004,50005,60111,60111,60111]),
   (3,[20004,50005,60111,60111,70015]),
   (3,[20004,50005,60111,60111,100055]),
   (3,[20004,50005,60111,70015,100055]),
   (3,[20004,60111,60111,60111,70015]),
   (3,[20004,60111,60111,70015,70015]),
   (3,[20004,60111,70015,70015,70015]),
   (3,[20004,70015,70015,70015,70015]),
   (3,[40011,40011,40014,60111,100055]),
   (3,[40011,40011,60111,60111,70045]),
   (3,[40011,40014,50005,60111,60111]),
   (3,[40011,40014,60111,60111,70015]),
   (3,[40011,40014,60111,70015,70015]),
   (3,[40011,50005,60111,60111,60114]),
   (3,[40011,50005,60111,60111,70045]),
   (3,[40011,50008,60111,60111,60111]),
   (3,[40011,60111,60111,60111,70018]),
   (3,[40014,50005,50005,60111,60111]),
   (3,[40014,50005,60111,60111,60111]),
   (3,[40014,50005,60111,60111,70015]),
   (3,[50005,50005,60111,60111,60114]),
   (3,[50005,50005,60111,60111,70045]),
   (3,[50008,60111,60111,60111,60111]),
   (3,[50008,60111,60111,60111,70015])]

private def Refines (h : Nat) (p : Profile) : Prop :=
  (h,p.map laneKey) ∈ narrowCases

/-- Verify the abstract matching witnesses for the profiles outside the refinement list. -/
def H1 : Prop :=
  ∀ h : Nat, 1 ≤ h → h ≤ 12 → ∀ p ∈ casesFor h, Refines h p ∨ ∃ as, Accept p as = true

/-- Verify the two-tight-point certificate on the layouts of the remaining profiles. -/
def H2 : Prop :=
  ∀ (L : Finset Block) (C : Assignment) (ls : List (Fin 5 × List Block)),
    (∀ b ∈ L, 2 ≤ b.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x y : Fin 12, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) →
    ((large L).biUnion id).card = 12 →
    Valid L C → large L ⊆ C.image Prod.fst → (∀ q ∈ C, q.1 ∈ large L) →
    ls.length = 5 → ls.Pairwise (fun a b => a.1 ≠ b.1) →
    (∀ q ∈ ls, q.2.Nodup ∧ q.2.toFinset = members C q.1) →
    (ls.map fun q => q.2.map (shape L)) ∈ casesFor (high L).card →
    Refines (high L).card (ls.map fun q => q.2.map (shape L)) →
    (∃ c : ↑(large L) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨
    ∃ D : Assignment, Valid L D ∧ large L ⊆ D.image Prod.fst ∧
      (∀ x : Fin 12, rdeg L D x ≤ 7) ∧ (highTight L D).card ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h₁ h₂ L M hsetup hpeeled h9
  obtain ⟨hsize,hlin,hcov,h4,hquad,h36,_,_,hfull,hnoFour,hfive,_⟩ := hsetup
  obtain ⟨hML,_,_⟩ := hpeeled
  obtain ⟨col,hcol⟩ := hfive
  let C : Assignment := (univ : Finset ↑(large L)).image fun b => (b.1,col b)
  have hci {b : Block} {i : Fin 5} (h : (b,i) ∈ C) :
      ∃ a : ↑(large L), a.1 = b ∧ col a = i := by
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    exact ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  have hcl : ∀ q ∈ C, q.1 ∈ large L := by
    rintro ⟨b,i⟩ hb
    obtain ⟨a,he,_⟩ := hci hb
    exact he ▸ a.2
  have hC : Valid L C := by
    refine ⟨fun q hq => (mem_filter.mp (hcl q hq)).1,?_⟩
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb hn
    obtain ⟨a',rfl,rfl⟩ := hci ha
    obtain ⟨b',rfl,rfl⟩ := hci hb
    have hn' : a' ≠ b' := fun he => hn (by rw [he])
    refine ⟨fun h => hn' (Subtype.ext h), fun hh => ?_⟩
    by_contra hdis
    exact hcol a' b' hn' (not_disjoint_iff_nonempty_inter.mp hdis) hh
  have hcover : large L ⊆ C.image Prod.fst := by
    intro b hb
    let a : ↑(large L) := ⟨b,hb⟩
    exact mem_image.mpr ⟨(b,col a),mem_image.mpr ⟨a,mem_univ _,rfl⟩,rfl⟩
  have hne (i : Fin 5) : (members C i).Nonempty := by
    by_contra he
    have hm : ∀ b : ↑(large L), col b ≠ i := by
      intro b hb
      exact he ⟨b.1,members_iff.mpr (mem_image.mpr ⟨b,mem_univ _,by simp [hb]⟩)⟩
    have hs (b : ↑(large L)) : ∃ j : Fin 4, i.succAbove j = col b :=
      Fin.exists_succAbove_eq (hm b)
    choose small hsmall using hs
    apply hnoFour
    exact ⟨small,fun a b hab hmeet heq =>
      hcol a b hab hmeet ((hsmall a).symm.trans ((congrArg i.succAbove heq).trans (hsmall b)))⟩
  obtain ⟨ls,p,hlen,hcolors,hblocks,rfl,hp⟩ :=
    numeric_profile L C hC hcover hcl hne hsize hlin hcov h4 hquad h36 hfull
  have hpos : 1 ≤ (high L).card := by
    obtain ⟨x,hx⟩ := h9
    have hh : 9 ≤ degree L x := hx ▸ card_le_card (filter_subset_filter _ hML)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have hle : (high L).card ≤ 12 := by simpa using card_le_univ (high L)
  rcases h₁ (high L).card hpos hle _ hp with href | ⟨as,has⟩
  · rcases h₂ L C ls hsize hlin hcov hfull hC hcover hcl hlen hcolors hblocks hp href
      with hfour | ⟨D,hD,hcoverD,hdeg,hT⟩
    · exact (hnoFour hfour).elim
    · exact finish_of_full_assignment hML hsize hlin hcov hfull hD hcoverD hdeg hT
  · obtain ⟨m⟩ := make_model hC hcover hcl hsize hlin hcov hfull ls hlen hcolors hblocks
    exact color_of_numeric_certificate hML hsize hlin hcov hfull m hC hcover
      (fun q hq => (mem_filter.mp (hcl q hq)).2) as has

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
