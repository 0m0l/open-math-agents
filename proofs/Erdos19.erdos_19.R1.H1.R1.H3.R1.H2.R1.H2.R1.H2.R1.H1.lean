import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`:
Proves exact `|S3*| = n + 2` `n`-colorability via Non-Uniform Fisher + disjoint-pair/triple dichotomy,
greedily peels `L_{≥3} \ S3*`, then extends to `L_2` via maximal High-Slack core `E*` (Subcubic or Bipartite Galvin). -/

open scoped Classical

namespace E19Agent9

/- ## Section 1: Vizing's Edge-Coloring Theorem -/

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3

/-- **Vizing's edge-coloring theorem**: any simple graph `E` on `Fin n` (represented as a finset
of 2-element finsets) with maximum degree `≤ D` admits a proper `(D + 1)`-edge-coloring. -/
private theorem vizing_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (D : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ D) :
    ∃ c : E → Fin (D + 1), ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  have hmain : ∀ E' : Finset (Finset (Fin n)), (∀ e ∈ E', e.card = 2) →
      (∀ v : Fin n, (E'.filter (fun e => v ∈ e)).card ≤ D) →
      ∃ col : Fin n → Fin n → Option (Fin (D + 1)),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E') ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro E'
    induction E' using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ E'' he₀ ih =>
      intro h2' hdeg'
      have h2'' : ∀ e ∈ E'', e.card = 2 := fun e he => h2' e (Finset.mem_insert_of_mem he)
      have hdeg'' : ∀ v : Fin n, (E''.filter (fun e => v ∈ e)).card ≤ D := fun v =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hdeg' v)
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih h2'' hdeg''
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2' e₀ (Finset.mem_insert_self _ _))
      subst he₀eq
      have hex_free : ∀ x : Fin n, ∃ γ : Fin (D + 1), ∀ z, col x z ≠ some γ := by
        intro x
        let used : Finset (Fin (D + 1)) :=
          (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
        have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
          let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
          have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
            intro γ hγ
            rw [Finset.mem_biUnion] at hγ ⊢
            obtain ⟨z, _, hz⟩ := hγ
            refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
            cases hcz : col x z with
            | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
            | some _ => rfl
          have h1 : used.card ≤ nbrs.card := by
            refine (Finset.card_le_card hsub).trans ?_
            calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
                ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin (D + 1))) | some γ => {γ}).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
                refine Finset.sum_le_sum fun z _ => ?_
                cases col x z <;> simp
              _ = nbrs.card := by simp
          have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
            refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
            · intro z hz
              have hs := (Finset.mem_filter.mp hz).2
              exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
            · intro z₁ hz₁ z₂ hz₂ heq
              dsimp only at heq
              have hne1 : x ≠ z₁ := by
                intro h; subst h
                have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
              have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
              exact hz1m.resolve_left hne1.symm
          exact h1.trans h2n
        have hlt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := hdeg'' x; omega
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨γ, fun z hz => hγ ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩
      -- Pick a maximal Vizing fan at u starting from v₀
      let FanP : ℕ → Prop := fun k =>
        ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
          (∀ i : Fin (k + 1), f i ≠ u) ∧
          ∀ i : Fin k, ∃ γ : Fin (D + 1), col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
      have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
        fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
      have hFan_bd : ∀ k, FanP k → k < n := by
        rintro k ⟨f, _, hfinj, _, _⟩
        have hle := Fintype.card_le_of_injective f hfinj
        simp only [Fintype.card_fin] at hle; omega
      let validKs : Finset ℕ := (Finset.range n).filter FanP
      have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
      let k := validKs.max' hne_ks
      have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
      have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
      have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
        Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
      obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
      obtain ⟨β, hβk⟩ := hex_free (f (Fin.last k))
      by_cases hβu : ∀ z, col u z ≠ some β
      · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
      · push Not at hβu
        obtain ⟨w, hwβ⟩ := hβu
        -- By maximality of k, w must lie in the range of f
        have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
          by_contra hno
          push Not at hno
          have hwu : w ≠ u := by
            intro h; subst h
            have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
          let f' : Fin (k + 2) → Fin n := fun i =>
            if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
          have hFan_succ : FanP (k + 1) := by
            refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
            · intro a b hab
              dsimp only [f'] at hab
              by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
              · rw [dif_pos ha, dif_pos hb] at hab
                have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
                exact Fin.ext hveq
              · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
              · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
              · exact Fin.ext (by omega)
            · intro i; dsimp only [f']; split_ifs with hi
              · exact hfne ⟨i.val, hi⟩
              · exact hwu
            · intro i
              by_cases hik : i.val < k
              · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
                  dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
                have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
                  dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
                rw [h1, h2]; exact hfan ⟨i.val, hik⟩
              · have hik' : i.val = k := by omega
                have h1 : f' i.succ = w := by
                  dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
                have h2 : f' i.castSucc = f (Fin.last k) := by
                  dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
                  congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
                rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
          have := hk_max (k + 1) hFan_succ; omega
        obtain ⟨j, rfl⟩ := hw_in_f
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
        obtain ⟨α, hαu⟩ := hex_free u
        have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
        let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
        let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
        have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
          intro x y hxy
          refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
          show col y x = some α ∨ col y x = some β
          rwa [hsymm]
        let swapC : Fin (D + 1) → Fin (D + 1) := fun γ => if γ = α then β else if γ = β then α else γ
        let col2 : Fin n → Fin n → Option (Fin (D + 1)) := fun x y =>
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
        have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
          rintro ⟨hr1, hr2⟩
          have hne_idx : j_prev.castSucc ≠ Fin.last k := by
            intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
          have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
            (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
          exact hne_idx (hfinj heq)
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
        by_cases hr_jp : Reach (f j_prev.castSucc)
        · -- Case 2: Reach (f j_prev), so ¬ Reach (f (Fin.last k)); keep full fan f!
          have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
          have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
            intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
          have hfan2 : ∀ i : Fin k, ∃ γ : Fin (D + 1), col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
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
        · -- Case 1: ¬ Reach (f j_prev); shift the prefix sub-fan f' of length j_prev.val!
          let k' := j_prev.val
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
          have hfan'2 : ∀ i : Fin k', ∃ γ : Fin (D + 1), col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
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
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hmain E h2 hdeg
  let c : E → Fin (D + 1) := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

end E19Agent9

namespace E19Agent9Subcubic

/-- Reverse-BFS list-coloring on a connected line-graph `E'` rooted at `e₂ ∈ E'`:
if `deg_{E'}(e₂) < |avail' e₂|` and `∀ e ∈ E' \ {e₂}, deg_{E'}(e) ≤ |avail' e|`,
then `E'` admits a proper list-coloring from `avail'`. -/
private lemma list_color_connected_rooted {n : ℕ} :
    ∀ k : ℕ, ∀ (E' : Finset (Finset (Fin n))) (avail' : Finset (Fin n) → Finset (Fin n))
      (e₂ : Finset (Fin n)),
      E'.card = k →
      e₂ ∈ E' →
      (∀ e ∈ E', Relation.ReflTransGen
        (fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂) →
      ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card →
      (∀ e ∈ E', e ≠ e₂ →
        ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E', c e ∈ avail' e) ∧
        (∀ a ∈ E', ∀ b ∈ E', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k with
  | zero =>
    intro E' _ e₂ hEc he₂ _ _ _
    have := Finset.card_pos.mpr ⟨e₂, he₂⟩; omega
  | succ k ih =>
    intro E' avail' e₂ hEc he₂ hconn hroot hdeg
    by_cases hE1 : E' = {e₂}
    · have hpos : 0 < (avail' e₂).card := by omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
      refine ⟨fun _ => γ, fun e he => ?_, fun a ha b hb hne => ?_⟩
      · rw [hE1, Finset.mem_singleton] at he; rw [he]; exact hγ
      · rw [hE1, Finset.mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim
    · let stepS : Finset (Fin n) → Finset (Fin n) → Prop :=
        fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty
      have hwalk : ∀ e ∈ E', ∃ d : ℕ, ∃ p : ℕ → Finset (Fin n),
          p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1)) := by
        intro e he
        have hr := hconn e he
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨0, fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        | @head a c hab _ ihw =>
          obtain ⟨d, p, hp0, hpd, hp⟩ := ihw hab.2.1
          refine ⟨d + 1, fun i => if i = 0 then a else p (i - 1), by simp, by simp [hpd], ?_⟩
          intro i hi
          rcases i with _ | i
          · simpa [hp0] using hab
          · simpa using hp i (by omega)
      let dist : Finset (Fin n) → ℕ := fun e =>
        if h : e ∈ E' then Nat.find (hwalk e h) else 0
      have hdist_spec : ∀ e (he : e ∈ E'),
          ∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p (dist e) = e₂ ∧ ∀ i < dist e, stepS (p i) (p (i + 1)) := by
        intro e he; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_spec (hwalk e he)
      have hdist_min : ∀ e (he : e ∈ E') (d : ℕ),
          (∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1))) →
          dist e ≤ d := by
        intro e he d h; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_min' (hwalk e he) h
      have hdist_e2 : dist e₂ = 0 := by
        have := hdist_min e₂ he₂ 0 ⟨fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        omega
      obtain ⟨emax, hemaxE, hmax⟩ := Finset.exists_max_image E' dist ⟨e₂, he₂⟩
      have hemax_ne : emax ≠ e₂ := by
        intro heq
        have hother : (E'.erase e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hE1; ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; by_contra hne
            have : x ∈ E'.erase e₂ := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [h] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact he₂
        obtain ⟨y, hy⟩ := hother
        have hyE : y ∈ E' := Finset.mem_of_mem_erase hy
        have hyne : y ≠ e₂ := (Finset.mem_erase.mp hy).1
        have hdy_le : dist y ≤ dist emax := hmax y hyE
        rw [heq, hdist_e2] at hdy_le
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec y hyE
        have hdy0 : dist y = 0 := by omega
        rw [hdy0] at hpd
        exact hyne (hp0.symm.trans hpd)
      have hdist_pos : 0 < dist emax := by
        by_contra h0
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec emax hemaxE
        have : dist emax = 0 := by omega
        rw [this] at hpd
        exact hemax_ne (hp0.symm.trans hpd)
      obtain ⟨p, hp0, hpd, hpstep⟩ := hdist_spec emax hemaxE
      have hstep0 : stepS emax (p 1) := hp0 ▸ hpstep 0 hdist_pos
      have hdeg_emax_pos : 1 ≤ ((E'.erase emax).filter (fun e' => (e' ∩ emax).Nonempty)).card :=
        Finset.card_pos.mpr ⟨p 1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hstep0.2.2.1.symm, hstep0.2.1⟩, by rw [Finset.inter_comm]; exact hstep0.2.2.2⟩⟩
      have hav_emax_pos : 0 < (avail' emax).card := by
        have := hdeg emax hemaxE hemax_ne; omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hav_emax_pos
      -- Color emax FIRST with γ, then update lists on E'' := E'.erase emax!
      let E'' := E'.erase emax
      let avail'' : Finset (Fin n) → Finset (Fin n) := fun e =>
        if (e ∩ emax).Nonempty then (avail' e).erase γ else avail' e
      have hEr_card : E''.card = k := by
        dsimp only [E'']; have := Finset.card_erase_of_mem hemaxE; omega
      have he₂Er : e₂ ∈ E'' := Finset.mem_erase.mpr ⟨hemax_ne.symm, he₂⟩
      have hEr_conn : ∀ e ∈ E'',
          Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂ := by
        intro e he
        have heE : e ∈ E' := Finset.mem_of_mem_erase he
        obtain ⟨q, hq0, hqd, hqstep⟩ := hdist_spec e heE
        have hq_ne : ∀ i ≤ dist e, q i ≠ emax := by
          intro i hi hqeq
          by_cases hi0 : i = 0
          · subst hi0; rw [hq0] at hqeq
            exact (Finset.mem_erase.mp he).1 hqeq
          · have hsub_walk : ∃ r : ℕ → Finset (Fin n), r 0 = emax ∧ r (dist e - i) = e₂ ∧
                ∀ j < dist e - i, stepS (r j) (r (j + 1)) := by
              refine ⟨fun j => q (i + j), by simpa using hqeq, ?_, ?_⟩
              · dsimp only; have : i + (dist e - i) = dist e := by omega
                rw [this]; exact hqd
              · intro j hj
                dsimp only; have h1 : i + (j + 1) = (i + j) + 1 := by omega
                rw [h1]; exact hqstep (i + j) (by omega)
            have hle1 := hdist_min emax hemaxE (dist e - i) hsub_walk
            have hle2 := hmax e heE
            omega
        have hq_in : ∀ i ≤ dist e, q i ∈ E'' := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨hq_ne i hi, ?_⟩
          by_cases hi_eq : i = dist e
          · rw [hi_eq, hqd]; exact he₂
          · exact (hqstep i (by omega)).1
        have hgo : ∀ m ≤ dist e,
            Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) (q (dist e - m)) e₂ := by
          intro m
          induction m with
          | zero => intro _; rw [Nat.sub_zero, hqd]
          | succ m ihm =>
            intro hm
            have hs := hqstep (dist e - (m + 1)) (by omega)
            have hidx : dist e - (m + 1) + 1 = dist e - m := by omega
            rw [hidx] at hs
            exact Relation.ReflTransGen.head
              ⟨hq_in _ (by omega), hq_in _ (by omega), hs.2.2.1, hs.2.2.2⟩
              (ihm (by omega))
        have hfull := hgo (dist e) le_rfl
        rw [Nat.sub_self, hq0] at hfull
        exact hfull
      have hdeg_drop : ∀ e ∈ E'',
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
            (if (e ∩ emax).Nonempty then 1 else 0) =
          ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card := by
        intro e he
        have hene : e ≠ emax := (Finset.mem_erase.mp he).1
        have hemax_in : emax ∈ E'.erase e := Finset.mem_erase.mpr ⟨hene.symm, hemaxE⟩
        have heq_er : E''.erase e = (E'.erase e).erase emax := Finset.erase_right_comm
        rw [heq_er]
        by_cases hm : (e ∩ emax).Nonempty
        · rw [if_pos hm]
          have hm' : (emax ∩ e).Nonempty := by rwa [Finset.inter_comm]
          have hmem : emax ∈ (E'.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
            Finset.mem_filter.mpr ⟨hemax_in, hm'⟩
          have hfeq : ((E'.erase e).erase emax).filter (fun e' => (e' ∩ e).Nonempty) =
              ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase emax := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_add_one hmem]
        · rw [if_neg hm, add_zero]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
          · rintro ⟨hx, hxm⟩
            refine ⟨⟨?_, hx⟩, hxm⟩
            intro hxeq; subst hxeq
            exact hm (by rwa [Finset.inter_comm])
      have hav_drop : ∀ e : Finset (Fin n),
          (avail' e).card ≤ (avail'' e).card + (if (e ∩ emax).Nonempty then 1 else 0) := by
        intro e
        dsimp only [avail'']
        split_ifs with hm
        · by_cases hγe : γ ∈ avail' e
          · have := Finset.card_erase_add_one hγe; omega
          · rw [Finset.erase_eq_of_notMem hγe]; omega
        · omega
      have hroot'' : ((E''.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail'' e₂).card := by
        have hd := hdeg_drop e₂ he₂Er
        have ha := hav_drop e₂
        omega
      have hdeg'' : ∀ e ∈ E'', e ≠ e₂ →
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail'' e).card := by
        intro e he hne
        have hd := hdeg_drop e he
        have ha := hav_drop e
        have hde := hdeg e (Finset.mem_of_mem_erase he) hne
        omega
      obtain ⟨c'', hc''_mem, hc''_prop⟩ := ih E'' avail'' e₂ hEr_card he₂Er hEr_conn hroot'' hdeg''
      let c : Finset (Fin n) → Fin n := fun e => if e = emax then γ else c'' e
      refine ⟨c, ?_, ?_⟩
      · intro e he
        dsimp only [c]
        split_ifs with heq
        · rw [heq]; exact hγ
        · have he'' : e ∈ E'' := Finset.mem_erase.mpr ⟨heq, he⟩
          have hmem := hc''_mem e he''
          dsimp only [avail''] at hmem
          split_ifs at hmem with hm
          · exact Finset.mem_of_mem_erase hmem
          · exact hmem
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hae : a = emax
        · rw [if_pos hae] at hceq
          have hbe : b ≠ emax := fun h => hne (hae.trans h.symm)
          rw [if_neg hbe] at hceq
          have hb'' : b ∈ E'' := Finset.mem_erase.mpr ⟨hbe, hb⟩
          have hmem := hc''_mem b hb''
          have hbm : (b ∩ emax).Nonempty := by rw [← hae, Finset.inter_comm]; exact hmeet
          dsimp only [avail''] at hmem
          rw [if_pos hbm] at hmem
          exact (Finset.mem_erase.mp hmem).1 hceq.symm
        · rw [if_neg hae] at hceq
          by_cases hbe : b = emax
          · rw [if_pos hbe] at hceq
            have ha'' : a ∈ E'' := Finset.mem_erase.mpr ⟨hae, ha⟩
            have hmem := hc''_mem a ha''
            have ham : (a ∩ emax).Nonempty := hbe ▸ hmeet
            dsimp only [avail''] at hmem
            rw [if_pos ham] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq
          · rw [if_neg hbe] at hceq
            exact hc''_prop a (Finset.mem_erase.mpr ⟨hae, ha⟩) b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hne hmeet hceq

/-- **Full Subcubic Edge-List Coloring Theorem (Theorem A Engine)**:
For any 2-graph `E` on `Fin n` with `Δ(E) ≤ 3` and list assignment `avail` satisfying
`2 + deg_E(u) + deg_E(v) ≤ 2 * |avail {u, v}|` for every edge `{u, v} ∈ E`,
`E` admits a proper edge-coloring from `avail` (using Vizing's theorem on 3-regular constant-list
components / bridgeless leaf-blocks, and reverse-BFS greedy on non-constant-list components). -/
private theorem list_color_subcubic_edges {n : ℕ} (hn : 0 < n)
    (hvizing3 : ∀ (E₀ : Finset (Finset (Fin n))),
      (∀ e ∈ E₀, e.card = 2) → (∀ v : Fin n, (E₀.filter (fun e => v ∈ e)).card ≤ 3) →
      ∃ c : E₀ → Fin 4, ∀ e₁ e₂ : E₀, e₁ ≠ e₂ → (e₁.val ∩ e₂.val).Nonempty → c e₁ ≠ c e₂) :
    ∀ k : ℕ, ∀ (E : Finset (Finset (Fin n))) (avail : Finset (Fin n) → Finset (Fin n)),
      E.card = k →
      (∀ e ∈ E, e.card = 2) →
      (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ 3) →
      (∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        2 + (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card ≤ 2 * (avail e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E, c e ∈ avail e) ∧
        (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro E avail hEc h2 hdeg3 hlist
    by_cases hE0 : E = ∅
    · exact ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h),
        fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h)⟩
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
    -- Helper: line-graph degree of e = {u, v} in E equals deg_E(u) + deg_E(v) - 2!
    have hline_deg : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card =
          (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card - 2 := by
      intro e he u hu v hv huv
      have he_eq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e he])).symm
      let Su := (E.erase e).filter (fun e' => u ∈ e')
      let Sv := (E.erase e).filter (fun e' => v ∈ e')
      have hdisj : Disjoint Su Sv := by
        rw [Finset.disjoint_left]; intro e' h1 h2'
        have he'ne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
        have he'E : e' ∈ E := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_filter.mp h2').2
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e' he'E])
        exact he'ne (heq.symm.trans he_eq.symm)
      have hunion : Su ∪ Sv = (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) := by
        ext e'; simp only [Su, Sv, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, h1⟩ | ⟨h, h2'⟩)
          · exact ⟨h, ⟨u, Finset.mem_inter.mpr ⟨h1, hu⟩⟩⟩
          · exact ⟨h, ⟨v, Finset.mem_inter.mpr ⟨h2', hv⟩⟩⟩
        · rintro ⟨h, ⟨x, hx⟩⟩
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rw [he_eq] at hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact Or.inl ⟨h, hx1⟩
          · exact Or.inr ⟨h, hx1⟩
      have hSu_card : Su.card + 1 = (E.filter (fun e' => u ∈ e')).card := by
        have hfeq : Su = (E.filter (fun e' => u ∈ e')).erase e := by
          ext x; simp only [Su, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hu⟩)]
      have hSv_card : Sv.card + 1 = (E.filter (fun e' => v ∈ e')).card := by
        have hfeq : Sv = (E.filter (fun e' => v ∈ e')).erase e := by
          ext x; simp only [Sv, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hv⟩)]
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    -- Sub-helper: IH applies to ANY strict subset E₁ ⊂ E automatically!
    have hIH_sub : ∀ E₁ ⊂ E,
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ E₁, c e ∈ avail e) ∧
          (∀ a ∈ E₁, ∀ b ∈ E₁, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro E₁ hss
      have hsub : E₁ ⊆ E := hss.1
      have hlt : E₁.card < k := hEc ▸ Finset.card_lt_card hss
      refine ih E₁.card hlt E₁ avail rfl (fun e he => h2 e (hsub he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg3 v)) ?_
      intro e he u hu v hv huv
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e' => u ∈ e') hsub)
      have h2' := Finset.card_le_card (Finset.filter_subset_filter (fun e' => v ∈ e') hsub)
      have hl := hlist e (hsub he) u hu v hv huv
      omega
    -- Case 1: There exists an edge e₀ ∈ E with line-degree < (avail e₀).card (greedy peel!)
    by_cases hpeel : ∃ e₀ ∈ E, ((E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)).card < (avail e₀).card
    · obtain ⟨e₀, he₀E, hlt⟩ := hpeel
      have hss : E.erase e₀ ⊂ E := Finset.erase_ssubset he₀E
      obtain ⟨c', hc'_mem, hc'_prop⟩ := hIH_sub (E.erase e₀) hss
      let nbrs := (E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)
      let forb := nbrs.image c'
      have hforb_lt : forb.card < (avail e₀).card := Finset.card_image_le.trans_lt hlt
      have hex_γ : (avail e₀ \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
        omega
      obtain ⟨γ, hγ⟩ := hex_γ
      obtain ⟨hγ_av, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      let c : Finset (Fin n) → Fin n := fun e => if e = e₀ then γ else c' e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with heq
        · rw [heq]; exact hγ_av
        · exact hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases ha0 : a = e₀
        · rw [if_pos ha0] at hceq
          have hb0 : b ≠ e₀ := fun h => hne (ha0.trans h.symm)
          rw [if_neg hb0] at hceq
          have hbm : (b ∩ e₀).Nonempty := by rw [← ha0, Finset.inter_comm]; exact hmeet
          exact hγ_not (hceq ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, hb⟩, hbm⟩))
        · rw [if_neg ha0] at hceq
          by_cases hb0 : b = e₀
          · rw [if_pos hb0] at hceq
            exact hγ_not (hceq.symm ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, ha⟩, hb0 ▸ hmeet⟩))
          · rw [if_neg hb0] at hceq
            exact hc'_prop a (Finset.mem_erase.mpr ⟨ha0, ha⟩) b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hne hmeet hceq
    -- Now Case 1 failed: EVERY edge e = {u, v} ∈ E has deg_E(u) = 3, deg_E(v) = 3, line-deg = 4, and (avail e).card = 4!
    push Not at hpeel
    have h4_all : ∀ e ∈ E, ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card = 4 ∧ (avail e).card = 4 ∧
        ∀ v ∈ e, (E.filter (fun e' => v ∈ e')).card = 3 := by
      intro e he
      obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp (h2 e he)
      have hu : u ∈ e := heq ▸ by simp
      have hv : v ∈ e := heq ▸ by simp
      have hld := hline_deg e he u hu v hv huv
      have hl := hlist e he u hu v hv huv
      have hge := hpeel e he
      have hdu := hdeg3 u
      have hdv := hdeg3 v
      have hdu1 : 1 ≤ (E.filter (fun e' => u ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
      have hdv1 : 1 ≤ (E.filter (fun e' => v ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      refine ⟨by omega, by omega, fun w hw => ?_⟩
      rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> omega
    -- Helper: Vizing 4-coloring of any subset C ⊆ E with a constant 4-list S
    have hconst_color : ∀ C ⊆ E, ∀ S : Finset (Fin n), S.card = 4 →
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ C, c e ∈ S) ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro C hCE S hSc
      obtain ⟨cV, hcV⟩ := hvizing3 C (fun e he => h2 e (hCE he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hCE)).trans (hdeg3 v))
      let eS : S ≃ Fin 4 := S.equivFin.trans (finCongr hSc)
      let c : Finset (Fin n) → Fin n := fun e => if h : e ∈ C then (eS.symm (cV ⟨e, h⟩)).1 else ⟨0, hn⟩
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; rw [dif_pos he]; exact (eS.symm (cV ⟨e, he⟩)).2
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq; rw [dif_pos ha, dif_pos hb] at hceq
        have hcVeq : cV ⟨a, ha⟩ = cV ⟨b, hb⟩ := eS.symm.injective (Subtype.ext hceq)
        exact hcV ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (Subtype.mk.inj h)) hmeet hcVeq
    -- Define line-graph step on any subset F
    let adjF : Finset (Finset (Fin n)) → Finset (Fin n) → Finset (Fin n) → Prop :=
      fun F x y => x ∈ F ∧ y ∈ F ∧ x ≠ y ∧ (x ∩ y).Nonempty
    -- Case 2a: E is disconnected in the line graph!
    by_cases hconn : ∀ a ∈ E, ∀ b ∈ E, Relation.ReflTransGen (adjF E) a b
    · -- Connected 3-regular graph!
      -- Case 2b: All lists avail e are equal!
      obtain ⟨e₀, he₀E⟩ := hEne
      by_cases hconst : ∀ e ∈ E, avail e = avail e₀
      · obtain ⟨c, hcm, hcp⟩ := hconst_color E (Finset.Subset.refl E) (avail e₀) (h4_all e₀ he₀E).2.1
        exact ⟨c, fun e he => by rw [hconst e he]; exact hcm e he, hcp⟩
      -- Helper: if e₁, e₂ ∈ E are adjacent, avail e₁ ≠ avail e₂, AND E.erase e₁ is connected, DONE via list_color_connected_rooted!
      have hnoncut_win : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → avail e₁ ≠ avail e₂ →
          (∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂) →
          ∃ c : Finset (Fin n) → Fin n,
            (∀ e ∈ E, c e ∈ avail e) ∧
            (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
        intro e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff hconnEr
        have hγ_ex : (avail e₁ \ avail e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp h
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [(h4_all e₁ he₁E).2.1, (h4_all e₂ he₂E).2.1])
          exact hdiff heq
        obtain ⟨γ, hγ⟩ := hγ_ex
        obtain ⟨hγ1, hγ2⟩ := Finset.mem_sdiff.mp hγ
        let E' := E.erase e₁
        let avail' : Finset (Fin n) → Finset (Fin n) := fun e =>
          if (e ∩ e₁).Nonempty then (avail e).erase γ else avail e
        have he₂E' : e₂ ∈ E' := Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩
        have hdrop : ∀ e ∈ E',
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
              (if (e ∩ e₁).Nonempty then 1 else 0) = 4 := by
          intro e he
          have hene : e ≠ e₁ := (Finset.mem_erase.mp he).1
          have heE : e ∈ E := Finset.mem_of_mem_erase he
          have he₁in : e₁ ∈ E.erase e := Finset.mem_erase.mpr ⟨hene.symm, he₁E⟩
          have heq_er : E'.erase e = (E.erase e).erase e₁ := Finset.erase_right_comm
          rw [heq_er]
          have h4 := (h4_all e heE).1
          by_cases hm : (e ∩ e₁).Nonempty
          · rw [if_pos hm]
            have hm' : (e₁ ∩ e).Nonempty := by rwa [Finset.inter_comm]
            have hmem : e₁ ∈ (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
              Finset.mem_filter.mpr ⟨he₁in, hm'⟩
            have hfeq : ((E.erase e).erase e₁).filter (fun e' => (e' ∩ e).Nonempty) =
                ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase e₁ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hfeq, Finset.card_erase_add_one hmem, h4]
          · rw [if_neg hm, add_zero, ← h4]
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
            · rintro ⟨hx, hxm⟩
              refine ⟨⟨?_, hx⟩, hxm⟩
              intro hxeq; subst hxeq; exact hm (by rwa [Finset.inter_comm])
        have hroot : ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card := by
          have hd := hdrop e₂ he₂E'
          have hm2 : (e₂ ∩ e₁).Nonempty := by rwa [Finset.inter_comm]
          rw [if_pos hm2] at hd
          have hav2 : avail' e₂ = avail e₂ := by
            dsimp only [avail']; rw [if_pos hm2, Finset.erase_eq_of_notMem hγ2]
          rw [hav2, (h4_all e₂ he₂E).2.1]
          omega
        have hdeg' : ∀ e ∈ E', e ≠ e₂ →
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card := by
          intro e he _
          have hd := hdrop e he
          have h4 := (h4_all e (Finset.mem_of_mem_erase he)).2.1
          dsimp only [avail']
          split_ifs with hm
          · rw [if_pos hm] at hd
            by_cases hγe : γ ∈ avail e
            · have := Finset.card_erase_add_one hγe; omega
            · rw [Finset.erase_eq_of_notMem hγe]; omega
          · rw [if_neg hm] at hd; omega
        obtain ⟨c', hc'_mem, hc'_prop⟩ := list_color_connected_rooted E'.card E' avail' e₂ rfl he₂E' hconnEr hroot hdeg'
        let c : Finset (Fin n) → Fin n := fun e => if e = e₁ then γ else c' e
        refine ⟨c, ?_, ?_⟩
        · intro e he; dsimp only [c]; split_ifs with heq
          · rw [heq]; exact hγ1
          · have hmem := hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
            dsimp only [avail'] at hmem; split_ifs at hmem
            · exact Finset.mem_of_mem_erase hmem
            · exact hmem
        · intro a ha b hb hne hmeet hceq
          dsimp only [c] at hceq
          by_cases ha1 : a = e₁
          · rw [if_pos ha1] at hceq
            have hb1 : b ≠ e₁ := fun h => hne (ha1.trans h.symm)
            rw [if_neg hb1] at hceq
            have hmem := hc'_mem b (Finset.mem_erase.mpr ⟨hb1, hb⟩)
            have hbm : (b ∩ e₁).Nonempty := by rw [← ha1, Finset.inter_comm]; exact hmeet
            dsimp only [avail'] at hmem; rw [if_pos hbm] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq.symm
          · rw [if_neg ha1] at hceq
            by_cases hb1 : b = e₁
            · rw [if_pos hb1] at hceq
              have hmem := hc'_mem a (Finset.mem_erase.mpr ⟨ha1, ha⟩)
              have ham : (a ∩ e₁).Nonempty := hb1 ▸ hmeet
              dsimp only [avail'] at hmem; rw [if_pos ham] at hmem
              exact (Finset.mem_erase.mp hmem).1 hceq
            · rw [if_neg hb1] at hceq
              exact hc'_prop a (Finset.mem_erase.mpr ⟨ha1, ha⟩) b (Finset.mem_erase.mpr ⟨hb1, hb⟩) hne hmeet hceq
      -- Helper: on any connected subset F ⊆ E where avail is not constant, there exist adjacent e₁, e₂ ∈ F with avail e₁ ≠ avail e₂!
      have hex_adj_diff : ∀ (F : Finset (Finset (Fin n))),
          (∀ a ∈ F, ∀ b ∈ F, Relation.ReflTransGen (adjF F) a b) →
          (∃ a ∈ F, ∃ b ∈ F, avail a ≠ avail b) →
          ∃ e₁ ∈ F, ∃ e₂ ∈ F, e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty ∧ avail e₁ ≠ avail e₂ := by
        intro F hFc ⟨a, haF, b, hbF, hdiff⟩
        have hr := hFc a haF b hbF
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact (hdiff rfl).elim
        | @head x y hxy _ ihw =>
          by_cases hxy_d : avail x ≠ avail y
          · exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2.1, hxy.2.2.2, hxy_d⟩
          · push Not at hxy_d
            exact ihw hxy.2.1 (hxy_d ▸ hdiff)
      -- Case 2c: Check if E has ANY cut-edge (bridge in the line graph)!
      let cutPairs : Finset (Finset (Fin n) × Finset (Finset (Fin n))) :=
        (E ×ˢ E.powerset).filter (fun p =>
          p.2 ⊆ E.erase p.1 ∧ p.2.Nonempty ∧ ((E.erase p.1) \ p.2).Nonempty ∧
          ∀ x ∈ p.2, ∀ y ∈ (E.erase p.1) \ p.2, Disjoint x y)
      by_cases hnocut : cutPairs = ∅
      · -- E is bridgeless! Pick ANY adjacent pair (e₁, e₂) with avail e₁ ≠ avail e₂!
        push Not at hconst
        obtain ⟨e', he'E, hdiff'⟩ := hconst
        obtain ⟨e₁, he₁E, e₂, he₂E, hne12, hmeet12, hdiff12⟩ :=
          hex_adj_diff E hconn ⟨e', he'E, e₀, he₀E, hdiff'⟩
        have hconnEr : ∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂ := by
          intro e he
          by_contra hnot
          let C₁ := (E.erase e₁).filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁)) x e₂)
          let C₂ := (E.erase e₁) \ C₁
          have hC1_sub : C₁ ⊆ E.erase e₁ := Finset.filter_subset _ _
          have hC1_ne : C₁.Nonempty := ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩, Relation.ReflTransGen.refl⟩⟩
          have hC2_ne : C₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
          have hdisjC : ∀ x ∈ C₁, ∀ y ∈ C₂, Disjoint x y := by
            intro x hx y hy
            by_contra hnd
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hvx, hvy⟩ := hnd
            have hxEr : x ∈ E.erase e₁ := (Finset.mem_filter.mp hx).1
            have hyEr : y ∈ E.erase e₁ := (Finset.mem_sdiff.mp hy).1
            have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁)) y e₂ :=
              fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
            have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
            exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨v, Finset.mem_inter.mpr ⟨hvy, hvx⟩⟩⟩
              (Finset.mem_filter.mp hx).2)
          have hmem_cut : (e₁, C₁) ∈ cutPairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁E, Finset.mem_powerset.mpr (hC1_sub.trans (Finset.erase_subset _ _))⟩,
              hC1_sub, hC1_ne, hC2_ne, hdisjC⟩
          rw [hnocut] at hmem_cut
          exact Finset.notMem_empty _ hmem_cut
        exact hnoncut_win e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff12 hconnEr
      · -- E has a cut-edge! Pick (e₁, C₁) ∈ cutPairs minimizing C₁.card!
        have hcut_ne : cutPairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnocut
        obtain ⟨⟨e₁, C₁⟩, hcut_mem, hcut_min⟩ := Finset.exists_min_image cutPairs (fun p => p.2.card) hcut_ne
        obtain ⟨hprod, hC1_sub, hC1_ne, hC2_ne, hC12_disj⟩ := Finset.mem_filter.mp hcut_mem
        have he₁E : e₁ ∈ E := (Finset.mem_product.mp hprod).1
        let C₂ := (E.erase e₁) \ C₁
        have hC1_E : C₁ ⊆ E := hC1_sub.trans (Finset.erase_subset _ _)
        have hC2_E : C₂ ⊆ E := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
        -- Find the unique attachment vertex a ∈ e₁ touching C₁ (and b ∈ e₁ touching C₂)!
        obtain ⟨u₁, v₁, huv₁, he₁_eq⟩ := Finset.card_eq_two.mp (h2 e₁ he₁E)
        have hex_touch_C1 : ∃ x ∈ C₁, (x ∩ e₁).Nonempty := by
          obtain ⟨x0, hx0⟩ := hC1_ne
          have hr := hconn x0 (hC1_E hx0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (hC1_sub hx0)).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC1 : y ∈ C₁
            · exact ihw hyC1
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩, hyC1⟩
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, Finset.mem_inter.mp hw⟩)
                  (hC12_disj x hx0 y hyC2)
              exact ⟨x, hx0, hy_e1 ▸ hxy.2.2.2⟩
        have hex_touch_C2 : ∃ y ∈ C₂, (y ∩ e₁).Nonempty := by
          obtain ⟨y0, hy0⟩ := hC2_ne
          have hr := hconn y0 (hC2_E hy0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hy0).1).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC2 : y ∈ C₂
            · exact ihw hyC2
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC1 : y ∈ C₁ := by
                  have hyEr : y ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩
                  by_contra hnot
                  exact hyC2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot⟩)
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩)
                  (hC12_disj y hyC1 x hy0)
              exact ⟨x, hy0, hy_e1 ▸ hxy.2.2.2⟩
        -- Deduce unique vertex a ∈ e₁ touched by C₁ (the other vertex b ∈ e₁ is NOT in any edge of C₁!)
        have hattach : ∃ a b : Fin n, a ≠ b ∧ e₁ = {a, b} ∧
            (∀ x ∈ C₁, b ∉ x) ∧ (∀ y ∈ C₂, a ∉ y) := by
          obtain ⟨x1, hx1C1, ⟨a, ha⟩⟩ := hex_touch_C1
          obtain ⟨hax1, hae1⟩ := Finset.mem_inter.mp ha
          obtain ⟨y2, hy2C2, ⟨b, hb⟩⟩ := hex_touch_C2
          obtain ⟨hby2, hbe1⟩ := Finset.mem_inter.mp hb
          have hab : a ≠ b := by
            intro heq; subst heq
            exact Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y2 hy2C2) hax1 hby2
          have he1_ab : e₁ = {a, b} := by
            have hsub : ({a, b} : Finset (Fin n)) ⊆ e₁ := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, h2 e₁ he₁E])).symm
          exact ⟨a, b, hab, he1_ab,
            fun x hx hbx => Finset.disjoint_left.mp (hC12_disj x hx y2 hy2C2) hbx hby2,
            fun y hy hay => Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y hy) hax1 hay⟩
        obtain ⟨a, b, hab, he1_ab, hC1_nob, hC2_noa⟩ := hattach
        -- Check whether avail is constant on C₁!
        obtain ⟨c₀, hc₀C1⟩ := hC1_ne
        by_cases hC1_const : ∀ e ∈ C₁, avail e = avail c₀
        · -- Case β: avail is CONSTANT (= S, |S| = 4) on C₁!
          -- Color E_rest := E \ C₁ by IH, then Vizing-color C₁ with S and swap c_rest(e₁) away from vertex a!
          let Erest := E \ C₁
          have hErest_ss : Erest ⊂ E := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hc0_in : c₀ ∈ Erest := heq ▸ hC1_E hc₀C1
            exact (Finset.mem_sdiff.mp hc0_in).2 hc₀C1
          obtain ⟨c_rest, hcr_mem, hcr_prop⟩ := hIH_sub Erest hErest_ss
          let S := avail c₀
          have hSc : S.card = 4 := (h4_all c₀ (hC1_E hc₀C1)).2.1
          obtain ⟨c1, hc1_mem, hc1_prop⟩ := hconst_color C₁ hC1_E S hSc
          -- At vertex a, C₁ has at most 2 edges (since deg_E(a) = 3 and e₁ ∈ E \ C₁ contains a!)
          let used_a : Finset (Fin n) := (C₁.filter (fun e => a ∈ e)).image c1
          have hused_lt : used_a.card < S.card := by
            have he₁_notC1 : e₁ ∉ C₁ := fun h => (Finset.mem_erase.mp (hC1_sub h)).1 rfl
            have hsub_a : C₁.filter (fun e => a ∈ e) ⊆ (E.filter (fun e => a ∈ e)).erase e₁ := by
              intro e he
              obtain ⟨heC1, hae⟩ := Finset.mem_filter.mp he
              exact Finset.mem_erase.mpr ⟨fun h => he₁_notC1 (h ▸ heC1), Finset.mem_filter.mpr ⟨hC1_E heC1, hae⟩⟩
            have hle := Finset.card_le_card hsub_a
            have ha_e1 : a ∈ e₁ := he1_ab ▸ by simp
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₁E, ha_e1⟩), (h4_all e₁ he₁E).2.2 a ha_e1] at hle
            exact Finset.card_image_le.trans_lt (by omega)
          have hδ_ex : (S \ used_a).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
            omega
          obtain ⟨δ, hδ⟩ := hδ_ex
          obtain ⟨hδS, hδ_not⟩ := Finset.mem_sdiff.mp hδ
          let γ₀ := c_rest e₁
          -- Swap γ₀ ↔ δ in c1 (only if γ₀ ∈ S!)
          let c1' : Finset (Fin n) → Fin n := fun e =>
            if γ₀ ∈ S then
              if c1 e = γ₀ then δ else if c1 e = δ then γ₀ else c1 e
            else c1 e
          have hc1'_mem : ∀ e ∈ C₁, c1' e ∈ S := by
            intro e he; dsimp only [c1']
            split_ifs with h1 h2' h3
            · exact hδS
            · exact h1
            · exact hc1_mem e he
            · exact hc1_mem e he
          have hc1'_prop : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → (x ∩ y).Nonempty → c1' x ≠ c1' y := by
            intro x hx y hy hne hmeet heq
            have hne_c := hc1_prop x hx y hy hne hmeet
            dsimp only [c1'] at heq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS, if_pos hγS] at heq
              apply hne_c
              by_cases hx1 : c1 x = γ₀
              · rw [if_pos hx1] at heq
                by_cases hy1 : c1 y = γ₀
                · exact hx1.trans hy1.symm
                · rw [if_neg hy1] at heq
                  by_cases hy2 : c1 y = δ
                  · rw [if_pos hy2] at heq; exact (hy1 (hy2.trans heq)).elim
                  · rw [if_neg hy2] at heq; exact (hy2 heq.symm).elim
              · rw [if_neg hx1] at heq
                by_cases hx2 : c1 x = δ
                · rw [if_pos hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx1 (hx2.trans heq.symm)).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · exact hx2.trans hy2.symm
                    · rw [if_neg hy2] at heq; exact (hy1 heq.symm).elim
                · rw [if_neg hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx2 heq).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · rw [if_pos hy2] at heq; exact (hx1 heq).elim
                    · rw [if_neg hy2] at heq; exact heq
            · rw [if_neg hγS, if_neg hγS] at heq; exact hne_c heq
          have hc1'_no_γ0 : ∀ e ∈ C₁, a ∈ e → c1' e ≠ γ₀ := by
            intro e he hae hceq
            have hne_δ : c1 e ≠ δ := fun h => hδ_not (h ▸ Finset.mem_image_of_mem c1 (Finset.mem_filter.mpr ⟨he, hae⟩))
            dsimp only [c1'] at hceq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS] at hceq
              by_cases h1 : c1 e = γ₀
              · rw [if_pos h1] at hceq
                -- δ = γ₀, impossible because h1 says c1 e = γ₀ = δ contradicting hne_δ!
                exact hne_δ (h1.trans hceq.symm)
              · rw [if_neg h1, if_neg hne_δ] at hceq; exact h1 hceq
            · rw [if_neg hγS] at hceq
              exact hγS (hceq ▸ hc1_mem e he)
          -- Combine c1' on C₁ and c_rest on Erest!
          let c : Finset (Fin n) → Fin n := fun e => if e ∈ C₁ then c1' e else c_rest e
          refine ⟨c, ?_, ?_⟩
          · intro e he; dsimp only [c]; split_ifs with h
            · rw [hC1_const e h]; exact hc1'_mem e h
            · exact hcr_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
          · intro x hx y hy hne hmeet hceq
            dsimp only [c] at hceq
            by_cases hx1 : x ∈ C₁ <;> by_cases hy1 : y ∈ C₁
            · rw [if_pos hx1, if_pos hy1] at hceq
              exact hc1'_prop x hx1 y hy1 hne hmeet hceq
            · rw [if_pos hx1, if_neg hy1] at hceq
              -- y ∈ Erest = C₂ ∪ {e₁}. Since x ∈ C₁ and y intersects x, y CANNOT be in C₂, so y = e₁!
              have hye1 : y = e₁ := by
                by_contra hney
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hney, hy⟩, hy1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj x hx1 y hyC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
              -- Since x ∈ C₁ intersects e₁ = {a, b} and b ∉ x, we must have a ∈ x!
              have hax : a ∈ x := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hye1, he1_ab] at hwy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
                rcases hwy with rfl | rfl
                · exact hwx
                · exact (hC1_nob x hx1 hwx).elim
              rw [hye1] at hceq
              exact hc1'_no_γ0 x hx1 hax hceq
            · rw [if_neg hx1, if_pos hy1] at hceq
              have hxe1 : x = e₁ := by
                by_contra hnex
                have hxC2 : x ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnex, hx⟩, hx1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj y hy1 x hxC2) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
              have hay : a ∈ y := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hxe1, he1_ab] at hwx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
                rcases hwx with rfl | rfl
                · exact hwy
                · exact (hC1_nob y hy1 hwy).elim
              rw [hxe1] at hceq
              exact hc1'_no_γ0 y hy1 hay hceq.symm
            · rw [if_neg hx1, if_neg hy1] at hceq
              exact hcr_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq
        · -- Case α: avail is NOT constant on C₁!
          -- First prove C₁ is connected (since a is the unique attachment vertex of C₁ to E \ C₁!)
          have hC1_conn : ∀ x ∈ C₁, ∀ y ∈ C₁, Relation.ReflTransGen (adjF C₁) x y := by
            -- Every x ∈ C₁ reaches some edge of C₁ containing a, and any two edges containing a intersect at a!
            have hreach_a : ∀ x ∈ C₁, ∃ z ∈ C₁, a ∈ z ∧ Relation.ReflTransGen (adjF C₁) x z := by
              intro x hx
              have hr := hconn x (hC1_E hx) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact ((Finset.mem_erase.mp (hC1_sub hx)).1 rfl).elim
              | @head u' v' huv' _ ihw =>
                by_cases hvC1 : v' ∈ C₁
                · obtain ⟨z, hzC1, haz, hrz⟩ := ihw hvC1
                  exact ⟨z, hzC1, haz, Relation.ReflTransGen.head ⟨hx, hvC1, huv'.2.2.1, huv'.2.2.2⟩ hrz⟩
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC2 : v' ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hvC1⟩
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj u' hx v' hvC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
                  have hau' : a ∈ u' := by
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                    rw [hve1, he1_ab] at hw2; simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
                    rcases hw2 with rfl | rfl
                    · exact hw1
                    · exact (hC1_nob u' hx hw1).elim
                  exact ⟨u', hx, hau', Relation.ReflTransGen.refl⟩
            intro x hx y hy
            obtain ⟨zx, hzx, hazx, hrx⟩ := hreach_a x hx
            obtain ⟨zy, hzy, hazy, hry⟩ := hreach_a y hy
            -- Reverse hry (since adjF C₁ is symmetric!)
            have hsym : ∀ u' v', Relation.ReflTransGen (adjF C₁) u' v' → Relation.ReflTransGen (adjF C₁) v' u' := by
              intro u' v' h
              induction h using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head p q hpq _ ihs =>
                exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
            by_cases hzeq : zx = zy
            · exact hrx.trans (hzeq ▸ hsym y zy hry)
            · exact (hrx.tail ⟨hzx, hzy, hzeq, ⟨a, Finset.mem_inter.mpr ⟨hazx, hazy⟩⟩⟩).trans (hsym y zy hry)
          push Not at hC1_const
          obtain ⟨c1', hc1'C1, hdiff_c1⟩ := hC1_const
          obtain ⟨e₁', he₁'C1, e₂', he₂'C1, hne12', hmeet12', hdiff12'⟩ :=
            hex_adj_diff C₁ hC1_conn ⟨c1', hc1'C1, c₀, hc₀C1, hdiff_c1⟩
          -- Prove E.erase e₁' IS connected (by minimality of C₁.card!)
          have he₁'E : e₁' ∈ E := hC1_E he₁'C1
          have he₂'E : e₂' ∈ E := hC1_E he₂'C1
          have hconnEr' : ∀ e ∈ E.erase e₁', Relation.ReflTransGen (adjF (E.erase e₁')) e e₂' := by
            intro e he
            by_contra hnot
            let D₁ := (E.erase e₁').filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁')) x e₂')
            let D₂ := (E.erase e₁') \ D₁
            have hD1_sub : D₁ ⊆ E.erase e₁' := Finset.filter_subset _ _
            have hD1_ne : D₁.Nonempty := ⟨e₂', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12'.symm, he₂'E⟩, Relation.ReflTransGen.refl⟩⟩
            have hD2_ne : D₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
            have hD12_disj : ∀ x ∈ D₁, ∀ y ∈ D₂, Disjoint x y := by
              intro x hx y hy
              by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
              obtain ⟨w, hwx, hwy⟩ := hnd
              have hxEr := (Finset.mem_filter.mp hx).1
              have hyEr := (Finset.mem_sdiff.mp hy).1
              have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
              have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
              exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨w, Finset.mem_inter.mpr ⟨hwy, hwx⟩⟩⟩
                (Finset.mem_filter.mp hx).2)
            -- Every y ∈ C₂ reaches e₁ inside C₂ ∪ {e₁} ⊆ E.erase e₁'
            have hC2_to_e1 : ∀ y ∈ C₂, Relation.ReflTransGen (adjF (E.erase e₁')) y e₁ := by
              intro y hy
              have hr := hconn y (hC2_E hy) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u' v' huv' _ ihw =>
                have hu'Er : u' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ he₁'C1), hC2_E hy⟩
                by_cases hvC2 : v' ∈ C₂
                · have hv'Er : v' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hvC2).2 (h ▸ he₁'C1), hC2_E hvC2⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, hv'Er, huv'.2.2.1, huv'.2.2.2⟩ (ihw hvC2)
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC1 : v' ∈ C₁ := by
                      by_contra hnot1; exact hvC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hnot1⟩)
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj v' hvC1 u' hy) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
                  have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, he1Er, hve1 ▸ huv'.2.2.1, hve1 ▸ huv'.2.2.2⟩ Relation.ReflTransGen.refl
            have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
            -- Whichever of D₁, D₂ does NOT contain e₁ is disjoint from C₂ ∪ {e₁}, hence ⊆ C₁.erase e₁', contradicting hcut_min!
            by_cases he1D1 : e₁ ∈ D₁
            · have hD2_sub_C1 : D₂ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_sdiff.mp hy).1
                have hyNotD1 : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                  fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
                have hy_ne1 : y ≠ e₁ := fun h => hyNotD1 (h ▸ (Finset.mem_filter.mp he1D1).2)
                have hy_notC2 : y ∉ C₂ := fun hyC2 => hyNotD1 ((hC2_to_e1 y hyC2).trans (Finset.mem_filter.mp he1D1).2)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD2_mem : (e₁', D₂) ∈ cutPairs := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩,
                  Finset.sdiff_subset, hD2_ne, ?_, ?_⟩
                · have : (E.erase e₁') \ D₂ = D₁ := by
                    ext x; simp only [D₂, Finset.mem_sdiff]; constructor
                    · rintro ⟨hx, hnot⟩; by_contra h; exact hnot ⟨hx, h⟩
                    · intro hx; exact ⟨hD1_sub hx, fun h => h.2 hx⟩
                  rw [this]; exact hD1_ne
                · intro x hx y hy
                  have hyD1 : y ∈ D₁ := by
                    have hyEr := (Finset.mem_sdiff.mp hy).1
                    by_contra hnot1; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot1⟩)
                  exact (hD12_disj y hyD1 x hx).symm
              have hmin := hcut_min (e₁', D₂) hD2_mem
              have hlt := Finset.card_le_card hD2_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
            · -- e₁ ∉ D₁, so D₁ ⊆ C₁.erase e₁' (since any y ∈ C₂ reaching e₁ reaches D₂, wait: if y ∈ C₂ were in D₁, e₁ would be in D₁!)
              have hD1_sub_C1 : D₁ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_filter.mp hy).1
                have hy_reach : Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' := (Finset.mem_filter.mp hy).2
                have hy_ne1 : y ≠ e₁ := fun h => he1D1 (h ▸ hy)
                have hy_notC2 : y ∉ C₂ := by
                  intro hyC2
                  -- Reverse hC2_to_e1 y hyC2 to go from e₁ to y, then to e₂'!
                  have hsym : ∀ u' v', Relation.ReflTransGen (adjF (E.erase e₁')) u' v' →
                      Relation.ReflTransGen (adjF (E.erase e₁')) v' u' := by
                    intro u' v' h
                    induction h using Relation.ReflTransGen.head_induction_on with
                    | refl => exact Relation.ReflTransGen.refl
                    | @head p q hpq _ ihs =>
                      exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
                  exact he1D1 (Finset.mem_filter.mpr ⟨he1Er, (hsym y e₁ (hC2_to_e1 y hyC2)).trans hy_reach⟩)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD1_mem : (e₁', D₁) ∈ cutPairs :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (hD1_sub.trans (Finset.erase_subset _ _))⟩,
                  hD1_sub, hD1_ne, hD2_ne, hD12_disj⟩
              have hmin := hcut_min (e₁', D₁) hD1_mem
              have hlt := Finset.card_le_card hD1_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
          exact hnoncut_win e₁' he₁'E e₂' he₂'E hne12' hmeet12' hdiff12' hconnEr'
    · -- Case 2a: E is DISCONNECTED! Split into connected component E₁ and E₂ := E \ E₁!
      push Not at hconn
      obtain ⟨a0, ha0E, b0, hb0E, hnot_reach⟩ := hconn
      let E₁ := E.filter (fun x => Relation.ReflTransGen (adjF E) x a0)
      let E₂ := E \ E₁
      have hE1_ss : E₁ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hb0_in : b0 ∈ E₁ := heq ▸ hb0E
        have hsym : ∀ u' v', Relation.ReflTransGen (adjF E) u' v' → Relation.ReflTransGen (adjF E) v' u' := by
          intro u' v' h
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head p q hpq _ ihs =>
            exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
        exact hnot_reach (hsym b0 a0 (Finset.mem_filter.mp hb0_in).2)
      have hE2_ss : E₂ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
        have ha0_in : a0 ∈ E₂ := heq ▸ ha0E
        exact (Finset.mem_sdiff.mp ha0_in).2 (Finset.mem_filter.mpr ⟨ha0E, Relation.ReflTransGen.refl⟩)
      obtain ⟨c1, hc1_mem, hc1_prop⟩ := hIH_sub E₁ hE1_ss
      obtain ⟨c2, hc2_mem, hc2_prop⟩ := hIH_sub E₂ hE2_ss
      let c : Finset (Fin n) → Fin n := fun e => if e ∈ E₁ then c1 e else c2 e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with h
        · exact hc1_mem e h
        · exact hc2_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
      · intro x hx y hy hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hx1 : x ∈ E₁ <;> by_cases hy1 : y ∈ E₁
        · rw [if_pos hx1, if_pos hy1] at hceq; exact hc1_prop x hx1 y hy1 hne hmeet hceq
        · have hy_r : Relation.ReflTransGen (adjF E) y a0 :=
            Relation.ReflTransGen.head ⟨hy, hx, hne.symm, by rw [Finset.inter_comm]; exact hmeet⟩ (Finset.mem_filter.mp hx1).2
          exact hy1 (Finset.mem_filter.mpr ⟨hy, hy_r⟩)
        · have hx_r : Relation.ReflTransGen (adjF E) x a0 :=
            Relation.ReflTransGen.head ⟨hx, hy, hne, hmeet⟩ (Finset.mem_filter.mp hy1).2
          exact hx1 (Finset.mem_filter.mpr ⟨hx, hx_r⟩)
        · rw [if_neg hx1, if_neg hy1] at hceq
          exact hc2_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq

end E19Agent9Subcubic

namespace E19Agent9

private lemma pair_unique_block {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Finset (Fin n)} (ha : a ∈ L) (hb : b ∈ L)
    {u v : Fin n} (huv : u ≠ v) (hua : u ∈ a) (hva : v ∈ a) (hub : u ∈ b) (hvb : v ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({u, v} : Finset (Fin n)) ⊆ a ∩ b := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hua, hub⟩
    · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    exact hc ▸ Finset.card_le_card hsub
  have h1 := hlin a ha b hb hne
  omega

private lemma deg_partition {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ∑ e ∈ L.filter (fun a => v ∈ a), (e.card - 1) = n - 1 := by
  have hdisj : ((L.filter (fun a => v ∈ a)) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (e₁.erase v) (e₂.erase v)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨hwne, hwe₁⟩ := Finset.mem_erase.mp hw₁
    obtain ⟨_, hwe₂⟩ := Finset.mem_erase.mp hw₂
    obtain ⟨he₁L, hve₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂L, hve₂⟩ := Finset.mem_filter.mp he₂
    exact hne (pair_unique_block hlin he₁L he₂L hwne hwe₁ hve₁ hwe₂ hve₂)
  have hunion : (L.filter (fun a => v ∈ a)).biUnion (fun e => e.erase v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hwne, _⟩; exact hwne
    · intro hwne
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwne.symm
      exact ⟨e, ⟨heL, hve⟩, hwne, hwe⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard]
  refine Finset.sum_congr rfl fun e he => ?_
  exact (Finset.card_erase_of_mem (Finset.mem_filter.mp he).2).symm

private lemma deg2_add_large {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) = n - 1 := by
  let S := L.filter (fun a => v ∈ a)
  let S2 := (L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)
  let S3 := (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro a ha2 ha3
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha3).1).2
    omega
  have hunion : S2 ∪ S3 = S := by
    ext a
    simp only [S, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have hge := hsize a haL
      by_cases h2 : a.card = 2
      · exact Or.inl ⟨⟨haL, h2⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  have hpart := deg_partition hlin hcov v
  change ∑ e ∈ S, (e.card - 1) = n - 1 at hpart
  rw [← hunion, Finset.sum_union hdisj] at hpart
  have hS2 : ∑ e ∈ S2, (e.card - 1) = S2.card := by
    calc ∑ e ∈ S2, (e.card - 1) = ∑ _e ∈ S2, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          omega
      _ = S2.card := by simp
  rw [hS2] at hpart
  exact hpart

private lemma deg2_add_two_t_le {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤ n - 1 := by
  have hpart := deg2_add_large hsize hlin hcov v
  have hge : 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
    calc 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card
        = ∑ _a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          omega
  omega


end E19Agent9


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2


end E19PairwiseBCollision


/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/

open Finset
open scoped Classical

namespace E19H2R1H1

open E19PairwiseBCollision

/-- Orientation of `L(E)` from independent row preference `r₁` and column preference `r₂`
(smaller rank = more preferred). -/
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ r₁ f < r₁ e) ∨ (e.2 = f.2 ∧ r₂ f < r₂ e)

/-- Gale-Shapley kernel existence for arbitrary independent row/column ranks `r₁, r₂`. -/
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → r₁ e ≤ r₁ f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ r₂ e < r₂ f
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, h'.trans hlt⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          rcases hadj with h | h
          · have hdiff := hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
            have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · have hdiff := hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
            rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S r₁ ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

/-- Bondy-Boppana-Siegel / Galvin list edge-coloring from two independent row/column ranks `r₁, r₂`. -/
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel₂ E r₁ r₂ hr₁ hr₂ W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        let ls' : α × β → Finset γ := fun f => (ls f).erase a
        have hRls : ∀ f ∈ R, (R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card := by
          intro f hfR
          have hfT : f ∈ T := hR hfR
          have hfK : f ∉ K := (Finset.mem_sdiff.mp hfR).2
          have hfbound := hs f hfT
          by_cases ha_in : a ∈ ls f
          · have hfW : f ∈ W := Finset.mem_filter.mpr ⟨hfT, ha_in⟩
            obtain ⟨g, hgK, hdir⟩ := hkd f hfW hfK
            have hgT : g ∈ T := hKT hgK
            have hg_in_Tfilt : g ∈ T.filter (directs₂ r₁ r₂ f) := Finset.mem_filter.mpr ⟨hgT, hdir⟩
            have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ (T.filter (directs₂ r₁ r₂ f)).erase g := by
              intro u hu
              obtain ⟨huR, hud⟩ := Finset.mem_filter.mp hu
              refine Finset.mem_erase.mpr ⟨fun hug => (Finset.mem_sdiff.mp huR).2 (hug ▸ hgK),
                Finset.mem_filter.mpr ⟨hR huR, hud⟩⟩
            have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
              Finset.card_le_card hsub
            have hc2 := Finset.card_erase_add_one hg_in_Tfilt
            have hc3 := Finset.card_erase_add_one ha_in
            dsimp only [ls']; omega
          · have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ T.filter (directs₂ r₁ r₂ f) :=
              Finset.filter_subset_filter _ hR
            have hc1 := Finset.card_le_card hsub
            have hc2 : (ls' f).card = (ls f).card := by
              dsimp only [ls']; rw [Finset.erase_eq_of_notMem ha_in]
            omega
        obtain ⟨cR, hcR_mem, hcR_prop⟩ := ih R (hR.trans hTE) hRc ls' hRls
        let c : α × β → γ := fun f => if f ∈ K then a else cR f
        refine ⟨c, ?_, ?_⟩
        · intro f hfT
          by_cases hfK : f ∈ K
          · dsimp only [c]; rw [if_pos hfK]; exact (Finset.mem_filter.mp (hKW hfK)).2
          · dsimp only [c]; rw [if_neg hfK]
            exact Finset.mem_of_mem_erase (hcR_mem f (Finset.mem_sdiff.mpr ⟨hfT, hfK⟩))
        · intro f₁ hf₁ f₂ hf₂ hne hadj
          by_cases h1 : f₁ ∈ K <;> by_cases h2 : f₂ ∈ K
          · exact (hki f₁ h1 f₂ h2 hne hadj).elim
          · dsimp only [c]; rw [if_pos h1, if_neg h2]
            have hmem := hcR_mem f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩)
            exact (Finset.mem_erase.mp hmem).1.symm
          · dsimp only [c]; rw [if_neg h1, if_pos h2]
            have hmem := hcR_mem f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩)
            exact (Finset.mem_erase.mp hmem).1
          · dsimp only [c]; rw [if_neg h1, if_neg h2]
            exact hcR_prop f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩) f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩) hne hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
  exact aux E.card E Subset.rfl le_rfl lists hl

end E19H2R1H1


namespace E19TargetBEngine

open Finset E19PairwiseBCollision E19H2R1H1 E19Agent9
open scoped Classical

/-- Greedy `k`-coloring of any `(k - 1)`-degenerate hypergraph `F`. -/
private theorem color_of_k_degenerate {n k : ℕ} (hk : 0 < k) (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < k) :
    ∃ c : Finset (Fin n) → Fin k,
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  have aux : ∀ m : ℕ, ∀ S ⊆ F, S.card ≤ m →
      ∃ c : Finset (Fin n) → Fin k,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
    intro m
    induction m with
    | zero =>
      intro S _ hS0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)
      exact ⟨fun _ => ⟨0, hk⟩, by simp [hSe]⟩
    | succ m ih =>
      intro S hSF hSm
      by_cases hne : S.Nonempty
      · obtain ⟨a, haS, hadeg⟩ := hdeg S hSF hne
        have hS'card : (S.erase a).card ≤ m := by
          have := Finset.card_erase_add_one haS; omega
        obtain ⟨c, hc⟩ := ih (S.erase a) ((Finset.erase_subset a S).trans hSF) hS'card
        let neigh := (S.erase a).filter (fun b => (a ∩ b).Nonempty)
        have hforb_lt : (neigh.image c).card < k := Finset.card_image_le.trans_lt hadeg
        have hpos : 0 < (Finset.univ \ neigh.image c).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image c))
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
        have hcol_not : col ∉ neigh.image c := (Finset.mem_sdiff.mp hcol).2
        let c' (x : Finset (Fin n)) : Fin k := if x = a then col else c x
        refine ⟨c', fun x hxS y hyS hxy hmeet => ?_⟩
        by_cases hxa : x = a <;> by_cases hya : y = a
        · exact (hxy (hxa.trans hya.symm)).elim
        · dsimp only [c']; rw [if_pos hxa, if_neg hya]
          intro heq
          exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, hyS⟩, hxa ▸ hmeet⟩, heq.symm⟩)
        · dsimp only [c']; rw [if_neg hxa, if_pos hya]
          intro heq
          have hmeet' : (a ∩ x).Nonempty := by rw [← hya, Finset.inter_comm]; exact hmeet
          exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxS⟩, hmeet'⟩, heq⟩)
        · dsimp only [c']; rw [if_neg hxa, if_neg hya]
          exact hc x (Finset.mem_erase.mpr ⟨hxa, hxS⟩) y (Finset.mem_erase.mpr ⟨hya, hyS⟩) hxy hmeet
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨fun _ => ⟨0, hk⟩, by simp [hne]⟩
  exact aux F.card F Subset.rfl le_rfl

/-- Extend a proper `n`-coloring of `L3 ∪ E*` to all of `L` whenever `E* ⊆ L2` is a maximal High-Slack core
(i.e. every strictly larger `F` with `E* ⊂ F ⊆ L2` has an edge `e ∈ F \ E*` with `deg_F(u) + deg_F(v) + t(u) + t(v) ≤ n + 1`). -/
private theorem extend_from_high_slack_core {n : ℕ} (_hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : Finset (Fin n) → Fin n)
    (hc3 : ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hE0_max : ∀ F ⊆ L.filter (fun a => a.card = 2), E0 ⊆ F → E0 ≠ F →
      ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ n + 1)
    (cE0 : Finset (Fin n) → Fin n)
    (hcE0 : ∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂)
    (hcE03 : ∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have aux : ∀ m : ℕ, ∀ F ⊆ L2, E0 ⊆ F → (F \ E0).card ≤ m →
      ∃ cF : Finset (Fin n) → Fin n,
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cF e₁ ≠ cF e₂) ∧
        (∀ e ∈ F, ∀ a ∈ L3, (e ∩ a).Nonempty → cF e ≠ c3 a) := by
    intro m
    induction m with
    | zero =>
      intro F _ hE0F hcard0
      have hdiff : F \ E0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      have hFeq : F = E0 := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff) hE0F
      rw [hFeq]; exact ⟨cE0, hcE0, hcE03⟩
    | succ m ih =>
      intro F hFL2 hE0F hcard
      by_cases hEq : E0 = F
      · rw [← hEq]; exact ⟨cE0, hcE0, hcE03⟩
      · obtain ⟨e, heFE, u, hue, v, hve, huv, hslack⟩ := hE0_max F hFL2 hE0F hEq
        obtain ⟨heF, henot0⟩ := Finset.mem_sdiff.mp heFE
        have he2 : e.card = 2 := (Finset.mem_filter.mp (hFL2 heF)).2
        have he_eq : e = {u, v} := by
          have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])).symm
        have hE0_sub_er : E0 ⊆ F.erase e := fun f hf =>
          Finset.mem_erase.mpr ⟨fun h => henot0 (h ▸ hf), hE0F hf⟩
        have hcard_er : ((F.erase e) \ E0).card ≤ m := by
          have heq_diff : (F.erase e) \ E0 = (F \ E0).erase e := by
            ext f; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [heq_diff]
          have := Finset.card_erase_add_one heFE; omega
        obtain ⟨cF, hcF, hcF3⟩ := ih (F.erase e) ((Finset.erase_subset e F).trans hFL2) hE0_sub_er hcard_er
        let neighF := (F.erase e).filter (fun f => (e ∩ f).Nonempty)
        let neigh3 := L3.filter (fun a => (e ∩ a).Nonempty)
        let forb := neighF.image cF ∪ neigh3.image c3
        have hneighF_sub : neighF ⊆ (F.filter fun f => u ∈ f).erase e ∪ (F.filter fun f => v ∈ f).erase e := by
          intro f hf
          obtain ⟨hfer, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hf
          obtain ⟨hfe, hfF⟩ := Finset.mem_erase.mp hfer
          obtain ⟨hxe, hxf⟩ := Finset.mem_inter.mp hx
          rw [he_eq] at hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨hfF, hxf⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨hfF, hxf⟩⟩)
        have hneigh3_sub : neigh3 ⊆ L3.filter (fun a => u ∈ a) ∪ L3.filter (fun a => v ∈ a) := by
          intro a ha
          obtain ⟨ha3, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
          obtain ⟨hxe, hxa⟩ := Finset.mem_inter.mp hx
          rw [he_eq] at hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
        have hFu_pos := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heF, hue⟩ : e ∈ F.filter fun f => u ∈ f)
        have hFv_pos := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heF, hve⟩ : e ∈ F.filter fun f => v ∈ f)
        have hforb_lt : forb.card < n := by
          have h1 := Finset.card_union_le (neighF.image cF) (neigh3.image c3)
          have h2 : (neighF.image cF).card ≤ neighF.card := Finset.card_image_le
          have h3 : (neigh3.image c3).card ≤ neigh3.card := Finset.card_image_le
          have h4 := (Finset.card_le_card hneighF_sub).trans (Finset.card_union_le _ _)
          have h5 := (Finset.card_le_card hneigh3_sub).trans (Finset.card_union_le _ _)
          dsimp only [forb, L3] at h5 hslack ⊢; omega
        have hpos : 0 < (Finset.univ \ forb).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forb)
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
        have hcol_not : col ∉ forb := (Finset.mem_sdiff.mp hcol).2
        let cF' (f : Finset (Fin n)) : Fin n := if f = e then col else cF f
        refine ⟨cF', ?_, ?_⟩
        · intro f₁ hf₁ f₂ hf₂ hne12 hmeet
          by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
          · exact (hne12 (h1.trans h2.symm)).elim
          · dsimp only [cF']; rw [if_pos h1, if_neg h2]
            intro heq
            exact hcol_not (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨f₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hf₂⟩, h1 ▸ hmeet⟩, heq.symm⟩))
          · dsimp only [cF']; rw [if_neg h1, if_pos h2]
            intro heq
            have hmeet' : (e ∩ f₁).Nonempty := by rw [← h2, Finset.inter_comm]; exact hmeet
            exact hcol_not (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hf₁⟩, hmeet'⟩, heq⟩))
          · dsimp only [cF']; rw [if_neg h1, if_neg h2]
            exact hcF f₁ (Finset.mem_erase.mpr ⟨h1, hf₁⟩) f₂ (Finset.mem_erase.mpr ⟨h2, hf₂⟩) hne12 hmeet
        · intro f hf a ha3 hmeet
          by_cases hfe : f = e
          · dsimp only [cF']; rw [if_pos hfe]
            intro heq
            exact hcol_not (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨ha3, hfe ▸ hmeet⟩, heq.symm⟩))
          · dsimp only [cF']; rw [if_neg hfe]
            exact hcF3 f (Finset.mem_erase.mpr ⟨hfe, hf⟩) a ha3 hmeet
  obtain ⟨c2, hc2, hc23⟩ := aux (L2 \ E0).card L2 Subset.rfl hE0L2 le_rfl
  let c : L → Fin n := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := fun a ha => by
    have := hsize a ha
    by_cases h3 : 3 ≤ a.card
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h3⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  dsimp only [c] at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [if_pos hA, if_pos hB] at hceq
    exact hc3 A.1 A.2 hA B.1 B.2 hB (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hA, if_neg hB] at hceq
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    exact hc23 B.1 hBL2 A.1 (Finset.mem_filter.mpr ⟨A.2, hA⟩) (by rwa [Finset.inter_comm]) hceq.symm
  · rw [if_neg hA, if_pos hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    exact hc23 A.1 hAL2 B.1 (Finset.mem_filter.mpr ⟨B.2, hB⟩) hmeet hceq
  · rw [if_neg hA, if_neg hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    exact hc2 A.1 hAL2 B.1 hBL2 (fun h => hne (Subtype.ext h)) hmeet hceq

/-- Color a subcubic subset `E0 ⊆ L2` avoiding `c3(L3)` via Vizing + Subcubic list-edge-coloring. -/
private theorem color_subcubic_subset {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : Finset (Fin n) → Fin n)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hdeg3 : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ 3) :
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have h2E0 : ∀ e ∈ E0, e.card = 2 := fun e he => (Finset.mem_filter.mp (hE0L2 he)).2
  let avail : Finset (Fin n) → Finset (Fin n) := fun e =>
    Finset.univ \ ((L3.filter fun a => (e ∩ a).Nonempty).image c3)
  have hlist : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      2 + (E0.filter fun e' => u ∈ e').card + (E0.filter fun e' => v ∈ e').card ≤ 2 * (avail e).card := by
    intro e he u hu v hv huv
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2E0 e he])).symm
    let forb := (L3.filter fun a => (e ∩ a).Nonempty).image c3
    have hsub_forb : L3.filter (fun a => (e ∩ a).Nonempty) ⊆
        (L3.filter fun a => u ∈ a) ∪ (L3.filter fun a => v ∈ a) := by
      intro a ha
      obtain ⟨ha3, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxe, hxa⟩ := Finset.mem_inter.mp hx
      rw [he_eq] at hxe; simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
    have hforb_le : forb.card ≤ (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card :=
      Finset.card_image_le.trans ((Finset.card_le_card hsub_forb).trans (Finset.card_union_le _ _))
    have hav_card : (avail e).card = n - forb.card := by
      dsimp only [avail, forb]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hEu : (E0.filter fun f => u ∈ f).card ≤ (L2.filter fun f => u ∈ f).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hE0L2)
    have hEv : (E0.filter fun f => v ∈ f).card ≤ (L2.filter fun f => v ∈ f).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hE0L2)
    have hu1 := deg2_add_two_t_le hsize hlin hcov u
    have hv1 := deg2_add_two_t_le hsize hlin hcov v
    have hn2 : 2 ≤ n := by
      have := u.isLt; have := v.isLt
      have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
    dsimp only [L2, L3] at *; omega
  obtain ⟨c2, hc2_mem, hc2⟩ :=
    E19Agent9Subcubic.list_color_subcubic_edges hn
      (fun E' h2E hdeg => vizing_edge_coloring E' 3 h2E hdeg)
      E0.card E0 avail rfl h2E0 hdeg3 hlist
  refine ⟨c2, hc2, fun e he a ha hmeet hceq => ?_⟩
  have hnot : c2 e ∉ (L3.filter fun b => (e ∩ b).Nonempty).image c3 :=
    (Finset.mem_sdiff.mp (hc2_mem e he)).2
  exact hnot (hceq ▸ Finset.mem_image_of_mem c3 (Finset.mem_filter.mpr ⟨ha, hmeet⟩))

/-- Color a bipartite subset `E0 ⊆ L2` avoiding `c3(L3)` via König + Galvin `color_from_two_ranks`. -/
private theorem color_bipartite_galvin_subset {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (c3 : Finset (Fin n) → Fin n)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (A : Finset (Fin n)) (hbip : ∀ e ∈ E0, (e ∩ A).card = 1)
    (D : ℕ) (hD : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D)
    (hgalv : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      D + ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
      ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ n) :
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let z0 : Fin n := ⟨0, hn⟩
  by_cases hE0e : E0 = ∅
  · exact ⟨fun _ => z0, by simp [hE0e], by simp [hE0e]⟩
  have hD_pos : 1 ≤ D := by
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE0e
    have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 he)).2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hpos : 1 ≤ (E0.filter fun f => u ∈ f).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
    have hDu : (E0.filter fun f => u ∈ f).card ≤ D := hD u; omega
  let B := Finset.univ \ A
  let G : Finset (Fin n × Fin n) := (A ×ˢ B).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ E0)
  have hG_sub : G ⊆ A ×ˢ B := Finset.filter_subset _ _
  have hrow_le : ∀ x : Fin n, (G.filter fun p => p.1 = x).card ≤ D := by
    intro x
    have himg : (G.filter fun p => p.1 = x).image (fun p => ({p.1, p.2} : Finset (Fin n))) ⊆
        E0.filter (fun e => x ∈ e) := fun e he => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hpG, hp1⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).2, Finset.mem_insert.mpr (Or.inl hp1.symm)⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
        (↑(G.filter fun p => p.1 = x) : Set (Fin n × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      have hfst : p₁.1 = p₂.1 := h1.2.trans h2.2.symm
      have hp1A : p₁.1 ∈ A := (Finset.mem_product.mp (hG_sub h1.1)).1
      have hp1B : p₁.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG_sub h1.1)).2).2
      dsimp only at heq
      have hmem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hmem with h | h
      · exact (hp1B (h ▸ hfst ▸ hp1A)).elim
      · exact Prod.ext hfst (Finset.mem_singleton.mp h)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (hD x)
  have hcol_le : ∀ y : Fin n, (G.filter fun p => p.2 = y).card ≤ D := by
    intro y
    have himg : (G.filter fun p => p.2 = y).image (fun p => ({p.1, p.2} : Finset (Fin n))) ⊆
        E0.filter (fun e => y ∈ e) := fun e he => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hpG, hp2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).2, Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hp2.symm)⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
        (↑(G.filter fun p => p.2 = y) : Set (Fin n × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      have hsnd : p₁.2 = p₂.2 := h1.2.trans h2.2.symm
      have hp1A : p₁.1 ∈ A := (Finset.mem_product.mp (hG_sub h1.1)).1
      have hp2B : p₂.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG_sub h2.1)).2).2
      dsimp only at heq
      have hmem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact Prod.ext h hsnd
      · exact (hp2B (Finset.mem_singleton.mp h ▸ hp1A)).elim
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (hD y)
  obtain ⟨cK, hcKL, hcKR⟩ := E19AsympBlock.bipartite_edge_coloring G D hrow_le hcol_le
  let r₁ (p : Fin n × Fin n) : ℕ := if h : p ∈ G then (cK ⟨p, h⟩).val else 0
  let r₂ (p : Fin n × Fin n) : ℕ := if h : p ∈ G then (D - 1) - (cK ⟨p, h⟩).val else 0
  let lists (p : Fin n × Fin n) : Finset (Fin n) :=
    Finset.univ \ ((L3.filter fun a => p.1 ∈ a).image c3 ∪ (L3.filter fun a => p.2 ∈ a).image c3)
  have hdeg : ∀ p ∈ G, (G.filter (directs₂ r₁ r₂ p)).card < (lists p).card := by
    intro p hpG
    have hpA : p.1 ∈ A := (Finset.mem_product.mp (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG_sub hpG)).2).2
    have hne12 : p.1 ≠ p.2 := fun h => hpB (h ▸ hpA)
    have hpairE0 : ({p.1, p.2} : Finset (Fin n)) ∈ E0 := (Finset.mem_filter.mp hpG).2
    have hL_ge : D ≤ (lists p).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ((L3.filter fun a => p.1 ∈ a).image c3 ∪ (L3.filter fun a => p.2 ∈ a).image c3))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_union_le ((L3.filter fun a => p.1 ∈ a).image c3) ((L3.filter fun a => p.2 ∈ a).image c3)
      have h3 : ((L3.filter fun a => p.1 ∈ a).image c3).card ≤ (L3.filter fun a => p.1 ∈ a).card := Finset.card_image_le
      have h4 : ((L3.filter fun a => p.2 ∈ a).image c3).card ≤ (L3.filter fun a => p.2 ∈ a).card := Finset.card_image_le
      have h5 := hgalv {p.1, p.2} hpairE0 p.1 (Finset.mem_insert_self _ _) p.2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne12
      dsimp only [lists, L3] at *; omega
    have hout1 : (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).card ≤ r₁ p := by
      let S := (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).image r₁
      have hcard_eq : S.card = (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).card := by
        refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
        by_contra hne
        have hc : cK ⟨q₁, h1.1⟩ = cK ⟨q₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₁] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq; exact heq
        exact hcKL ⟨q₁, h1.1⟩ ⟨q₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (Finset.card_le_card fun k hk => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.2).trans (by rw [Finset.card_range])
    have hout2 : (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).card ≤ r₂ p := by
      let S := (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).image r₂
      have hcard_eq : S.card = (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).card := by
        refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
        by_contra hne
        have hc : cK ⟨q₁, h1.1⟩ = cK ⟨q₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₂] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq
          have hlt1 := (cK ⟨q₁, h1.1⟩).isLt; have hlt2 := (cK ⟨q₂, h2.1⟩).isLt; omega
        exact hcKR ⟨q₁, h1.1⟩ ⟨q₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (Finset.card_le_card fun k hk => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.2).trans (by rw [Finset.card_range])
    have hdir_sub : G.filter (directs₂ r₁ r₂ p) ⊆
        G.filter (fun q => q.1 = p.1 ∧ r₁ q < r₁ p) ∪ G.filter (fun q => q.2 = p.2 ∧ r₂ q < r₂ p) := by
      intro q hq
      obtain ⟨hqG, hdir⟩ := Finset.mem_filter.mp hq
      rcases hdir with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqG, h2.symm, hlt⟩)
    have hdir_le := (Finset.card_le_card hdir_sub).trans (Finset.card_union_le _ _)
    have hsum_r : r₁ p + r₂ p = D - 1 := by
      dsimp only [r₁, r₂]; rw [dif_pos hpG, dif_pos hpG]; have := (cK ⟨p, hpG⟩).isLt; omega
    omega
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0
    (fun p hp q hq hne h1 => by
      intro heq; dsimp only [r₁] at heq; rw [dif_pos hp, dif_pos hq] at heq
      exact hcKL ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h)) h1 (Fin.ext heq))
    (fun p hp q hq hne h2 => by
      intro heq; dsimp only [r₂] at heq; rw [dif_pos hp, dif_pos hq] at heq
      have hlt1 := (cK ⟨p, hp⟩).isLt; have hlt2 := (cK ⟨q, hq⟩).isLt
      exact hcKR ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h)) h2 (Fin.ext (by omega)))
    lists hdeg
  have hrep_ex : ∀ e ∈ E0, ∃ p ∈ G, e = {p.1, p.2} := by
    intro e he
    have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 he)).2
    have h1A : (e ∩ A).card = 1 := hbip e he
    have h1B : (e \ A).card = 1 := by have := Finset.card_sdiff_add_card_inter e A; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1A
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1B
    have hu_mem : u ∈ e ∩ A := hu ▸ Finset.mem_singleton_self u
    have hv_mem : v ∈ e \ A := hv ▸ Finset.mem_singleton_self v
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv_mem).2 (h ▸ (Finset.mem_inter.mp hu_mem).2)
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_inter.mp hu_mem).1
        · exact (Finset.mem_sdiff.mp hv_mem).1
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])).symm
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp hu_mem).2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv_mem).2⟩⟩,
      he_eq ▸ he⟩, he_eq⟩
  let cE0 (e : Finset (Fin n)) : Fin n := if h : e ∈ E0 then cG (hrep_ex e h).choose else z0
  refine ⟨cE0, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne hmeet heq
    dsimp only [cE0] at heq; rw [dif_pos he₁, dif_pos he₂] at heq
    set p := (hrep_ex e₁ he₁).choose
    set q := (hrep_ex e₂ he₂).choose
    have hpG : p ∈ G := (hrep_ex e₁ he₁).choose_spec.1
    have hqG : q ∈ G := (hrep_ex e₂ he₂).choose_spec.1
    have hpe : e₁ = {p.1, p.2} := (hrep_ex e₁ he₁).choose_spec.2
    have hqe : e₂ = {q.1, q.2} := (hrep_ex e₂ he₂).choose_spec.2
    have hpq_ne : p ≠ q := fun h => hne (hpe.trans (h ▸ hqe.symm))
    obtain ⟨w, hw⟩ := hmeet
    have hw1 : w ∈ ({p.1, p.2} : Finset (Fin n)) := hpe ▸ (Finset.mem_inter.mp hw).1
    have hw2 : w ∈ ({q.1, q.2} : Finset (Fin n)) := hqe ▸ (Finset.mem_inter.mp hw).2
    have hpA : p.1 ∈ A := (Finset.mem_product.mp (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG_sub hpG)).2).2
    have hqA : q.1 ∈ A := (Finset.mem_product.mp (hG_sub hqG)).1
    have hqB : q.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG_sub hqG)).2).2
    have hadj : adjacent p q := by
      rcases Finset.mem_insert.mp hw1 with rfl | h1 <;> rcases Finset.mem_insert.mp hw2 with h2 | h2
      · exact Or.inl h2
      · exact (hqB (Finset.mem_singleton.mp h2 ▸ hpA)).elim
      · exact (hpB (Finset.mem_singleton.mp h1 ▸ h2 ▸ hqA)).elim
      · exact Or.inr ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2))
    exact hcG_prop p hpG q hqG hpq_ne hadj heq
  · intro e he a ha3 ⟨w, hw⟩ heq
    dsimp only [cE0] at heq; rw [dif_pos he] at heq
    set p := (hrep_ex e he).choose
    have hpG : p ∈ G := (hrep_ex e he).choose_spec.1
    have hpe : e = {p.1, p.2} := (hrep_ex e he).choose_spec.2
    have hnot := (Finset.mem_sdiff.mp (hcG_mem p hpG)).2
    have hwe : w ∈ ({p.1, p.2} : Finset (Fin n)) := hpe ▸ (Finset.mem_inter.mp hw).1
    have hwa : w ∈ a := (Finset.mem_inter.mp hw).2
    rcases Finset.mem_insert.mp hwe with rfl | h2
    · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha3, hwa⟩, heq.symm⟩))
    · rw [Finset.mem_singleton.mp h2] at hwa
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha3, hwa⟩, heq.symm⟩))

/-- Color `E0 ⊆ L2` via Vizing into colors `{k, ..., k + D}` disjoint from `{0, ..., k - 1}`! -/
private theorem color_disjoint_vizing_subset {n k D : ℕ} (hkD : k + D + 1 ≤ n)
    (L : Finset (Finset (Fin n)))
    (c3k : Finset (Fin n) → Fin k)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hD : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D) :
    let c3 : Finset (Fin n) → Fin n := fun a => ⟨(c3k a).val, by have := (c3k a).isLt; omega⟩
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  classical
  intro c3
  have h2E0 : ∀ e ∈ E0, e.card = 2 := fun e he => (Finset.mem_filter.mp (hE0L2 he)).2
  obtain ⟨col, hprop⟩ := vizing_edge_coloring E0 D h2E0 hD
  let cE0 (e : Finset (Fin n)) : Fin n :=
    if h : e ∈ E0 then ⟨k + (col ⟨e, h⟩).val, by have := (col ⟨e, h⟩).isLt; omega⟩
    else ⟨k, by omega⟩
  refine ⟨cE0, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne hmeet heq
    dsimp only [cE0] at heq; rw [dif_pos he₁, dif_pos he₂] at heq
    have hval : (col ⟨e₁, he₁⟩).val = (col ⟨e₂, he₂⟩).val := by have := Fin.mk.inj heq; omega
    exact hprop ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ (fun h => hne (congrArg Subtype.val h)) hmeet (Fin.ext hval)
  · intro e he a _ _ heq
    dsimp only [cE0, c3] at heq; rw [dif_pos he] at heq
    have h1 := Fin.mk.inj heq; have h2 := (c3k a).isLt; omega

end E19TargetBEngine

namespace E19FisherNAdd2

open Finset
open scoped Classical

/-- Non-Uniform Fisher's Inequality (Majumdar 1953) via `ℚ`-rank of incidence map. -/
private lemma pairwise_inter_card_le {n : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ F, 2 ≤ a.card)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card = 1) :
    F.card ≤ n := by
  classical
  let f : (↥F → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x v => ∑ a : ↥F, if v ∈ a.1 then x a else 0
      map_add' := fun x y => by
        ext v; dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h]
      map_smul' := fun r x => by
        ext v; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsq0 : ∑ v : Fin n, (f x v) ^ 2 = 0 := by simp [hx]
    have hexpand : ∑ v : Fin n, (f x v) ^ 2 =
        ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 + (∑ a : ↥F, x a) ^ 2 := by
      have h1 : ∀ v : Fin n, (f x v) ^ 2 =
          ∑ a : ↥F, ∑ b : ↥F, if v ∈ a.1 ∩ b.1 then x a * x b else 0 := by
        intro v
        rw [sq, show f x v = ∑ a : ↥F, if v ∈ a.1 then x a else 0 from rfl, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : v ∈ a.1 <;> by_cases hb : v ∈ b.1 <;> simp [ha, hb]
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ a : ↥F, ∑ b : ↥F, ((a.1 ∩ b.1).card : ℚ) * (x a * x b)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : Finset.univ.filter (fun v => v ∈ a.1 ∩ b.1) = a.1 ∩ b.1 := by ext v; simp
        rw [this]
      · have h2 : (∑ a : ↥F, x a) ^ 2 = ∑ a : ↥F, ∑ b : ↥F, x a * x b := by
          rw [sq, Finset.sum_mul_sum]
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : ((a.1 ∩ a.1).card : ℚ) * (x a * x a) =
            ((a.1.card : ℚ) - 1) * (x a) ^ 2 + x a * x a := by
          rw [Finset.inter_self, sq]; ring
        have hoff : ∑ b ∈ Finset.univ.erase a, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) =
            ∑ b ∈ Finset.univ.erase a, x a * x b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h.symm)
          rw [hlin a.1 a.2 b.1 b.2 hne]; simp
        rw [hdiag, hoff]; ring
    rw [hexpand] at hsq0
    have hterm_nn : ∀ a : ↥F, 0 ≤ ((a.1.card : ℚ) - 1) * (x a) ^ 2 := fun a => by
      have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 := Finset.sum_nonneg fun a _ => hterm_nn a
    have hsq_nn : 0 ≤ (∑ a : ↥F, x a) ^ 2 := sq_nonneg _
    have hsum0 : ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 = 0 := by linarith
    ext a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nn b)).mp hsum0 a (Finset.mem_univ a)
    have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
    have hxsq : (x a) ^ 2 = 0 := (mul_eq_zero.mp ha0).resolve_left (by linarith)
    exact sq_eq_zero_iff.mp hxsq
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hrank

/-- Exact `|S| = n + 2` `n`-colorability theorem: EVERY linear family `S` of `n + 2` blocks of size `≥ 2`
on `Fin n` (`n ≥ 2`) admits a proper `n`-coloring (via Non-Uniform Fisher + disjoint-pair/triple dichotomy). -/
private theorem color_linear_card_n_add_2 {n : ℕ} (hn : 2 ≤ n) (S : Finset (Finset (Fin n)))
    (hcard : S.card = n + 2)
    (hsize : ∀ a ∈ S, 2 ≤ a.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  -- Step 1: Must exist a disjoint pair (a0, b0) in S (else Fisher gives n + 2 ≤ n)
  have hpair_ex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Disjoint a b := by
    by_contra hno
    push Not at hno
    have h1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hne_d : ¬ Disjoint a b := hno a ha b hb hne
      have hpos : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hne_d)
      have hle1 := hlin a ha b hb hne; omega
    have hfish := pairwise_inter_card_le S hsize h1; omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hdisj₀⟩ := hpair_ex
  -- Step 2: Check if there is a disjoint pair in S.erase a0 (must exist by Fisher on S.erase a0 of card n + 1!)
  have hex_not_a0 : ∃ x ∈ S.erase a₀, ∃ y ∈ S.erase a₀, x ≠ y ∧ Disjoint x y := by
    by_contra hno; push Not at hno
    have h1 : ∀ a ∈ S.erase a₀, ∀ b ∈ S.erase a₀, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hpos : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hno a ha b hb hne))
      have hle1 := hlin a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne; omega
    have hfish := pairwise_inter_card_le (S.erase a₀) (fun a ha => hsize a (Finset.mem_of_mem_erase ha)) h1
    rw [Finset.card_erase_of_mem ha₀] at hfish; omega
  -- Step 3: Check if there is a disjoint pair in S.erase b0 (must exist by Fisher on S.erase b0 of card n + 1!)
  have hex_not_b0 : ∃ x ∈ S.erase b₀, ∃ y ∈ S.erase b₀, x ≠ y ∧ Disjoint x y := by
    by_contra hno; push Not at hno
    have h1 : ∀ a ∈ S.erase b₀, ∀ b ∈ S.erase b₀, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hpos : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hno a ha b hb hne))
      have hle1 := hlin a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne; omega
    have hfish := pairwise_inter_card_le (S.erase b₀) (fun a ha => hsize a (Finset.mem_of_mem_erase ha)) h1
    rw [Finset.card_erase_of_mem hb₀] at hfish; omega
  -- Either we have 2 disjoint pairs {p1,q1} and {p2,q2} (4 distinct blocks), OR a disjoint triple {a0, b0, c0}!
  have htrich :
      (∃ a₁ ∈ S, ∃ b₁ ∈ S, ∃ a₂ ∈ S, ∃ b₂ ∈ S,
        a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ ∧ Disjoint a₁ b₁ ∧ Disjoint a₂ b₂) ∨
      (∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S,
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ Disjoint a₁ a₂ ∧ Disjoint a₁ a₃ ∧ Disjoint a₂ a₃) := by
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hd₁⟩ := hex_not_a0
    obtain ⟨hx1ne, hx1S⟩ := Finset.mem_erase.mp hx₁
    obtain ⟨hy1ne, hy1S⟩ := Finset.mem_erase.mp hy₁
    by_cases h1 : x₁ ≠ b₀ ∧ y₁ ≠ b₀
    · exact Or.inl ⟨a₀, ha₀, b₀, hb₀, x₁, hx1S, y₁, hy1S, hab₀, hx1ne.symm, hy1ne.symm, h1.1.symm, h1.2.symm, hxy₁, hdisj₀, hd₁⟩
    · -- One of x₁, y₁ equals b₀, so there exists z₁ ∈ S \ {a₀, b₀} disjoint from b₀!
      have hz1 : ∃ z₁ ∈ S, z₁ ≠ a₀ ∧ z₁ ≠ b₀ ∧ Disjoint b₀ z₁ := by
        by_cases hxb : x₁ = b₀
        · exact ⟨y₁, hy1S, hy1ne, hxb ▸ hxy₁.symm, hxb ▸ hd₁⟩
        · have hyb : y₁ = b₀ := by tauto
          exact ⟨x₁, hx1S, hx1ne, hxb, hyb ▸ hd₁.symm⟩
      obtain ⟨z₁, hz1S, hz1a, hz1b, hdz1⟩ := hz1
      obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂, hd₂⟩ := hex_not_b0
      obtain ⟨hx2ne, hx2S⟩ := Finset.mem_erase.mp hx₂
      obtain ⟨hy2ne, hy2S⟩ := Finset.mem_erase.mp hy₂
      by_cases h2 : x₂ ≠ a₀ ∧ y₂ ≠ a₀
      · exact Or.inl ⟨a₀, ha₀, b₀, hb₀, x₂, hx2S, y₂, hy2S, hab₀, h2.1.symm, h2.2.symm, hx2ne.symm, hy2ne.symm, hxy₂, hdisj₀, hd₂⟩
      · have hz2 : ∃ z₂ ∈ S, z₂ ≠ a₀ ∧ z₂ ≠ b₀ ∧ Disjoint a₀ z₂ := by
          by_cases hxa : x₂ = a₀
          · exact ⟨y₂, hy2S, hxa ▸ hxy₂.symm, hy2ne, hxa ▸ hd₂⟩
          · have hya : y₂ = a₀ := by tauto
            exact ⟨x₂, hx2S, hxa, hx2ne, hya ▸ hd₂.symm⟩
        obtain ⟨z₂, hz2S, hz2a, hz2b, hdz2⟩ := hz2
        by_cases hz : z₁ = z₂
        · exact Or.inr ⟨a₀, ha₀, b₀, hb₀, z₁, hz1S, hab₀, hz1a.symm, hz1b.symm, hdisj₀, hz ▸ hdz2, hdz1⟩
        · exact Or.inl ⟨a₀, ha₀, z₂, hz2S, b₀, hb₀, z₁, hz1S, hz2a.symm, hab₀, hz1a.symm, hz2b, Ne.symm hz, hz1b.symm, hdz2, hdz1⟩
  rcases htrich with
    ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, h1, h2, h3, h4, h5, h6, hd1, hd2⟩ |
    ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23, hd12, hd13, hd23⟩
  · -- Color {a₁, b₁} ↦ 0, {a₂, b₂} ↦ 1, remaining n - 2 blocks ↦ 2..n-1
    let rem := S \ {a₁, b₁, a₂, b₂}
    have hfour_sub : ({a₁, b₁, a₂, b₂} : Finset (Finset (Fin n))) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hfour_card : ({a₁, b₁, a₂, b₂} : Finset (Finset (Fin n))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3, h4, h5, h6]
    have hrem_card : rem.card = n - 2 := by
      have := Finset.card_sdiff_add_card_eq_card hfour_sub; dsimp only [rem]; omega
    let erem := rem.equivFin
    let c (x : Finset (Fin n)) : Fin n :=
      if x = a₁ ∨ x = b₁ then ⟨0, by omega⟩
      else if x = a₂ ∨ x = b₂ then ⟨1, by omega⟩
      else if h : x ∈ rem then ⟨2 + (erem ⟨x, h⟩).val, by have := (erem ⟨x, h⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    refine ⟨c, fun x hxS y hyS hxy hmeet heq => ?_⟩
    have hx_rem : ¬ (x = a₁ ∨ x = b₁) → ¬ (x = a₂ ∨ x = b₂) → x ∈ rem := fun hA hB =>
      Finset.mem_sdiff.mpr ⟨hxS, by simp [hA, hB]⟩
    have hy_rem : ¬ (y = a₁ ∨ y = b₁) → ¬ (y = a₂ ∨ y = b₂) → y ∈ rem := fun hA hB =>
      Finset.mem_sdiff.mpr ⟨hyS, by simp [hA, hB]⟩
    dsimp only [c] at heq
    by_cases hx1 : x = a₁ ∨ x = b₁ <;> by_cases hy1 : y = a₁ ∨ y = b₁
    · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact hxy rfl
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd1)
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd1.symm)
      · exact hxy rfl
    · rw [if_pos hx1, if_neg hy1] at heq
      by_cases hy2 : y = a₂ ∨ y = b₂
      · rw [if_pos hy2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, if_pos hy1] at heq
      by_cases hx2 : x = a₂ ∨ x = b₂
      · rw [if_pos hx2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      by_cases hx2 : x = a₂ ∨ x = b₂ <;> by_cases hy2 : y = a₂ ∨ y = b₂
      · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
        · exact hxy rfl
        · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd2)
        · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd2.symm)
        · exact hxy rfl
      · rw [if_pos hx2, if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2), if_pos hy2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2), if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq
        have hval : (erem ⟨x, hx_rem hx1 hx2⟩).val = (erem ⟨y, hy_rem hy1 hy2⟩).val := by
          have := Fin.mk.inj heq; omega
        exact hxy (congrArg Subtype.val (erem.injective (Fin.ext hval)))
  · -- Color {a₁, a₂, a₃} ↦ 0, remaining n - 1 blocks ↦ 1..n-1
    let rem := S \ {a₁, a₂, a₃}
    have hthree_sub : ({a₁, a₂, a₃} : Finset (Finset (Fin n))) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hthree_card : ({a₁, a₂, a₃} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h23]
    have hrem_card : rem.card = n - 1 := by
      have := Finset.card_sdiff_add_card_eq_card hthree_sub; dsimp only [rem]; omega
    let erem := rem.equivFin
    let c (x : Finset (Fin n)) : Fin n :=
      if x = a₁ ∨ x = a₂ ∨ x = a₃ then ⟨0, by omega⟩
      else if h : x ∈ rem then ⟨1 + (erem ⟨x, h⟩).val, by have := (erem ⟨x, h⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    refine ⟨c, fun x hxS y hyS hxy hmeet heq => ?_⟩
    have hx_rem : ¬ (x = a₁ ∨ x = a₂ ∨ x = a₃) → x ∈ rem := fun hA =>
      Finset.mem_sdiff.mpr ⟨hxS, by simp [hA]⟩
    have hy_rem : ¬ (y = a₁ ∨ y = a₂ ∨ y = a₃) → y ∈ rem := fun hA =>
      Finset.mem_sdiff.mpr ⟨hyS, by simp [hA]⟩
    dsimp only [c] at heq
    by_cases hx1 : x = a₁ ∨ x = a₂ ∨ x = a₃ <;> by_cases hy1 : y = a₁ ∨ y = a₂ ∨ y = a₃
    · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
      · exact hxy rfl
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd12)
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd13)
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd12.symm)
      · exact hxy rfl
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd23)
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd13.symm)
      · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd23.symm)
      · exact hxy rfl
    · rw [if_pos hx1, if_neg hy1, dif_pos (hy_rem hy1)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, dif_pos (hx_rem hx1), if_pos hy1] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, dif_pos (hx_rem hx1), if_neg hy1, dif_pos (hy_rem hy1)] at heq
      have hval : (erem ⟨x, hx_rem hx1⟩).val = (erem ⟨y, hy_rem hy1⟩).val := by
        have := Fin.mk.inj heq; omega
      exact hxy (congrArg Subtype.val (erem.injective (Fin.ext hval)))

/-- Peel `L3 \ S3` greedily back onto any proper `n`-coloring of `S3`. -/
private theorem extend_L3_from_core {n : ℕ} (_hn : 0 < n) (L3 S3 : Finset (Finset (Fin n)))
    (hS3L3 : S3 ⊆ L3)
    (hS3_peel : ∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T →
      ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n)
    (cS : Finset (Fin n) → Fin n)
    (hcS : ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b) :
    ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ L3, S3 ⊆ T → (T \ S3).card ≤ m →
      ∃ cT : Finset (Fin n) → Fin n,
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → cT a ≠ cT b := by
    intro m
    induction m with
    | zero =>
      intro T _ hST hcard0
      have hdiff : T \ S3 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      have hTeq : T = S3 := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff) hST
      rw [hTeq]; exact ⟨cS, hcS⟩
    | succ m ih =>
      intro T hTL3 hST hcard
      by_cases hEq : S3 = T
      · rw [← hEq]; exact ⟨cS, hcS⟩
      · obtain ⟨a, haTS, hadeg⟩ := hS3_peel T hTL3 hST hEq
        obtain ⟨haT, hanotS⟩ := Finset.mem_sdiff.mp haTS
        have hS_sub_er : S3 ⊆ T.erase a := fun b hb =>
          Finset.mem_erase.mpr ⟨fun h => hanotS (h ▸ hb), hST hb⟩
        have hcard_er : ((T.erase a) \ S3).card ≤ m := by
          have heq_diff : (T.erase a) \ S3 = (T \ S3).erase a := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [heq_diff]
          have := Finset.card_erase_add_one haTS; omega
        obtain ⟨cT, hcT⟩ := ih (T.erase a) ((Finset.erase_subset a T).trans hTL3) hS_sub_er hcard_er
        let neigh := (T.erase a).filter (fun b => (a ∩ b).Nonempty)
        have hforb_lt : (neigh.image cT).card < n := Finset.card_image_le.trans_lt hadeg
        have hpos : 0 < (Finset.univ \ neigh.image cT).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image cT))
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
        have hcol_not : col ∉ neigh.image cT := (Finset.mem_sdiff.mp hcol).2
        let cT' (x : Finset (Fin n)) : Fin n := if x = a then col else cT x
        refine ⟨cT', fun x hxT y hyT hxy hmeet => ?_⟩
        by_cases hxa : x = a <;> by_cases hya : y = a
        · exact (hxy (hxa.trans hya.symm)).elim
        · dsimp only [cT']; rw [if_pos hxa, if_neg hya]
          intro heq
          exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, hyT⟩, hxa ▸ hmeet⟩, heq.symm⟩)
        · dsimp only [cT']; rw [if_neg hxa, if_pos hya]
          intro heq
          have hmeet' : (a ∩ x).Nonempty := by rw [← hya, Finset.inter_comm]; exact hmeet
          exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxT⟩, hmeet'⟩, heq⟩)
        · dsimp only [cT']; rw [if_neg hxa, if_neg hya]
          exact hcT x (Finset.mem_erase.mpr ⟨hxa, hxT⟩) y (Finset.mem_erase.mpr ⟨hya, hyT⟩) hxy hmeet
  exact aux (L3 \ S3).card L3 Subset.rfl hS3L3 le_rfl

end E19FisherNAdd2

open Finset E19TargetBEngine E19FisherNAdd2 in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn13 hsize hlin hcov
  dsimp only
  rintro ⟨S3, hS3L3, hS3_eq, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hcase⟩
  obtain ⟨cS, hcS⟩ := color_linear_card_n_add_2 (by omega) S3 hS3_eq
    (fun a ha => hsize a (Finset.mem_filter.mp (hS3L3 ha)).1)
    (fun a ha b hb => hlin a (Finset.mem_filter.mp (hS3L3 ha)).1 b (Finset.mem_filter.mp (hS3L3 hb)).1)
  obtain ⟨c3, hc3⟩ := extend_L3_from_core (by omega) (L.filter fun a => 3 ≤ a.card) S3 hS3L3 hS3_peel cS hcS
  have hc3' : ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b :=
    fun a haL ha3 b hbL hb3 => hc3 a (Finset.mem_filter.mpr ⟨haL, ha3⟩) b (Finset.mem_filter.mpr ⟨hbL, hb3⟩)
  rcases hcase with hsub3 | ⟨A, hbip, D, hD, hgalv⟩
  · obtain ⟨cE0, hcE0, hcE03⟩ := color_subcubic_subset (by omega) L hsize hlin hcov c3 E0 hE0L2 hsub3
    exact extend_from_high_slack_core (by omega) L hsize c3 hc3' E0 hE0L2 hE0_peel cE0 hcE0 hcE03
  · obtain ⟨cE0, hcE0, hcE03⟩ := color_bipartite_galvin_subset (by omega) L c3 E0 hE0L2 A hbip D hD hgalv
    exact extend_from_high_slack_core (by omega) L hsize c3 hc3' E0 hE0L2 hE0_peel cE0 hcE0 hcE03
