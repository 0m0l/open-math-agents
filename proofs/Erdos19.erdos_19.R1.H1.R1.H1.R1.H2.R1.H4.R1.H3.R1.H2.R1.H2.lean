import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
The residual graph has maximum degree seven. In a minimal obstruction,
a Vizing fan bounds the degree of a neighbor of a degree-seven vertex.
The tight vertices are outside the pentad and induce a triangle-free graph.
A tight vertex of minimum degree within this graph has a pentad neighbor
whose residual neighborhood contains both endpoints of a tight edge.
The pentad neighbor blocks too few of the first five colors for this edge.
-/


namespace E19PentadCycle
open Finset
open scoped Classical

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


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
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
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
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
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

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

private abbrev L3 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun e => e.card = 2

private abbrev deg2 (L : Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev colBlocks {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Finset (Fin 12)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  (colBlocks L c3 c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  Finset.univ \ supp L c3 c

private lemma mem_colBlocks_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (b : Finset (Fin 12)) :
    b ∈ colBlocks L c3 c ↔ ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c := by
  simp only [colBlocks, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨hb, hc⟩ => ⟨hb, hb, hc⟩⟩

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 12) :
    v ∈ supp L c3 c ↔ ∃ (b : Finset (Fin 12)) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, mem_colBlocks_iff, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hc⟩, hvb⟩

private lemma deg2_le_9 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12) (v : Fin 12) : deg2 L v ≤ 9 :=
  E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v

private lemma deg2_add_S3 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    deg2 L v + ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hfilt : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
    ext b; simp only [L3, Finset.mem_filter]; tauto
  rwa [hfilt] at h

private lemma deg2_le_7_of_mem_five (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Finset (Fin 12)} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    {v : Fin 12} (hvB : v ∈ B5) : deg2 L v ≤ 7 := by
  have hsum := deg2_add_S3 L hsize hlin hcov v
  have hmem : B5 ∈ (L3 L).filter (fun b => v ∈ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB5L, by omega⟩, hvB⟩
  have hle : B5.card - 1 ≤ ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) :=
    Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
      (fun a _ => Nat.zero_le (a.card - 1)) hmem
  omega

private lemma indep_L2_of_block (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {B : Finset (Fin 12)} (hBL : B ∈ L) (hB3 : 3 ≤ B.card) :
    ∀ e ∈ L2 L, ¬ (e ⊆ B) := by
  intro e he heB
  obtain ⟨heL, he2⟩ := Finset.mem_filter.mp he
  have hne : e ≠ B := fun h => by rw [h] at he2; omega
  have h1 := hlin e heL B hBL hne
  have hinter : e ∩ B = e := Finset.inter_eq_left.mpr heB
  rw [hinter, he2] at h1
  omega

/-- Valid pre-`5`-matching on `L`: pairwise edge-disjoint matchings `N c ⊆ L_2` disjoint from `supp c`. -/
private structure Pre5Match (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → Finset (Finset (Fin 12))) : Prop where
  sub : ∀ c, N c ⊆ L2 L
  match_ : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂
  disj_supp : ∀ c, ∀ e ∈ N c, Disjoint (supp L c3 c) e
  disj_col : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)

private abbrev hits (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card

private abbrev hitsOther (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e).card

private abbrev remDeg (L : Finset (Finset (Fin 12))) (N : Fin 5 → Finset (Finset (Fin 12)))
    (v : Fin 12) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card

private abbrev tightSet (L : Finset (Finset (Fin 12))) (N : Fin 5 → Finset (Finset (Fin 12))) :
    Finset (Fin 12) :=
  Finset.univ.filter fun v => 5 + remDeg L N v = 12

private lemma remDeg_add_hits {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (v : Fin 12) :
    remDeg L N v + hits N v = deg2 L v := by
  set E_v := L.filter fun e => e.card = 2 ∧ v ∈ e
  set U := Finset.univ.biUnion N
  have hEU : (E_v ∩ U).card + (E_v \ U).card = E_v.card := Finset.card_inter_add_card_sdiff E_v U
  have hinter_eq : (E_v ∩ U).card = hits N v := by
    let f : Fin 5 → Finset (Finset (Fin 12)) := fun c => (N c).filter (fun e => v ∈ e)
    have hdisj : ∀ c₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ c₂ ∈ (Finset.univ : Finset (Fin 5)),
        c₁ ≠ c₂ → Disjoint (f c₁) (f c₂) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
        Finset.disjoint_left.mp (hN.disj_col c₁ c₂ hne)
          (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
    have hunion : E_v ∩ U = Finset.univ.biUnion f := by
      ext e
      simp only [E_v, U, f, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨heL, he2, hve⟩, c, hec⟩; exact ⟨c, hec, hve⟩
      · rintro ⟨c, hec, hve⟩
        have heL2 := (Finset.mem_filter.mp (hN.sub c hec))
        exact ⟨⟨heL2.1, heL2.2, hve⟩, c, hec⟩
    have hsum : (E_v ∩ U).card = ∑ c : Fin 5, (f c).card := by
      rw [hunion]; exact Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)
    have hpt : ∀ c : Fin 5, (f c).card =
        if (∃ e ∈ N c, v ∈ e) then 1 else 0 := by
      intro c
      split_ifs with hex
      · obtain ⟨e, hec, hve⟩ := hex
        have heq : f c = {e} := by
          ext e'; simp only [f, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he'c, hve'⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hN.match_ c e' he'c e hec hne) hve' hve
          · rintro rfl; exact ⟨hec, hve⟩
        rw [heq, Finset.card_singleton]
      · have hemp : f c = ∅ := by
          ext e'; simp only [f, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he'c, hve'⟩; exact hex ⟨e', he'c, hve'⟩
        rw [hemp, Finset.card_empty]
    rw [hsum]
    simp only [hpt, Finset.sum_boole, Nat.cast_id, hits]
  rw [hinter_eq] at hEU
  exact (Nat.add_comm _ _).trans hEU

private lemma hits_eq_hitsOther_add {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (v : Fin 12) :
    hits N v = hitsOther N c v + (if ∃ e ∈ N c, v ∈ e then 1 else 0) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e) (p := fun c' => c' ≠ c)
  have h1 : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => c' ≠ c) =
      Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h2 : ((Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c)).card =
      if ∃ e ∈ N c, v ∈ e then 1 else 0 := by
    split_ifs with hex
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = {c} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, Finset.mem_singleton]
        exact ⟨fun ⟨_, hxc⟩ => hxc, fun hxc => ⟨hxc ▸ hex, hxc⟩⟩
      rw [heq, Finset.card_singleton]
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not,
          Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact hex hx
      rw [heq, Finset.card_empty]
  rw [h1, h2] at hpart
  exact hpart.symm

private abbrev req6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12)) (v : Fin 12) : ℕ :=
  if v ∈ W then deg2 L v - 6 else 0

private abbrev remNeed (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  req6W L W v - hits N v

private abbrev needOther (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  req6W L W v - hitsOther N c v

private abbrev deficit6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, remNeed L W N v

private def weightFn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 20
  | _ => 400

private abbrev psiVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, weightFn (remNeed L W N v)

private abbrev totEdges (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ c : Fin 5, (N c).card

private abbrev scoreVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  1000000 * deficit6W L W N + 100 * psiVal L W N + totEdges N

private lemma totEdges_lt_40 (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) :
    totEdges N ≤ 30 := by
  have h1 : ∀ c : Fin 5, (N c).card ≤ 6 := by
    intro c
    have hsum : ∑ e ∈ N c, e.card = 2 * (N c).card := by
      calc ∑ e ∈ N c, e.card = ∑ _e ∈ N c, 2 := Finset.sum_congr rfl fun e he =>
            (Finset.mem_filter.mp (hN.sub c he)).2
        _ = 2 * (N c).card := by simp [mul_comm]
    have hbi : ∑ e ∈ N c, e.card = ((N c).biUnion id).card := by
      symm
      exact Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hN.match_ c e₁ he₁ e₂ he₂ hne)
    have hle12 : ((N c).biUnion id).card ≤ 12 := by
      calc ((N c).biUnion id).card ≤ (Finset.univ : Finset (Fin 12)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 12 := by simp
    omega
  calc totEdges N = ∑ c : Fin 5, (N c).card := rfl
    _ ≤ ∑ _c : Fin 5, 6 := Finset.sum_le_sum fun c _ => h1 c
    _ = 30 := by decide

private lemma psiVal_le_4800 (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) :
    psiVal L W N ≤ 4800 := by
  have hw : ∀ n, weightFn n ≤ 400 := by
    intro n; rcases n with _ | _ | _ | _ <;> simp [weightFn]
  calc psiVal L W N = ∑ v : Fin 12, weightFn (remNeed L W N v) := rfl
    _ ≤ ∑ _v : Fin 12, 400 := Finset.sum_le_sum fun v _ => hw _
    _ = 4800 := by decide

private lemma pre5Match_replace {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (c : Fin 5)
    (M : Finset (Finset (Fin 12)))
    (hMsub : M ⊆ L2 L)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e)
    (hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c')) :
    Pre5Match L c3 (Function.update N c M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsub
    · simpa [h] using hN.sub c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMmatch
    · simpa [h] using hN.match_ c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsupp
    · simpa [h] using hN.disj_supp c'
  · intro c₁ c₂ h12
    by_cases h1 : c₁ = c
    · subst h1; simpa [h12.symm] using hMdisj c₂ h12.symm
    · by_cases h2 : c₂ = c
      · subst h2; simpa [h1] using (hMdisj c₁ h1).symm
      · simpa [h1, h2] using hN.disj_col c₁ c₂ h12

private lemma hitsOther_update {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    hitsOther (Function.update N c M) c v = hitsOther N c v := by
  dsimp only [hitsOther]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, he, hve⟩; rw [Function.update_of_ne hne] at he; exact ⟨hne, e, he, hve⟩
  · rintro ⟨hne, e, he, hve⟩; exact ⟨hne, e, by rw [Function.update_of_ne hne]; exact he, hve⟩

private lemma remNeed_update_eq {L : Finset (Finset (Fin 12))} {W : Finset (Fin 12)}
    {N : Fin 5 → Finset (Finset (Fin 12))} (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    remNeed L W (Function.update N c M) v =
      needOther L W N c v - (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
  have h1 := hits_eq_hitsOther_add (N := Function.update N c M) c v
  simp only [hitsOther_update, Function.update_self] at h1
  dsimp only [remNeed, needOther]
  rw [h1, Nat.sub_sub]

private abbrev Residual (L : Finset (Finset (Fin 12)))
    (N : Fin 5 → Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L2 L \ Finset.univ.biUnion N

private abbrev Uset (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : Finset (Fin 5) :=
  Finset.univ.filter fun c : Fin 5 => v ∈ freeSet L c3 c ∧ ¬ ∃ e ∈ N c, v ∈ e

private lemma score_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N N' : Fin 5 → Finset (Finset (Fin 12))}
    (_hN : Pre5Match L c3 N) (hN' : Pre5Match L c3 N')
    (hmin : ∀ N'', Pre5Match L c3 N'' → scoreVal L W N ≤ scoreVal L W N'')
    (hlt : deficit6W L W N' < deficit6W L W N) : False := by
  have hsc := hmin N' hN'
  have hpsi := psiVal_le_4800 L W N'
  have htot := totEdges_lt_40 L c3 hN'
  dsimp only [scoreVal] at hsc
  omega

private lemma d3_add_hits_le_3_of_remNeed_eq_1 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Finset (Fin 12)} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (_hN : Pre5Match L c3 N)
    {v : Fin 12} (hrem : remNeed L (Finset.univ \ B5) N v = 1) :
    v ∈ Finset.univ \ B5 ∧ 7 ≤ deg2 L v ∧ deg2 L v ≤ 9 ∧ hits N v = deg2 L v - 7 ∧
      hits N v ≤ 2 ∧ ((L3 L).filter fun b => v ∈ b).card + hits N v ≤ 3 := by
  set W := Finset.univ \ B5
  have hvW : v ∈ W := by
    by_contra hnv
    dsimp only [remNeed, req6W] at hrem; rw [if_neg hnv] at hrem; omega
  have h9 := deg2_le_9 L hsize hlin hcov hw12 v
  have h7 : 7 ≤ deg2 L v := by
    dsimp only [remNeed, req6W] at hrem; rw [if_pos hvW] at hrem; omega
  have hhits : hits N v = deg2 L v - 7 := by
    dsimp only [remNeed, req6W] at hrem; rw [if_pos hvW] at hrem; omega
  have hhits2 : hits N v ≤ 2 := by omega
  have hsum := deg2_add_S3 L hsize hlin hcov v
  have h2d3 : 2 * ((L3 L).filter fun b => v ∈ b).card ≤
      ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) := by
    calc 2 * ((L3 L).filter fun b => v ∈ b).card
        = ∑ _a ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) :=
          Finset.sum_le_sum fun a ha => by
            have ha3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
  refine ⟨hvW, h7, h9, hhits, hhits2, ?_⟩
  omega

private lemma two_le_U_card (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Finset (Fin 12)} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N)
    {v : Fin 12} (hrem : remNeed L (Finset.univ \ B5) N v = 1) :
    2 ≤ (Uset L c3 N v).card := by
  obtain ⟨hvW, h7, h9, hhits, hhits2, hd3_hits⟩ :=
    d3_add_hits_le_3_of_remNeed_eq_1 L hsize hlin hcov hw12 hN hrem
  let suppCols := Finset.univ.filter fun c : Fin 5 => v ∈ supp L c3 c
  let hitCols := Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e
  have hsupp_le : suppCols.card ≤ ((L3 L).filter fun b => v ∈ b).card := by
    let blks := (L3 L).filter fun b => v ∈ b
    have hsub : suppCols ⊆ blks.attach.image (fun x => c3 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) := by
      intro c hc
      obtain ⟨b, hbL3, hvb, hbc⟩ := (mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2
      have hbm : b ∈ blks := Finset.mem_filter.mpr ⟨hbL3, hvb⟩
      exact Finset.mem_image.mpr ⟨⟨b, hbm⟩, Finset.mem_attach _ _, hbc⟩
    calc suppCols.card
        ≤ (blks.attach.image (fun x => c3 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ blks.attach.card := Finset.card_image_le
      _ = blks.card := Finset.card_attach
  have hcompl : Finset.univ \ Uset L c3 N v = suppCols ∪ hitCols := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union,
      freeSet, suppCols, hitCols]
    by_cases hs : v ∈ supp L c3 c <;> by_cases ht : ∃ e ∈ N c, v ∈ e <;> simp [hs, ht]
  have hcompl_le : (Finset.univ \ Uset L c3 N v).card ≤ 3 := by
    rw [hcompl]
    calc (suppCols ∪ hitCols).card ≤ suppCols.card + hitCols.card := Finset.card_union_le _ _
      _ ≤ ((L3 L).filter fun b => v ∈ b).card + hits N v := Nat.add_le_add_right hsupp_le _
      _ ≤ 3 := hd3_hits
  have hU_compl : (Uset L c3 N v).card + (Finset.univ \ Uset L c3 N v).card = 5 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) (Uset L c3 N v)
    rw [Finset.univ_inter, Finset.card_fin] at h
    omega
  omega

private lemma insert_Ec_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N)
    (hmin : ∀ N', Pre5Match L c3 N' → scoreVal L W N ≤ scoreVal L W N')
    (c : Fin 5) {x y : Fin 12} (hxy : x ≠ y)
    (heL2 : ({x, y} : Finset (Fin 12)) ∈ L2 L)
    (hxfree : x ∈ freeSet L c3 c) (hyfree : y ∈ freeSet L c3 c)
    (hnotOther : ∀ c' : Fin 5, c' ≠ c → ({x, y} : Finset (Fin 12)) ∉ N c')
    (hxun : ¬ ∃ e ∈ N c, x ∈ e) (hyun : ¬ ∃ e ∈ N c, y ∈ e)
    (hxneed : 1 ≤ needOther L W N c x) : False := by
  let M := insert ({x, y} : Finset (Fin 12)) (N c)
  have hMsub : M ⊆ L2 L := Finset.insert_subset_iff.mpr ⟨heL2, hN.sub c⟩
  have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    have hdisj_xy : ∀ e ∈ N c, Disjoint ({x, y} : Finset (Fin 12)) e := fun e he => by
      rw [Finset.disjoint_left]; intro z hz hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxun ⟨e, he, hze⟩
      · exact hyun ⟨e, he, hze⟩
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact absurd rfl hne
    · exact hdisj_xy e₂ h2
    · exact (hdisj_xy e₁ h1).symm
    · exact hN.match_ c e₁ h1 e₂ h2 hne
  have hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heNc
    · rw [Finset.disjoint_right]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp hxfree).2
      · exact (Finset.mem_sdiff.mp hyfree).2
    · exact hN.disj_supp c e heNc
  have hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c') := by
    intro c' hc'
    rw [Finset.disjoint_left]; intro e he he'
    rcases Finset.mem_insert.mp he with rfl | heNc
    · exact hnotOther c' hc' he'
    · exact Finset.disjoint_left.mp (hN.disj_col c c' hc'.symm) heNc he'
  let N' := Function.update N c M
  have hN' := pre5Match_replace hN c M hMsub hMmatch hMsupp hMdisj
  have hle_all : ∀ v : Fin 12, remNeed L W N' v ≤ remNeed L W N v := by
    intro v
    have h1 := hits_eq_hitsOther_add (N := N) c v
    have h2 := hits_eq_hitsOther_add (N := N') c v
    dsimp only [N'] at h2
    simp only [hitsOther_update, Function.update_self] at h2
    have hsub : (if ∃ e ∈ N c, v ∈ e then 1 else 0) ≤ (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
      split_ifs with h1' h2'
      · exact le_rfl
      · exfalso; obtain ⟨e, he, hve⟩ := h1'; exact h2' ⟨e, Finset.mem_insert_of_mem he, hve⟩
      · exact Nat.zero_le 1
      · exact le_rfl
    dsimp only [remNeed, N']
    omega
  have hx_lt : remNeed L W N' x < remNeed L W N x := by
    have h1 := remNeed_update_eq (L := L) (W := W) (N := N) c M x
    have h2 := hits_eq_hitsOther_add (N := N) c x
    have hxrem : remNeed L W N x = needOther L W N c x := by
      dsimp only [remNeed, needOther]
      rw [h2, if_neg hxun, Nat.add_zero]
    rw [h1, if_pos ⟨{x, y}, Finset.mem_insert_self _ _, by simp⟩, hxrem]
    omega
  have hdef_lt : deficit6W L W N' < deficit6W L W N :=
    Finset.sum_lt_sum (fun v _ => hle_all v) ⟨x, Finset.mem_univ x, hx_lt⟩
  exact score_drop_absurd hN hN' hmin hdef_lt

private lemma need_of_tight_outside (L : Finset (Finset (Fin 12)))
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} {x : Fin 12}
    (hx : x ∈ tightSet L N) (hxP : x ∉ P) :
    remNeed L (Finset.univ \ P) N x = 1 := by
  have hd := (Finset.mem_filter.mp hx).2
  have hs := remDeg_add_hits hN x
  have hxW : x ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩
  dsimp only [remNeed, req6W]
  rw [if_pos hxW]
  omega

private lemma tight_unused_disjoint (L : Finset (Finset (Fin 12)))
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)}
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y : Fin 12} (hx : x ∈ tightSet L N) (hxP : x ∉ P)
    (hxy : x ≠ y) (he : ({x, y} : Finset (Fin 12)) ∈ Residual L N) :
    Disjoint (Uset L c3 N x) (Uset L c3 N y) := by
  refine Finset.disjoint_left.mpr fun c hcx hcy => ?_
  obtain ⟨hxf, hxu⟩ := (Finset.mem_filter.mp hcx).2
  obtain ⟨hyf, hyu⟩ := (Finset.mem_filter.mp hcy).2
  have hr := need_of_tight_outside L hN hx hxP
  have hneed : 1 ≤ needOther L (Finset.univ \ P) N c x := by
    have hs := hits_eq_hitsOther_add (N := N) c x
    rw [if_neg hxu, Nat.add_zero] at hs
    unfold remNeed at hr
    unfold needOther
    rw [hs] at hr
    omega
  obtain ⟨heL, heN⟩ := Finset.mem_sdiff.mp he
  exact insert_Ec_drop_absurd hN hmin c hxy heL hxf hyf
    (fun d _ hed => heN (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hed⟩))
    hxu hyu hneed

private lemma tight_five_unused (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    {x : Fin 12} (hx : x ∈ tightSet L N) (hxP : x ∈ P) :
    4 ≤ (Uset L c3 N x).card := by
  have hx7 := (Finset.mem_filter.mp hx).2
  have hdeg := deg2_le_7_of_mem_five L hsize hlin hcov hPL hP5 hxP
  have hsum := remDeg_add_hits hN x
  have h7 : deg2 L x = 7 := by omega
  have hhit : hits N x = 0 := by omega
  have hnohit (c : Fin 5) : ¬ ∃ e ∈ N c, x ∈ e := by
    intro hex
    have hc : c ∈ Finset.univ.filter (fun c : Fin 5 => ∃ e ∈ N c, x ∈ e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hpos : 0 < hits N x := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hPL3 : P ∈ L3 L := Finset.mem_filter.mpr ⟨hPL, by omega⟩
  let S := (L3 L).filter fun b => x ∈ b
  have hPS : P ∈ S := Finset.mem_filter.mpr ⟨hPL3, hxP⟩
  have hs := deg2_add_S3 L hsize hlin hcov x
  have hS : S = {P} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have hbS : b ∈ S.erase P := Finset.mem_erase.mpr ⟨hne, hb⟩
      have hb3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hsplit := Finset.add_sum_erase S (fun a => a.card - 1) hPS
      have hbound : b.card - 1 ≤ ∑ a ∈ S.erase P, (a.card - 1) :=
        Finset.single_le_sum (fun a _ => Nat.zero_le (a.card - 1)) hbS
      change deg2 L x + (∑ a ∈ S, (a.card - 1)) = 11 at hs
      omega
    · rintro rfl
      exact hPS
  have hsub : Finset.univ.erase (c3 ⟨P, hPL3⟩) ⊆ Uset L c3 N x := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnohit c⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨b, hb, hxb, hbc⟩ := (mem_supp_iff L c3 c x).mp h
    have hbm : b ∈ S := Finset.mem_filter.mpr ⟨hb, hxb⟩
    rw [hS, Finset.mem_singleton] at hbm
    subst b
    exact Finset.ne_of_mem_erase hc hbc.symm
  have h := Finset.card_le_card hsub
  have hc := Finset.card_erase_add_one (Finset.mem_univ (c3 ⟨P, hPL3⟩))
  rw [Finset.card_fin] at hc
  omega

private lemma tight_edge_avoids_five (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y : Fin 12} (hx : x ∈ tightSet L N) (hy : y ∈ tightSet L N)
    (hxy : x ≠ y) (he : ({x, y} : Finset (Fin 12)) ∈ Residual L N) : x ∉ P := by
  intro hxP
  by_cases hyP : y ∈ P
  · exact indep_L2_of_block L hlin hPL (by omega) _ (Finset.mem_sdiff.mp he).1
      (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
  · have hd := tight_unused_disjoint L hN hmin hy hyP hxy.symm
      (by simpa only [Finset.pair_comm y x] using he)
    have h4 := tight_five_unused L hsize hlin hcov hN hPL hP5 hx hxP
    have h2 := two_le_U_card L hsize hlin hcov hw12 hN (need_of_tight_outside L hN hy hyP)
    have hu := Finset.card_le_card (Finset.subset_univ (Uset L c3 N y ∪ Uset L c3 N x))
    rw [Finset.card_union_of_disjoint hd, Finset.card_fin] at hu
    omega

private lemma no_tight_triangle (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y z : Fin 12} (hx : x ∈ tightSet L N) (hy : y ∈ tightSet L N) (hz : z ∈ tightSet L N)
    (hxy : ({x, y} : Finset (Fin 12)) ∈ Residual L N)
    (hyz : ({y, z} : Finset (Fin 12)) ∈ Residual L N)
    (hxz : ({x, z} : Finset (Fin 12)) ∈ Residual L N) : False := by
  have ne_of_res {u v : Fin 12} (h : ({u, v} : Finset (Fin 12)) ∈ Residual L N) : u ≠ v := by
    intro huv
    subst v
    have he := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    simp at he
  have hnx := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hx hy (ne_of_res hxy) hxy
  have hny := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hy hz (ne_of_res hyz) hyz
  have hnz := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hz hx (ne_of_res hxz).symm
    (by simpa only [Finset.pair_comm z x] using hxz)
  have dxy := tight_unused_disjoint L hN hmin hx hnx (ne_of_res hxy) hxy
  have dxz := tight_unused_disjoint L hN hmin hx hnx (ne_of_res hxz) hxz
  have dyz := tight_unused_disjoint L hN hmin hy hny (ne_of_res hyz) hyz
  have d : Disjoint (Uset L c3 N x ∪ Uset L c3 N y) (Uset L c3 N z) := by
    rw [Finset.disjoint_left]
    intro c hc hz'
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.disjoint_left.mp dxz h hz'
    · exact Finset.disjoint_left.mp dyz h hz'
  have hu := Finset.card_le_card
    (Finset.subset_univ ((Uset L c3 N x ∪ Uset L c3 N y) ∪ Uset L c3 N z))
  rw [Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint dxy, Finset.card_fin] at hu
  have h2 (v : Fin 12) (hv : v ∈ tightSet L N) (hnv : v ∉ P) : 2 ≤ (Uset L c3 N v).card :=
    two_le_U_card L hsize hlin hcov hw12 hN (need_of_tight_outside L hN hv hnv)
  have := h2 x hx hnx
  have := h2 y hy hny
  have := h2 z hz hnz
  omega

private theorem join_colorings (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 12)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (c2 : ↑((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N) → Fin (12 - k))
    (hc2 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c2 A ≠ c2 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let U := Finset.univ.biUnion N
  let E := L2 \ U
  have hpick : ∀ e : Finset (Fin 12), e ∈ U → ∃ c : Fin k, e ∈ N c := fun e he => by
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he; exact ⟨c, hec⟩
  let col : L → Fin 12 := fun a =>
    if h3 : 3 ≤ a.1.card then
      ⟨(c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).1,
        by have := (c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).2; omega⟩
    else if hU : a.1 ∈ U then
      let c := (hpick a.1 hU).choose
      ⟨c.1, by have := c.2; omega⟩
    else
      have haE : a.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨a.2, by have := hsize a.1 a.2; omega⟩, hU⟩
      ⟨k + (c2 ⟨a.1, haE⟩).1, by have := (c2 ⟨a.1, haE⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  obtain ⟨z, hz⟩ := hmeet
  have hzA : z ∈ A.1 := (Finset.mem_inter.mp hz).1
  have hzB : z ∈ B.1 := (Finset.mem_inter.mp hz).2
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · simp only [dif_pos hA3, dif_pos hB3] at hval
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨z, hz⟩ (Fin.ext hval)
  · by_cases hBU : B.1 ∈ U
    · simp only [dif_pos hA3, dif_neg hB3, dif_pos hBU] at hval
      have hce : c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ B.1
        (hce ▸ (hpick B.1 hBU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_pos hA3, dif_neg hB3, dif_neg hBU] at hval
      have := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_pos hB3] at hval
      have hce : c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ = (hpick A.1 hAU).choose := Fin.ext hval.symm
      have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ A.1
        (hce ▸ (hpick A.1 hAU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzB hzA
    · simp only [dif_neg hA3, dif_neg hAU, dif_pos hB3] at hval
      have := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U <;> by_cases hBU : B.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_pos hBU] at hval
      have hce : (hpick A.1 hAU).choose = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNmatch (hpick A.1 hAU).choose A.1 (hpick A.1 hAU).choose_spec B.1
        (hce ▸ (hpick B.1 hBU).choose_spec) (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_neg hBU] at hval
      have := (hpick A.1 hAU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hAU, dif_neg hB3, dif_pos hBU] at hval
      have := (hpick B.1 hBU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hAU, dif_neg hB3, dif_neg hBU] at hval
      have hAE : A.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩, hAU⟩
      have hBE : B.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩, hBU⟩
      exact hc2 ⟨A.1, hAE⟩ ⟨B.1, hBE⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨z, hz⟩ (Fin.ext (by omega))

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

private abbrev supportColors (L : PairSet 12) (c3 : ↑(L3 L) → Fin 5) (v : Fin 12) :=
  Finset.univ.filter fun c => v ∈ supp L c3 c

private abbrev hitColors (N : Fin 5 → PairSet 12) (v : Fin 12) :=
  Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e

private lemma blocks_bound (L : PairSet 12) (c3 : ↑(L3 L) → Fin 5) (v : Fin 12) :
    (supportColors L c3 v).card ≤ ((L3 L).filter fun e => v ∈ e).card := by
  let blks := (L3 L).filter fun e => v ∈ e
  have hh : supportColors L c3 v ⊆ blks.attach.image (fun b => c3 ⟨b.1,(Finset.mem_filter.mp b.2).1⟩) := by
    intro c hc
    obtain ⟨e,he,hve,hec⟩ := (mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2
    exact Finset.mem_image.mpr ⟨⟨e,Finset.mem_filter.mpr ⟨he,hve⟩⟩,Finset.mem_attach _ _,hec⟩
  exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans (le_of_eq Finset.card_attach))

private lemma complement_unused (L : PairSet 12) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → PairSet 12) (v : Fin 12) :
    Finset.univ \ Uset L c3 N v = supportColors L c3 v ∪ hitColors N v := by
  ext c
  simp only [Uset,freeSet,Finset.mem_univ,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union,true_and]
  push Not
  tauto

private lemma pentad_bad_colors (L : PairSet 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → PairSet 12} (hN : Pre5Match L c3 N)
    {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    {v : Fin 12} (hv : v ∈ P) (hd : 5 ≤ remDeg L N v) :
    (supportColors L c3 v ∪ hitColors N v).card ≤ 3 := by
  let S := (L3 L).filter fun e => v ∈ e
  have hpS : P ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hPL,by omega⟩,hv⟩
  have hsplit := Finset.add_sum_erase S (fun a => a.card - 1) hpS
  have hs := deg2_add_S3 L hsize hlin hcov v
  change deg2 L v + (∑ a ∈ S, (a.card - 1)) = 11 at hs
  have hbound : 2 * (S.erase P).card ≤ ∑ a ∈ S.erase P, (a.card - 1) := by
    calc _ = ∑ _a ∈ S.erase P, (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
        have haS : a ∈ S := Finset.mem_of_mem_erase ha
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp haS).1).2
        omega
  have hSc := Finset.card_erase_add_one hpS
  have hbc := blocks_bound L c3 v
  change _ ≤ S.card at hbc
  have hh := remDeg_add_hits hN v
  have hu := Finset.card_union_le (supportColors L c3 v) (hitColors N v)
  change _ ≤ (supportColors L c3 v).card + hits N v at hu
  omega

set_option maxHeartbeats 3000000 in
private theorem residual_color (L : PairSet 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (P : Finset (Fin 12)) (hPL : P ∈ L) (hP5 : P.card = 5)
    (c3 : ↑(L3 L) → Fin 5) (N : Fin 5 → PairSet 12)
    (hN : Pre5Match L c3 N)
    (hmin : ∀ K, Pre5Match L c3 K → scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) K)
    (hdeg : ∀ v, remDeg L N v ≤ 7) :
    MatrixColor (Residual L N) 7 := by
  by_contra hNo
  let R := Residual L N
  have h2R (e : Finset (Fin 12)) (he : e ∈ R) : e.card = 2 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hRdeg (v : Fin 12) : graphDegree R v = remDeg L N v := by
    apply congrArg Finset.card
    ext e
    simp only [R,Residual,L2,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∃ E ⊆ R, E.card = j ∧ ¬ MatrixColor E 7 :=
    ⟨R.card,R,Finset.Subset.refl _,rfl,hNo⟩
  let ex : ℕ → Prop := fun j => ∃ E ⊆ R, E.card = j ∧ ¬ MatrixColor E 7
  have hex : ∃ j, ex j := ⟨j,hj⟩
  obtain ⟨E,hER,hEcard,hbad⟩ := Nat.find_spec hex
  have hgood (e : Finset (Fin 12)) (he : e ∈ E) : MatrixColor (E.erase e) 7 := by
    by_contra h
    have hh := Nat.find_min' hex ⟨E.erase e,(Finset.erase_subset _ _).trans hER,rfl,h⟩
    have := Finset.card_erase_add_one he
    omega
  have h2 (e : Finset (Fin 12)) (he : e ∈ E) := h2R e (hER he)
  have hdle (v : Fin 12) : graphDegree E v ≤ remDeg L N v := by
    rw [← hRdeg]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hER)
  have hd (v : Fin 12) : graphDegree E v ≤ 7 := (hdle v).trans (hdeg v)
  let B := graphTight E
  have hB7 (v : Fin 12) (hv : v ∈ B) : graphDegree E v = 7 := (Finset.mem_filter.mp hv).2
  have hBT (v : Fin 12) (hv : v ∈ B) : v ∈ tightSet L N := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have := hB7 v hv
    have := hdle v
    have := hdeg v
    omega
  have hcore (v : Fin 12) (hv : v ∈ B) : 2 ≤ (neighbors E v ∩ B).card :=
    core_min_degree h2 hd hbad hgood hv
  have hNB (v : Fin 12) (hv : v ∈ B) :
      ∃ w ∈ B, ({v,w} : Finset (Fin 12)) ∈ E := by
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hcore v hv))
    exact ⟨w,(Finset.mem_inter.mp hw).2,mem_neighbors.mp (Finset.mem_inter.mp hw).1⟩
  have hBP : Disjoint P B := by
    refine Finset.disjoint_left.mpr fun x hxP hxB => ?_
    obtain ⟨y,hy,he⟩ := hNB x hxB
    exact tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin (hBT x hxB) (hBT y hy)
      (edge_ne h2 he) (hER he) hxP
  have hU2 (v : Fin 12) (hv : v ∈ B) : 2 ≤ (Uset L c3 N v).card :=
    two_le_U_card L hsize hlin hcov hw12 hN
      (need_of_tight_outside L hN (hBT v hv) (fun hp => Finset.disjoint_left.mp hBP hp hv))
  have hSep {x y : Fin 12} (hx : x ∈ B) (he : ({x,y} : Finset (Fin 12)) ∈ E) :
      Disjoint (Uset L c3 N x) (Uset L c3 N y) :=
    tight_unused_disjoint L hN hmin (hBT x hx) (fun hp => Finset.disjoint_left.mp hBP hp hx)
      (edge_ne h2 he) (hER he)
  have hCover {x y : Fin 12} (hx : x ∈ B) (he : ({x,y} : Finset (Fin 12)) ∈ R) :
      Uset L c3 N x ⊆ supportColors L c3 y ∪ hitColors N y := by
    have hh := tight_unused_disjoint L hN hmin (hBT x hx) (fun hp => Finset.disjoint_left.mp hBP hp hx)
      (edge_ne h2R he) he
    rw [← complement_unused]
    exact fun c hc => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hh hc h⟩
  have hBne : B.Nonempty := by
    by_contra hn
    have hEn : E.Nonempty := by
      by_contra h
      have heq : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst E
      exact hbad ⟨fun _ _ => none,fun _ _ => rfl,fun _ _ => by simp,fun _ _ _ _ h => by cases h⟩
    obtain ⟨e,he⟩ := hEn
    obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (h2 e he)
    have heq : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hh := critical_bound h2 hd hbad hgood he
    change 8 ≤ graphDegree E y + ((neighbors E x ∩ B).erase y).card at hh
    simp [heq] at hh
    have := hd y
    omega
  have hNBdisj {x y : Fin 12} (hx : x ∈ B) (hy : y ∈ B)
      (he : ({x,y} : Finset (Fin 12)) ∈ E) :
      Disjoint (neighbors E x ∩ B) (neighbors E y ∩ B) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    exact no_tight_triangle L hsize hlin hcov hw12 hN hPL hP5 hmin
      (hBT x hx) (hBT y hy) (hBT z (Finset.mem_inter.mp hz₁).2)
      (hER he) (hER (mem_neighbors.mp (Finset.mem_inter.mp hz₂).1))
      (hER (mem_neighbors.mp (Finset.mem_inter.mp hz₁).1))
  have hsumNbr {x y : Fin 12} (hx : x ∈ B) (hy : y ∈ B)
      (he : ({x,y} : Finset (Fin 12)) ∈ E) :
      (neighbors E x ∩ B).card + (neighbors E y ∩ B).card ≤ B.card := by
    have hs : (neighbors E x ∩ B) ∪ (neighbors E y ∩ B) ⊆ B :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hh := Finset.card_le_card hs
    rwa [Finset.card_union_of_disjoint (hNBdisj hx hy he)] at hh
  obtain ⟨x,hx,hxmin⟩ := Finset.exists_min_image B (fun v => (neighbors E v ∩ B).card) hBne
  let A := neighbors E x ∩ B
  let d := A.card
  have hd2 : 2 ≤ d := hcore x hx
  obtain ⟨z,hz,hxz⟩ := hNB x hx
  have hB2d : d + d ≤ B.card := Nat.add_le_add_left (hxmin z hz) d |>.trans (hsumNbr hx hz hxz)
  have hB7' : B.card ≤ 7 := by
    have hsub : B ⊆ Finset.univ \ P := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hBP h hv⟩
    have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 12)) P
    rw [Finset.univ_inter,Finset.card_fin,hP5] at hcard
    have := Finset.card_le_card hsub
    omega
  have hd3 : d ≤ 3 := by omega
  have hPsome : (neighbors E x ∩ P).Nonempty := by
    by_contra hh
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hh
    have hdis : Disjoint (neighbors E x ∪ B) P := by
      refine Finset.disjoint_left.mpr fun v hv hp => ?_
      rcases Finset.mem_union.mp hv with h | h
      · have hi := Finset.mem_inter.mpr ⟨h,hp⟩
        rw [hempty] at hi
        exact Finset.notMem_empty _ hi
      · exact Finset.disjoint_left.mp hBP hp h
    have hbound := Finset.card_le_card (Finset.subset_univ ((neighbors E x ∪ B) ∪ P))
    rw [Finset.card_union_of_disjoint hdis,Finset.card_fin,hP5] at hbound
    have hNx : (neighbors E x).card = 7 := (degree_eq E h2 x).symm.trans (hB7 x hx)
    have hcalc := Finset.card_union_add_card_inter (neighbors E x) B
    change (neighbors E x ∪ B).card + d = _ at hcalc
    omega
  obtain ⟨y,hy⟩ := hPsome
  obtain ⟨hyx,hyP⟩ := Finset.mem_inter.mp hy
  have hxy := mem_neighbors.mp hyx
  have hyB : y ∉ B := fun h => Finset.disjoint_left.mp hBP hyP h
  have herase : (neighbors E x ∩ B).erase y = neighbors E x ∩ B :=
    Finset.erase_eq_of_notMem (fun h => hyB (Finset.mem_inter.mp h).2)
  have hyCrit := critical_bound h2 hd hbad hgood hxy
  change 8 ≤ graphDegree E y + ((neighbors E x ∩ B).erase y).card at hyCrit
  rw [herase] at hyCrit
  change 8 ≤ graphDegree E y + d at hyCrit
  have hyRd := hdle y
  have hminRd : 8 ≤ remDeg L N y + d := by omega
  let C := supportColors L c3 y ∪ hitColors N y
  have hC : C.card ≤ 3 := pentad_bad_colors L hsize hlin hcov hN hPL hP5 hyP (by omega)
  have hNy : neighbors R y ⊆ Finset.univ \ P := by
    intro w hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ?_⟩
    exact indep_L2_of_block L hlin hPL (by omega) _
      (Finset.mem_sdiff.mp (mem_neighbors.mp hw)).1
      (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha; rcases ha with rfl|rfl <;> assumption)
  have hDcard : ((Finset.univ \ P) \ neighbors R y).card + remDeg L N y = 7 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ \ P) (neighbors R y)
    rw [Finset.inter_eq_right.mpr hNy, ← degree_eq R h2R y] at h
    change _ + graphDegree R y = _ at h
    rw [hRdeg y] at h
    have h' := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 12)) P
    rw [Finset.univ_inter,Finset.card_fin,hP5] at h'
    omega
  have hOut : A \ neighbors R y ⊆ (Finset.univ \ P) \ neighbors R y := by
    intro v hv
    obtain ⟨hvA,hvN⟩ := Finset.mem_sdiff.mp hv
    have hvB := (Finset.mem_inter.mp hvA).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hp => Finset.disjoint_left.mp hBP hp hvB⟩,hvN⟩
  have hOutC := Finset.card_le_card hOut
  obtain ⟨w,hw⟩ : (A ∩ neighbors R y).Nonempty := by
    apply Finset.card_pos.mp
    have h := Finset.card_sdiff_add_card_inter A (neighbors R y)
    change _ + _ = d at h
    omega
  obtain ⟨hwA,hwy⟩ := Finset.mem_inter.mp hw
  have hwB := (Finset.mem_inter.mp hwA).2
  have hxw := mem_neighbors.mp (Finset.mem_inter.mp hwA).1
  have hxyCover : Uset L c3 N x ⊆ C := hCover hx (hER hxy)
  have hwyCover : Uset L c3 N w ⊆ C := hCover hwB (mem_neighbors.mp (neighbors_symm.mp hwy))
  have hUC := Finset.card_le_card (Finset.union_subset hxyCover hwyCover)
  rw [Finset.card_union_of_disjoint (hSep hx hxw)] at hUC
  have := hU2 x hx
  have := hU2 w hwB
  omega

end E19PentadCycle

open E19PentadCycle in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro L hsize hlin hcov _ _ _ _ _ hw12 _ P hPL hP5 c3 hc3 N hN hmin _ hdeg _
  obtain ⟨hsub,hmatch,hsupp,hdisj⟩ := hN
  have hN' : Pre5Match L c3 N := ⟨hsub,hmatch,hsupp,hdisj⟩
  have hmin' (K : Fin 5 → PairSet 12) (hK : Pre5Match L c3 K) :
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) K :=
    hmin K (by constructor; exacts [hK.sub,hK.match_,hK.disj_supp,hK.disj_col])
  have h := residual_color L hsize hlin hcov hw12 P hPL hP5 c3 N hN' hmin' hdeg
  have h2 (e : Finset (Fin 12)) (he : e ∈ Residual L N) : e.card = 2 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  obtain ⟨c2,hc2⟩ := matrix_edge_color h2 h
  exact join_colorings L hsize 5 (by decide) c3 N hc3 hN'.match_
    (fun A e he => Finset.disjoint_left.mpr fun v hvA hve =>
      Finset.disjoint_left.mp (hN'.disj_supp (c3 A) e he)
        ((mem_supp_iff L c3 (c3 A) v).mpr ⟨A.1,A.2,hvA,rfl⟩) hve) c2 hc2
