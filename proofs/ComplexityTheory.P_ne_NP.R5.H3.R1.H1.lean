import OMAReductions.R_ComplexityTheory_P_ne_NP_R5_H3_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R5.H3.R1.H1`

Proves the Hennie–Rabin / Maass block-crossing-sequence compression and
cut-and-paste equivalence theorem for deterministic 1-way input, 1 two-way
work-tape Turing machines:
1. **Crossing-Sequence Sum Bound**: At each step, the work-tape head moves by
   at most one cell, so it crosses at most one congruence class of `B`-spaced
   boundaries. Summing over all `r : Fin B` gives `∑ r, crossCount r ≤ T₀`,
   yielding a shift `r₀ : Fin B` with `B * crossCount r₀ ≤ T₀`.
2. **Completeness (Trace Decomposition)**: Splitting the halting execution at
   every crossing of the `r₀`-shifted `B`-grid produces a segment schedule `g`
   with `B * (g.length - 1) ≤ ∑ dt = T₀ ≤ T` where every block `k : ℤ`
   independently replays its excursions on a finite `B`-cell tape `Fin B → Fin A`.
3. **Soundness (Block-Local Cut-and-Paste Stitching)**: Conversely, any valid
   block-local schedule `g` stitches back into a genuine global execution of `M`
   halting with `false`, implying `¬ P`.
-/

namespace OMA.Proof_R5_H3_R1_H1

private lemma int_ediv_emod_unique {a b q m : ℤ} (hb : 0 < b) (hm0 : 0 ≤ m) (hmb : m < b)
    (heq : a = b * q + m) : a / b = q ∧ a % b = m := by
  have hdiv := Int.emod_add_mul_ediv a b
  have h0 := Int.emod_nonneg a (ne_of_gt hb)
  have hlt := Int.emod_lt_of_pos a hb
  have hq : a / b = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt' <;> nlinarith
  exact ⟨hq, by nlinarith⟩

private def gStep {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) :
    Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
    Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)
  | .inl b => .inl b
  | .inr (st, i, t, h) => match δ st tt[i]? (t h) with
    | .inl b => .inl b
    | .inr (st', a, s, d) =>
      .inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)

private def lStep {Q A : ℕ} (B : ℕ)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) :
    Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ) →
    Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ)
  | .inl b => .inl b
  | .inr (st, i, l, o) => if h : 0 ≤ o ∧ o < B then
      match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
      | .inl b => .inl b
      | .inr (st', a, s, d) =>
        .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1)
    else .inr (st, i, l, o)

private lemma gStep_iterate_inl {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (b : Bool) (t : ℕ) :
    (gStep δ tt)^[t] (.inl b) = .inl b := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Function.iterate_succ_apply, gStep] using ih

private lemma gStep_halted_mono {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) {c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)} {t₁ t₂ : ℕ} {b : Bool}
    (hle : t₁ ≤ t₂) (hh : (gStep δ tt)^[t₁] c = .inl b) :
    (gStep δ tt)^[t₂] c = .inl b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, Function.iterate_add_apply, hh, gStep_iterate_inl]

private lemma gStep_halted_unique {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) {c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)} {t₁ t₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : (gStep δ tt)^[t₁] c = .inl b₁) (h₂ : (gStep δ tt)^[t₂] c = .inl b₂) :
    b₁ = b₂ := by
  have h1 := gStep_halted_mono δ tt (Nat.le_max_left t₁ t₂) h₁
  have h2 := gStep_halted_mono δ tt (Nat.le_max_right t₁ t₂) h₂
  rw [h1] at h2
  exact Sum.inl.inj h2

private lemma lStep_iterate_inl {Q A : ℕ} (B : ℕ)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (b : Bool) (t : ℕ) :
    (lStep B δ tt)^[t] (.inl b) = .inl b := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Function.iterate_succ_apply, lStep] using ih

private lemma lStep_iterate_out {Q A : ℕ} (B : ℕ)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (st : Fin Q) (i : ℕ) (l : Fin B → Fin A) (o : ℤ)
    (hout : ¬ (0 ≤ o ∧ o < (B : ℤ))) (t : ℕ) :
    (lStep B δ tt)^[t] (.inr (st, i, l, o)) = .inr (st, i, l, o) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    simp only [lStep, hout, ↓reduceDIte]
    exact ih

private lemma lStep_inr_of_mem {Q A : ℕ} (B : ℕ)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (st : Fin Q) (i : ℕ) (l : Fin B → Fin A) (o : Fin B) :
    lStep B δ tt (.inr (st, i, l, (o.val : ℤ))) =
      match δ st tt[i]? (l o) with
      | .inl b => .inl b
      | .inr (st', a, s, d) =>
        .inr (st', if a then i + 1 else i, Function.update l o s, (o.val : ℤ) + (d.val : ℤ) - 1) := by
  have ho : 0 ≤ (o.val : ℤ) ∧ (o.val : ℤ) < (B : ℤ) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr o.isLt⟩
  have hfin : (⟨(o.val : ℤ).toNat, by omega⟩ : Fin B) = o := by
    apply Fin.ext; simp
  dsimp only [lStep]
  rw [dif_pos ho]
  simp only [hfin]

/- ### Block Geometry -/

private def blk (B : ℕ) (r : Fin B) (h : ℤ) : ℤ :=
  (h + (r.val : ℤ)) / (B : ℤ)

private def off (B : ℕ) (hB : 0 < B) (r : Fin B) (h : ℤ) : Fin B :=
  ⟨((h + (r.val : ℤ)) % (B : ℤ)).toNat, by
    have hB0 : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
    have h0 := Int.emod_nonneg (h + (r.val : ℤ)) (ne_of_gt hB0)
    have hlt := Int.emod_lt_of_pos (h + (r.val : ℤ)) hB0
    omega⟩

private def cell (B : ℕ) (r : Fin B) (k : ℤ) (o : ℤ) : ℤ :=
  k * (B : ℤ) + o - (r.val : ℤ)

private def slice {A : ℕ} (B : ℕ) (r : Fin B) (t : ℤ → Fin A) (k : ℤ) : Fin B → Fin A :=
  fun o => t (cell B r k (o.val : ℤ))

private lemma off_val_eq (B : ℕ) (hB : 0 < B) (r : Fin B) (h : ℤ) :
    ((off B hB r h).val : ℤ) = (h + (r.val : ℤ)) % (B : ℤ) := by
  have hB0 : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
  have h0 := Int.emod_nonneg (h + (r.val : ℤ)) (ne_of_gt hB0)
  simp only [off]
  omega

private lemma cell_blk_off (B : ℕ) (hB : 0 < B) (r : Fin B) (h : ℤ) :
    cell B r (blk B r h) ((off B hB r h).val : ℤ) = h := by
  rw [cell, blk, off_val_eq]
  have hdiv := Int.emod_add_mul_ediv (h + (r.val : ℤ)) (B : ℤ)
  linarith

private lemma blk_cell (B : ℕ) (hB : 0 < B) (r : Fin B) (k : ℤ) (o : Fin B) :
    blk B r (cell B r k (o.val : ℤ)) = k := by
  have hB0 : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
  have hu := int_ediv_emod_unique (a := cell B r k (o.val : ℤ) + (r.val : ℤ))
    (b := (B : ℤ)) (q := k) (m := (o.val : ℤ)) hB0 (Int.natCast_nonneg o.val)
    (Int.ofNat_lt.mpr o.isLt) (by simp only [cell]; ring)
  exact hu.1

private lemma off_cell (B : ℕ) (hB : 0 < B) (r : Fin B) (k : ℤ) (o : Fin B) :
    off B hB r (cell B r k (o.val : ℤ)) = o := by
  have hB0 : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
  have hu := int_ediv_emod_unique (a := cell B r k (o.val : ℤ) + (r.val : ℤ))
    (b := (B : ℤ)) (q := k) (m := (o.val : ℤ)) hB0 (Int.natCast_nonneg o.val)
    (Int.ofNat_lt.mpr o.isLt) (by simp only [cell]; ring)
  apply Fin.ext
  have hv := off_val_eq B hB r (cell B r k (o.val : ℤ))
  rw [hu.2] at hv
  omega

private lemma blk_zero (B : ℕ) (hB : 0 < B) (r : Fin B) : blk B r 0 = 0 := by
  have h0 : cell B r 0 (r.val : ℤ) = 0 := by simp [cell]
  simpa [h0] using blk_cell B hB r 0 r

private lemma off_zero (B : ℕ) (hB : 0 < B) (r : Fin B) : off B hB r 0 = r := by
  have h0 : cell B r 0 (r.val : ℤ) = 0 := by simp [cell]
  simpa [h0] using off_cell B hB r 0 r

private lemma cell_zero_r (B : ℕ) (r : Fin B) : cell B r 0 (r.val : ℤ) = 0 := by
  simp [cell]

private lemma cell_shift (B : ℕ) (r : Fin B) (k k' o' : ℤ) :
    cell B r k (o' + (k' - k) * (B : ℤ)) = cell B r k' o' := by
  simp only [cell]
  ring

private lemma off_step_eq (B : ℕ) (hB : 0 < B) (r : Fin B) (h : ℤ) (d : Fin 3) :
    ((off B hB r h).val : ℤ) + (d.val : ℤ) - 1 =
      ((off B hB r (h + (d.val : ℤ) - 1)).val : ℤ) +
        (blk B r (h + (d.val : ℤ) - 1) - blk B r h) * (B : ℤ) := by
  have h1 := cell_blk_off B hB r h
  have h2 := cell_blk_off B hB r (h + (d.val : ℤ) - 1)
  simp only [cell] at h1 h2
  linarith

private lemma slice_update_same {A : ℕ} (B : ℕ) (hB : 0 < B) (r : Fin B)
    (t : ℤ → Fin A) (h : ℤ) (s : Fin A) :
    slice B r (Function.update t h s) (blk B r h) =
      Function.update (slice B r t (blk B r h)) (off B hB r h) s := by
  funext o
  simp only [slice, Function.update]
  by_cases ho : o = off B hB r h
  · subst ho
    simp [cell_blk_off]
  · have hne : cell B r (blk B r h) (o.val : ℤ) ≠ h := by
      intro heq
      apply ho
      have := off_cell B hB r (blk B r h) o
      rw [heq] at this
      exact this.symm
    simp [ho, hne]

private lemma slice_update_ne {A : ℕ} (B : ℕ) (hB : 0 < B) (r : Fin B)
    (t : ℤ → Fin A) (h : ℤ) (s : Fin A) {k : ℤ} (hk : k ≠ blk B r h) :
    slice B r (Function.update t h s) k = slice B r t k := by
  funext o
  simp only [slice, Function.update]
  have hne : cell B r k (o.val : ℤ) ≠ h := by
    intro heq
    apply hk
    have := blk_cell B hB r k o
    rw [heq] at this
    exact this.symm
  simp [hne]

/- ### Block-Local Replay Fold -/

private def stepFold {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ)
    (acc : Option (Fin B → Fin A)) (j : ℕ) : Option (Fin B → Fin A) :=
  match acc, g[j]? with
  | some l, some (kj, dt, st, o, i) =>
    if kj = k then
      match (lStep B δ tt)^[dt] (.inr (st, i, l, (o.val : ℤ))), g[j + 1]? with
      | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
        if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * (B : ℤ)) then some l' else none
      | .inl false, none => some l
      | _, _ => none
    else some l
  | _, _ => none

private def replayFrom {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ)
    (n : ℕ) (acc : Option (Fin B → Fin A)) : Option (Fin B → Fin A) :=
  (List.range n).foldl (stepFold δ tt g k) acc

private lemma stepFold_none {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ) (j : ℕ) :
    stepFold δ tt g k none j = none := rfl

private lemma replayFrom_succ {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ)
    (n : ℕ) (acc : Option (Fin B → Fin A)) :
    replayFrom δ tt g k (n + 1) acc = stepFold δ tt g k (replayFrom δ tt g k n acc) n := by
  simp [replayFrom, List.range_succ, List.foldl_append]

private lemma replayFrom_isSome_mono {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ)
    {m n : ℕ} (hle : m ≤ n) {acc : Option (Fin B → Fin A)}
    (hs : (replayFrom δ tt g k n acc).isSome) :
    (replayFrom δ tt g k m acc).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    apply ih
    rw [Nat.add_succ, replayFrom_succ] at hs
    cases h : replayFrom δ tt g k (m + d) acc with
    | none => simp [h, stepFold_none] at hs
    | some _ => simp

private lemma replayFrom_cons {Q A B : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (seg : ℤ × ℕ × Fin Q × Fin B × ℕ)
    (tail : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ)
    (acc : Option (Fin B → Fin A)) :
    replayFrom δ tt (seg :: tail) k (tail.length + 1) acc =
      replayFrom δ tt tail k tail.length (stepFold δ tt (seg :: tail) k acc 0) := by
  simp only [replayFrom, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  congr 1

/- ### Part 1: Soundness (Block-Local Cut-and-Paste Stitching) -/

private lemma lStep_sim_inr {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (r : Fin B) (k : ℤ) :
    ∀ (dt : ℕ) (st st' : Fin Q) (i i' : ℕ) (t : ℤ → Fin A) (l' : Fin B → Fin A) (o o' : ℤ),
      (lStep B δ tt)^[dt] (.inr (st, i, slice B r t k, o)) = .inr (st', i', l', o') →
      ∃ m ≤ dt, ∃ t' : ℤ → Fin A,
        (gStep δ tt)^[m] (.inr (st, i, t, cell B r k o)) = .inr (st', i', t', cell B r k o') ∧
        slice B r t' k = l' ∧
        ∀ k' ≠ k, slice B r t' k' = slice B r t k'
  | 0, st, st', i, i', t, l', o, o', h => by
    simp only [Function.iterate_zero_apply, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨0, le_rfl, t, rfl, rfl, fun _ _ => rfl⟩
  | dt + 1, st, st', i, i', t, l', o, o', h => by
    rw [Function.iterate_succ_apply] at h
    by_cases ho : 0 ≤ o ∧ o < (B : ℤ)
    · let oFin : Fin B := ⟨o.toNat, by omega⟩
      have hoEq : (oFin.val : ℤ) = o := by simp only [oFin]; omega
      rw [← hoEq, lStep_inr_of_mem] at h
      have hread : slice B r t k oFin = t (cell B r k (oFin.val : ℤ)) := rfl
      rw [hread] at h
      cases hδ : δ st tt[i]? (t (cell B r k (oFin.val : ℤ))) with
      | inl b =>
        simp only [hδ, lStep_iterate_inl] at h
        cases h
      | inr val =>
        rcases val with ⟨st1, a, s, d⟩
        simp only [hδ] at h
        let t1 : ℤ → Fin A := Function.update t (cell B r k (oFin.val : ℤ)) s
        have hblk : blk B r (cell B r k (oFin.val : ℤ)) = k := blk_cell B hB r k oFin
        have hoff : off B hB r (cell B r k (oFin.val : ℤ)) = oFin := off_cell B hB r k oFin
        have hsl_same : Function.update (slice B r t k) oFin s = slice B r t1 k := by
          have := slice_update_same B hB r t (cell B r k (oFin.val : ℤ)) s
          rw [hblk, hoff] at this
          exact this.symm
        have hsl_ne : ∀ k' ≠ k, slice B r t1 k' = slice B r t k' := fun k' hk' =>
          slice_update_ne B hB r t (cell B r k (oFin.val : ℤ)) s (by rw [hblk]; exact hk')
        rw [hsl_same] at h
        obtain ⟨m, hm, t', hrun, hst', hne'⟩ :=
          lStep_sim_inr hB δ tt r k dt st1 st' (if a then i + 1 else i) i' t1 l'
            ((oFin.val : ℤ) + (d.val : ℤ) - 1) o' h
        refine ⟨m + 1, Nat.succ_le_succ hm, t', ?_, hst',
          fun k' hk' => (hne' k' hk').trans (hsl_ne k' hk')⟩
        rw [Function.iterate_succ_apply, ← hoEq]
        simp only [gStep, hδ]
        have hcell : cell B r k (oFin.val : ℤ) + (d.val : ℤ) - 1 =
            cell B r k ((oFin.val : ℤ) + (d.val : ℤ) - 1) := by
          simp only [cell]; ring
        rw [hcell]
        exact hrun
    · simp only [lStep, ho, ↓reduceDIte] at h
      rw [lStep_iterate_out B δ tt st i (slice B r t k) o ho dt] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨0, Nat.zero_le _, t, rfl, rfl, fun _ _ => rfl⟩

private lemma lStep_sim_inl {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (r : Fin B) (k : ℤ) :
    ∀ (dt : ℕ) (st : Fin Q) (i : ℕ) (t : ℤ → Fin A) (o : ℤ) (b : Bool),
      (lStep B δ tt)^[dt] (.inr (st, i, slice B r t k, o)) = .inl b →
      ∃ m ≤ dt, (gStep δ tt)^[m] (.inr (st, i, t, cell B r k o)) = .inl b
  | 0, _, _, _, _, _, h => by cases h
  | dt + 1, st, i, t, o, b, h => by
    rw [Function.iterate_succ_apply] at h
    by_cases ho : 0 ≤ o ∧ o < (B : ℤ)
    · let oFin : Fin B := ⟨o.toNat, by omega⟩
      have hoEq : (oFin.val : ℤ) = o := by simp only [oFin]; omega
      rw [← hoEq, lStep_inr_of_mem] at h
      have hread : slice B r t k oFin = t (cell B r k (oFin.val : ℤ)) := rfl
      rw [hread] at h
      cases hδ : δ st tt[i]? (t (cell B r k (oFin.val : ℤ))) with
      | inl b' =>
        simp only [hδ, lStep_iterate_inl] at h
        rcases Sum.inl.inj h with rfl
        exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), by rw [← hoEq]; simp [gStep, hδ]⟩
      | inr val =>
        rcases val with ⟨st1, a, s, d⟩
        simp only [hδ] at h
        let t1 : ℤ → Fin A := Function.update t (cell B r k (oFin.val : ℤ)) s
        have hblk : blk B r (cell B r k (oFin.val : ℤ)) = k := blk_cell B hB r k oFin
        have hoff : off B hB r (cell B r k (oFin.val : ℤ)) = oFin := off_cell B hB r k oFin
        have hsl_same : Function.update (slice B r t k) oFin s = slice B r t1 k := by
          have := slice_update_same B hB r t (cell B r k (oFin.val : ℤ)) s
          rw [hblk, hoff] at this
          exact this.symm
        rw [hsl_same] at h
        obtain ⟨m, hm, hrun⟩ :=
          lStep_sim_inl hB δ tt r k dt st1 (if a then i + 1 else i) t1
            ((oFin.val : ℤ) + (d.val : ℤ) - 1) b h
        refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
        rw [Function.iterate_succ_apply, ← hoEq]
        simp only [gStep, hδ]
        have hcell : cell B r k (oFin.val : ℤ) + (d.val : ℤ) - 1 =
            cell B r k ((oFin.val : ℤ) + (d.val : ℤ) - 1) := by
          simp only [cell]; ring
        rw [hcell]
        exact hrun
    · simp only [lStep, ho, ↓reduceDIte] at h
      rw [lStep_iterate_out B δ tt st i (slice B r t k) o ho dt] at h
      cases h

private lemma soundness_halts_false {Q A B : ℕ} (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (r : Fin B) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ))
    (h0 : ∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0))
    (hrep : ∀ k : ℤ, (replayFrom δ tt g k g.length (some (fun _ : Fin B => ⟨0, hA⟩))).isSome) :
    ∃ T', (gStep δ tt)^[T'] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false := by
  have hgpos : 0 < g.length := by
    rcases h0 with ⟨d, hd⟩
    cases g with
    | nil => simp at hd
    | cons _ _ => simp
  have hinv : ∀ j < g.length, ∃ kj dtj stj oj ij m t,
      g[j]? = some (kj, dtj, stj, oj, ij) ∧
      (gStep δ tt)^[m] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) =
        .inr (stj, ij, t, cell B r kj (oj.val : ℤ)) ∧
      ∀ k : ℤ, replayFrom δ tt g k j (some (fun _ : Fin B => ⟨0, hA⟩)) = some (slice B r t k) := by
    intro j
    induction j with
    | zero =>
      intro _
      rcases h0 with ⟨d, hd⟩
      refine ⟨0, d, ⟨0, hQ⟩, r, 0, 0, fun _ => ⟨0, hA⟩, hd, ?_, ?_⟩
      · simp [cell_zero_r]
      · intro k; rfl
    | succ j ih =>
      intro hj1
      obtain ⟨kj, dtj, stj, oj, ij, m, t, hgj, hrun, hfold⟩ := ih (Nat.lt_of_succ_lt hj1)
      have hgj1 : g[j + 1]? = some g[j + 1] := List.getElem?_eq_getElem hj1
      rcases hnext : g[j + 1] with ⟨k', dt', st', o', i'⟩
      rw [hnext] at hgj1
      have hsome_kj : (replayFrom δ tt g kj (j + 1) (some (fun _ : Fin B => ⟨0, hA⟩))).isSome :=
        replayFrom_isSome_mono δ tt g kj (Nat.le_of_lt hj1) (hrep kj)
      rw [replayFrom_succ, hfold kj] at hsome_kj
      simp only [stepFold, hgj, hgj1, ↓reduceIte] at hsome_kj
      cases hl : (lStep B δ tt)^[dtj] (.inr (stj, ij, slice B r t kj, (oj.val : ℤ))) with
      | inl b => simp [hl] at hsome_kj
      | inr val =>
        rcases val with ⟨st1, i1, l', o1⟩
        simp only [hl] at hsome_kj
        have heq : (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * (B : ℤ)) := by
          by_contra hne
          simp [hne] at hsome_kj
        rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        obtain ⟨m', _, t', hsim, hsame, hother⟩ :=
          lStep_sim_inr hB δ tt r kj dtj stj st1 ij i1 t l' (oj.val : ℤ)
            ((o'.val : ℤ) + (k' - kj) * (B : ℤ)) hl
        refine ⟨k', dt', st1, o', i1, m' + m, t', hgj1, ?_, ?_⟩
        · rw [Function.iterate_add_apply, hrun, hsim, cell_shift]
        · intro k
          rw [replayFrom_succ, hfold k]
          simp only [stepFold, hgj, hgj1]
          by_cases hk : kj = k
          · subst hk
            simp [hl, hsame]
          · simp only [hk, ↓reduceIte]
            exact congrArg some (hother k (Ne.symm hk)).symm
  have hlast_lt : g.length - 1 < g.length := Nat.sub_lt hgpos Nat.one_pos
  obtain ⟨kl, dtl, stl, ol, il, m, t, hgl, hrun, hfold⟩ := hinv (g.length - 1) hlast_lt
  have hlen_eq : g.length - 1 + 1 = g.length := Nat.sub_add_cancel hgpos
  have hnone : g[g.length - 1 + 1]? = none := by
    rw [hlen_eq]
    exact List.getElem?_eq_none le_rfl
  have hsome_kl := hrep kl
  rw [← hlen_eq, replayFrom_succ, hfold kl] at hsome_kl
  simp only [stepFold, hgl, hnone, ↓reduceIte] at hsome_kl
  cases hl : (lStep B δ tt)^[dtl] (.inr (stl, il, slice B r t kl, (ol.val : ℤ))) with
  | inr _ => simp [hl] at hsome_kl
  | inl b =>
    cases b with
    | true => simp [hl] at hsome_kl
    | false =>
      obtain ⟨m', _, hsim⟩ := lStep_sim_inl hB δ tt r kl dtl stl il t (ol.val : ℤ) false hl
      exact ⟨m' + m, by rw [Function.iterate_add_apply, hrun, hsim]⟩

/- ### Part 2: Crossing-Sequence Sum Bound & Averaging -/

private def stepCrosses {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (B : ℕ) (r : Fin B) :
    Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) → Bool
  | .inl _ => false
  | .inr (st, i, t, h) => match δ st tt[i]? (t h) with
    | .inl _ => false
    | .inr (_, _, _, d) => decide (blk B r (h + (d.val : ℤ) - 1) ≠ blk B r h)

private def crossCount {Q A : ℕ}
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (B : ℕ) (r : Fin B) :
    Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) → ℕ → ℕ
  | _, 0 => 0
  | c, t + 1 => (if stepCrosses δ tt B r c then 1 else 0) + crossCount δ tt B r (gStep δ tt c) t

private lemma stepCrosses_unique {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ))
    {r₁ r₂ : Fin B}
    (h₁ : stepCrosses δ tt B r₁ c = true)
    (h₂ : stepCrosses δ tt B r₂ c = true) : r₁ = r₂ := by
  have hB0 : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
  cases c with
  | inl _ => simp [stepCrosses] at h₁
  | inr cfg =>
    rcases cfg with ⟨st, i, t, h⟩
    simp only [stepCrosses] at h₁ h₂
    cases hδ : δ st tt[i]? (t h) with
    | inl _ => simp [hδ] at h₁
    | inr val =>
      rcases val with ⟨st', a, s, d⟩
      simp only [hδ, decide_eq_true_eq] at h₁ h₂
      have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
      rcases hd with hd0 | hd1 | hd2
      · have hmod : ∀ r : Fin B, blk B r (h + (d.val : ℤ) - 1) ≠ blk B r h →
            (h + (r.val : ℤ)) % (B : ℤ) = 0 := by
          intro r hne
          by_contra hm0
          have hm_nn := Int.emod_nonneg (h + (r.val : ℤ)) (ne_of_gt hB0)
          have hm_lt := Int.emod_lt_of_pos (h + (r.val : ℤ)) hB0
          have hdiv := Int.emod_add_mul_ediv (h + (r.val : ℤ)) (B : ℤ)
          have hu := int_ediv_emod_unique (a := h + (d.val : ℤ) - 1 + (r.val : ℤ))
            (b := (B : ℤ)) (q := blk B r h) (m := (h + (r.val : ℤ)) % (B : ℤ) - 1)
            hB0 (by omega) (by omega) (by rw [blk, hd0]; push_cast; linarith)
          exact hne hu.1
        have hm1 := hmod r₁ h₁
        have hm2 := hmod r₂ h₂
        have hd1' := Int.emod_add_mul_ediv (h + (r₁.val : ℤ)) (B : ℤ)
        have hd2' := Int.emod_add_mul_ediv (h + (r₂.val : ℤ)) (B : ℤ)
        rw [hm1, zero_add] at hd1'
        rw [hm2, zero_add] at hd2'
        have hq : (h + (r₁.val : ℤ)) / (B : ℤ) = (h + (r₂.val : ℤ)) / (B : ℤ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt' <;> nlinarith [r₁.isLt, r₂.isLt]
        exact Fin.ext (by nlinarith)
      · rw [hd1] at h₁
        simp at h₁
      · have hmod : ∀ r : Fin B, blk B r (h + (d.val : ℤ) - 1) ≠ blk B r h →
            (h + (r.val : ℤ)) % (B : ℤ) = (B : ℤ) - 1 := by
          intro r hne
          by_contra hmB
          have hm_nn := Int.emod_nonneg (h + (r.val : ℤ)) (ne_of_gt hB0)
          have hm_lt := Int.emod_lt_of_pos (h + (r.val : ℤ)) hB0
          have hdiv := Int.emod_add_mul_ediv (h + (r.val : ℤ)) (B : ℤ)
          have hu := int_ediv_emod_unique (a := h + (d.val : ℤ) - 1 + (r.val : ℤ))
            (b := (B : ℤ)) (q := blk B r h) (m := (h + (r.val : ℤ)) % (B : ℤ) + 1)
            hB0 (by omega) (by omega) (by rw [blk, hd2]; push_cast; linarith)
          exact hne hu.1
        have hm1 := hmod r₁ h₁
        have hm2 := hmod r₂ h₂
        have hd1' := Int.emod_add_mul_ediv (h + (r₁.val : ℤ)) (B : ℤ)
        have hd2' := Int.emod_add_mul_ediv (h + (r₂.val : ℤ)) (B : ℤ)
        rw [hm1] at hd1'
        rw [hm2] at hd2'
        have hq : (h + (r₁.val : ℤ)) / (B : ℤ) = (h + (r₂.val : ℤ)) / (B : ℤ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt' <;> nlinarith [r₁.isLt, r₂.isLt]
        exact Fin.ext (by nlinarith)

private lemma sum_stepCrosses_le_one {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)) :
    ∑ r : Fin B, (if stepCrosses δ tt B r c then 1 else 0) ≤ 1 := by
  by_cases hex : ∃ r₀ : Fin B, stepCrosses δ tt B r₀ c = true
  · rcases hex with ⟨r₀, hr₀⟩
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r _ hne
      have hfalse : stepCrosses δ tt B r c ≠ true := fun ht =>
        hne (stepCrosses_unique hB δ tt c ht hr₀)
      simp [hfalse]
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
  · push Not at hex
    have hzero : ∑ r : Fin B, (if stepCrosses δ tt B r c then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [hex r]
    omega

private lemma sum_crossCount_le {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)) (t : ℕ) :
    ∑ r : Fin B, crossCount δ tt B r c t ≤ t := by
  induction t generalizing c with
  | zero => simp [crossCount]
  | succ t ih =>
    simp only [crossCount, Finset.sum_add_distrib]
    have h1 := sum_stepCrosses_le_one hB δ tt c
    have h2 := ih (gStep δ tt c)
    omega

private lemma exists_low_crossing_shift {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (c : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)) (t : ℕ) :
    ∃ r₀ : Fin B, B * crossCount δ tt B r₀ c t ≤ t := by
  have hne : (Finset.univ : Finset (Fin B)).Nonempty := ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀min⟩ := Finset.exists_min_image Finset.univ (fun r => crossCount δ tt B r c t) hne
  refine ⟨r₀, ?_⟩
  have hmul : B * crossCount δ tt B r₀ c t ≤ ∑ r : Fin B, crossCount δ tt B r c t := by
    calc B * crossCount δ tt B r₀ c t
        = ∑ _r : Fin B, crossCount δ tt B r₀ c t := by simp
      _ ≤ ∑ r : Fin B, crossCount δ tt B r c t :=
          Finset.sum_le_sum fun r _ => hr₀min r (Finset.mem_univ r)
  exact hmul.trans (sum_crossCount_le hB δ tt c t)

/- ### Part 3: Completeness (Trace Decomposition into Block-Local Segments) -/

private lemma extract_segs {Q A B : ℕ} (hB : 0 < B)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool) (r₀ : Fin B) :
    ∀ (t : ℕ) (st : Fin Q) (i : ℕ) (tape : ℤ → Fin A) (h : ℤ),
      1 ≤ t →
      (gStep δ tt)^[t] (.inr (st, i, tape, h)) = .inl false →
      (∀ s < t, ((gStep δ tt)^[s] (.inr (st, i, tape, h))).isRight) →
      ∃ g : List (ℤ × ℕ × Fin Q × Fin B × ℕ),
        (∃ d, g[0]? = some (blk B r₀ h, d, st, off B hB r₀ h, i)) ∧
        g.length - 1 = crossCount δ tt B r₀ (.inr (st, i, tape, h)) t ∧
        (g.map (·.2.1)).sum = t ∧
        ∀ k : ℤ, (replayFrom δ tt g k g.length (some (slice B r₀ tape k))).isSome
  | 0, _, _, _, _, ht, _, _ => by omega
  | t + 1, st, i, tape, h, _, hhalt, hright => by
    rw [Function.iterate_succ_apply] at hhalt
    have hread : slice B r₀ tape (blk B r₀ h) (off B hB r₀ h) = tape h := by
      simp only [slice, cell_blk_off]
    cases hδ : δ st tt[i]? (tape h) with
    | inl b =>
      simp only [gStep, hδ, gStep_iterate_inl] at hhalt
      rcases Sum.inl.inj hhalt with rfl
      have ht0 : t = 0 := by
        by_contra hne
        have h1 : 1 < t + 1 := by omega
        have hr1 := hright 1 h1
        simp [gStep, hδ] at hr1
      subst ht0
      refine ⟨[(blk B r₀ h, 1, st, off B hB r₀ h, i)], ⟨1, rfl⟩, ?_, by simp, ?_⟩
      · simp [crossCount, stepCrosses, hδ]
      · intro k
        simp only [List.length_singleton, replayFrom, List.range_one, List.foldl_cons, List.foldl_nil,
          stepFold, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil]
        by_cases hk : blk B r₀ h = k
        · subst hk
          simp [lStep_inr_of_mem, hread, hδ]
        · simp [hk]
    | inr val =>
      rcases val with ⟨st', a, s, d⟩
      let i' := if a then i + 1 else i
      let tape' := Function.update tape h s
      let h' : ℤ := h + (d.val : ℤ) - 1
      have hgstep : gStep δ tt (.inr (st, i, tape, h)) = .inr (st', i', tape', h') := by
        simp [gStep, hδ, i', tape', h']
      rw [hgstep] at hhalt
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this
        simp at hhalt
      have hright' : ∀ s < t, ((gStep δ tt)^[s] (.inr (st', i', tape', h'))).isRight := by
        intro s hs
        have := hright (s + 1) (Nat.succ_lt_succ hs)
        rwa [Function.iterate_succ_apply, hgstep] at this
      obtain ⟨tail, ⟨dt', htail0⟩, hlen', hsum', hrep'⟩ :=
        extract_segs hB δ tt r₀ t st' i' tape' h' ht1 hhalt hright'
      have hlstep1 : lStep B δ tt (.inr (st, i, slice B r₀ tape (blk B r₀ h), ((off B hB r₀ h).val : ℤ))) =
          .inr (st', i', slice B r₀ tape' (blk B r₀ h),
            ((off B hB r₀ h').val : ℤ) + (blk B r₀ h' - blk B r₀ h) * (B : ℤ)) := by
        rw [lStep_inr_of_mem, hread, hδ]
        simp only [i', tape', h']
        rw [(slice_update_same B hB r₀ tape h s).symm, off_step_eq B hB r₀ h d]
      by_cases hcross : blk B r₀ h' ≠ blk B r₀ h
      · -- Case B: Work-tape head crosses a block boundary
        refine ⟨(blk B r₀ h, 1, st, off B hB r₀ h, i) :: tail, ⟨1, rfl⟩, ?_, ?_, ?_⟩
        · have htail_pos : 0 < tail.length := by
            cases tail with
            | nil => simp at htail0
            | cons _ _ => simp
          simp only [List.length_cons, Nat.add_sub_cancel, crossCount, stepCrosses, hδ, hgstep]
          have hdec : decide (blk B r₀ (h + (d.val : ℤ) - 1) ≠ blk B r₀ h) = true :=
            decide_eq_true hcross
          rw [hdec]
          simp only [↓reduceIte]
          omega
        · simp [hsum']
          omega
        · intro k
          rw [List.length_cons, replayFrom_cons]
          by_cases hk : blk B r₀ h = k
          · subst hk
            have hst0 : stepFold δ tt ((blk B r₀ h, 1, st, off B hB r₀ h, i) :: tail) (blk B r₀ h)
                (some (slice B r₀ tape (blk B r₀ h))) 0 = some (slice B r₀ tape' (blk B r₀ h)) := by
              simp [stepFold, hlstep1, htail0]
            rw [hst0]
            exact hrep' (blk B r₀ h)
          · have hst0 : stepFold δ tt ((blk B r₀ h, 1, st, off B hB r₀ h, i) :: tail) k
                (some (slice B r₀ tape k)) 0 = some (slice B r₀ tape' k) := by
              simp only [stepFold, List.getElem?_cons_zero, hk, ↓reduceIte]
              exact congrArg some (slice_update_ne B hB r₀ tape h s (Ne.symm hk)).symm
            rw [hst0]
            exact hrep' k
      · -- Case C: Work-tape head stays in the same block
        push Not at hcross
        cases tail with
        | nil => simp at htail0
        | cons seg0 rest =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at htail0
          subst htail0
          refine ⟨(blk B r₀ h, dt' + 1, st, off B hB r₀ h, i) :: rest, ⟨dt' + 1, rfl⟩, ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.add_sub_cancel, crossCount, stepCrosses, hδ, hgstep] at hlen' ⊢
            have hdec : decide (blk B r₀ (h + (d.val : ℤ) - 1) ≠ blk B r₀ h) = false :=
              decide_eq_false (not_not.mpr hcross)
            rw [hdec]
            simpa using hlen'
          · simp only [List.map_cons, List.sum_cons] at hsum' ⊢
            omega
          · intro k
            have hrep_k := hrep' k
            rw [List.length_cons, replayFrom_cons] at hrep_k ⊢
            by_cases hk : blk B r₀ h = k
            · subst hk
              dsimp only [stepFold] at hrep_k ⊢
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
                Function.iterate_succ_apply, hlstep1, hcross, sub_self, zero_mul, add_zero,
                ↓reduceIte] at hrep_k ⊢
              cases rest with
              | nil =>
                simp only [List.length_nil, replayFrom, List.range_zero, List.foldl_nil,
                  List.getElem?_nil] at hrep_k ⊢
                cases hm : (lStep B δ tt)^[dt'] (.inr (st', i', slice B r₀ tape' (blk B r₀ h),
                    ((off B hB r₀ h').val : ℤ))) with
                | inr _ => simp [hm] at hrep_k
                | inl b =>
                  cases b with
                  | true => simp [hm] at hrep_k
                  | false => simp
              | cons r0 rs =>
                simp only [List.getElem?_cons_zero] at hrep_k ⊢
                rcases r0 with ⟨k', dt1, st1, o1, i1⟩
                cases hm : (lStep B δ tt)^[dt'] (.inr (st', i', slice B r₀ tape' (blk B r₀ h),
                    ((off B hB r₀ h').val : ℤ))) with
                | inl _ => simp only [hm] at hrep_k ⊢; exact hrep_k
                | inr val =>
                  rcases val with ⟨st2, i2, l2, o2⟩
                  simp only [hm] at hrep_k ⊢
                  exact hrep_k
            · have hk' : blk B r₀ h' ≠ k := by rw [hcross]; exact hk
              have hst_eq :
                  stepFold δ tt ((blk B r₀ h, dt' + 1, st, off B hB r₀ h, i) :: rest) k
                    (some (slice B r₀ tape k)) 0 =
                  stepFold δ tt ((blk B r₀ h', dt', st', off B hB r₀ h', i') :: rest) k
                    (some (slice B r₀ tape' k)) 0 := by
                simp only [stepFold, List.getElem?_cons_zero, hk, hk', ↓reduceIte]
                exact congrArg some (slice_update_ne B hB r₀ tape h s (Ne.symm hk)).symm
              rw [hst_eq]
              exact hrep_k

end OMA.Proof_R5_H3_R1_H1

open OMA.Proof_R5_H3_R1_H1 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1.H1 := by
  intro P Q A C hQ hA δ tt f B fB ⟨T, b, hT, hhalt, hcorr⟩
  have hB : 0 < B := Nat.two_pow_pos _
  have hf : f = gStep δ tt := rfl
  constructor
  · intro hnP
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (hcorr.mp rfl) hnP
    subst hbf
    have hex_halt : ∃ t, (gStep δ tt)^[t] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false :=
      ⟨T, hhalt⟩
    let T₀ := @Nat.find _ (Classical.decPred _) hex_halt
    have hT₀_halt : (gStep δ tt)^[T₀] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false :=
      @Nat.find_spec _ (Classical.decPred _) hex_halt
    have hT₀_le : T₀ ≤ T := @Nat.find_min' _ (Classical.decPred _) hex_halt T hhalt
    have hT₀_pos : 1 ≤ T₀ := by
      by_contra h0
      have : T₀ = 0 := by omega
      rw [this] at hT₀_halt
      simp at hT₀_halt
    have hT₀_right : ∀ s < T₀,
        ((gStep δ tt)^[s] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0))).isRight := by
      intro s hs
      cases hc : (gStep δ tt)^[s] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
      | inr _ => rfl
      | inl b' =>
        have hb' : b' = false := gStep_halted_unique δ tt hc hT₀_halt
        subst hb'
        exact absurd hc (@Nat.find_min _ (Classical.decPred _) hex_halt s hs)
    obtain ⟨r₀, hr₀⟩ := exists_low_crossing_shift hB δ tt
      (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) T₀
    obtain ⟨g, hg0, hglen, hgsum, hgrep⟩ := extract_segs hB δ tt r₀ T₀ ⟨0, hQ⟩ 0
      (fun _ => ⟨0, hA⟩) 0 hT₀_pos hT₀_halt hT₀_right
    refine ⟨r₀, g, ?_, ?_, ?_, ?_⟩
    · rwa [blk_zero B hB r₀, off_zero B hB r₀] at hg0
    · rw [hglen, hgsum]; exact hr₀
    · have hcast : (List.map (fun x : ℤ × ℕ × Fin Q × Fin B × ℕ => (x.2.1 : ℝ)) g).sum =
          (((g.map (·.2.1)).sum : ℕ) : ℝ) := by
        simp [Nat.cast_list_sum, Function.comp_def]
      rw [hcast, hgsum]
      exact (Nat.cast_le.mpr hT₀_le).trans hT
    · intro k
      have hfB : fB = lStep B δ tt := rfl
      have hhk := hgrep k
      unfold replayFrom at hhk
      convert hhk using 2
      congr 1
      funext acc j
      cases acc with
      | none => rfl
      | some l =>
        cases hgj : g[j]? with
        | none => simp [stepFold, hgj]
        | some seg =>
          rcases seg with ⟨kj, dt, st, o, i⟩
          simp only [stepFold, hgj, hfB]
          by_cases hkj : kj = k
          · simp only [hkj, ↓reduceIte]
            cases (lStep B δ tt)^[dt] (.inr (st, i, l, (o.val : ℤ))) with
            | inl b => cases b <;> cases g[j + 1]? <;> rfl
            | inr val =>
              rcases val with ⟨st1, i1, l', o1⟩
              cases g[j + 1]? with
              | none => rfl
              | some nxt =>
                rcases nxt with ⟨k', dt', st', o', i'⟩
                by_cases he : (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * (B : ℤ)) <;>
                  simp [he]
          · simp only [hkj, ↓reduceIte]
  · rintro ⟨r, g, hg0, _, _, hgrep⟩
    have hfB : fB = lStep B δ tt := rfl
    have hgrep' : ∀ k : ℤ, (replayFrom δ tt g k g.length (some (fun _ : Fin B => ⟨0, hA⟩))).isSome := by
      intro k
      have hhk := hgrep k
      unfold replayFrom
      convert hhk using 2
      congr 1
      funext acc j
      cases acc with
      | none => rfl
      | some l =>
        cases hgj : g[j]? with
        | none => simp [stepFold, hgj]
        | some seg =>
          rcases seg with ⟨kj, dt, st, o, i⟩
          simp only [stepFold, hgj, hfB]
          by_cases hkj : kj = k
          · simp only [hkj, ↓reduceIte]
            cases (lStep B δ tt)^[dt] (.inr (st, i, l, (o.val : ℤ))) with
            | inl b => cases b <;> cases g[j + 1]? <;> rfl
            | inr val =>
              rcases val with ⟨st1, i1, l', o1⟩
              cases g[j + 1]? with
              | none => rfl
              | some nxt =>
                rcases nxt with ⟨k', dt', st', o', i'⟩
                by_cases he : (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * (B : ℤ)) <;>
                  simp [he]
          · simp only [hkj, ↓reduceIte]
    obtain ⟨T', hT'⟩ := soundness_halts_false hQ hA hB δ tt r g hg0 hgrep'
    have hbf : b = false := gStep_halted_unique δ tt (by rwa [← hf]) hT'
    intro hP
    have hbt : b = true := hcorr.mpr hP
    rw [hbf] at hbt
    exact Bool.noConfusion hbt
