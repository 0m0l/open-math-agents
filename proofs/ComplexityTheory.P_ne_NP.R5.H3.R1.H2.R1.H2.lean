import OMAReductions.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1

/-!
Polynomial-size NAND circuit simulation of the bounded block-replay predicate for
`ComplexityTheory.P_ne_NP.R5.H3.R1.H2.R1.H2`.
-/

-- Credit: @GusEllerm

open Finset

section GlobalTM

variable {Q A : ℕ} (hQ : 0 < Q) (hA : 0 < A)
  (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))

private abbrev GState (Q A : ℕ) := Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ)
private abbrev BState (Q A B : ℕ) := Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ)

private def fGlobal (tt : List Bool) : GState Q A → GState Q A
  | .inl b => .inl b
  | .inr (st, i, tape, pos) =>
    match δ st tt[i]? (tape pos) with
    | .inl b => .inl b
    | .inr (st', a, s, d) =>
      .inr (st', if a then i + 1 else i, Function.update tape pos s, pos + d.val - 1)

private def fBlock (tt : List Bool) (B : ℕ) : BState Q A B → BState Q A B
  | .inl b => .inl b
  | .inr (st, i, l, o) =>
    if h : 0 ≤ o ∧ o < B then
      match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
      | .inl b => .inl b
      | .inr (st', a, s, d) =>
        .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1)
    else .inr (st, i, l, o)

private lemma fGlobal_inl (tt : List Bool) (b : Bool) (t : ℕ) :
    (fGlobal δ tt)^[t] (.inl b) = .inl b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

private lemma fGlobal_inl_mono (tt : List Bool) {S : GState Q A} {b : Bool} {s t : ℕ}
    (hst : s ≤ t) (hs : (fGlobal δ tt)^[s] S = .inl b) :
    (fGlobal δ tt)^[t] S = .inl b := by
  have h : t = (t - s) + s := (Nat.sub_add_cancel hst).symm
  rw [h, Function.iterate_add_apply, hs, fGlobal_inl]

private lemma fBlock_inl (tt : List Bool) (B : ℕ) (b : Bool) (t : ℕ) :
    (fBlock δ tt B)^[t] (.inl b) = .inl b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

private lemma fBlock_inr_pos (tt : List Bool) {B : ℕ} (st : Fin Q) (i : ℕ)
    (l : Fin B → Fin A) {o : ℤ} (h : 0 ≤ o ∧ o < (B : ℤ)) :
    fBlock δ tt B (.inr (st, i, l, o)) =
      match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
      | .inl b => .inl b
      | .inr (st', a, s, d) =>
        .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1) := by
  simp only [fBlock, dif_pos h]

private lemma fBlock_inr_neg (tt : List Bool) {B : ℕ} (st : Fin Q) (i : ℕ)
    (l : Fin B → Fin A) {o : ℤ} (h : ¬ (0 ≤ o ∧ o < (B : ℤ))) :
    fBlock δ tt B (.inr (st, i, l, o)) = .inr (st, i, l, o) := by
  simp only [fBlock, dif_neg h]

private def blockView {B : ℕ} (r : Fin B) (tape : ℤ → Fin A) (k : ℤ) : Fin B → Fin A :=
  fun o => tape (k * (B : ℤ) + (o.val : ℤ) - (r.val : ℤ))

private lemma blockView_update_same {B : ℕ} (r : Fin B) (tape : ℤ → Fin A) (k : ℤ)
    (o : Fin B) (s : Fin A) :
    blockView r (Function.update tape (k * (B : ℤ) + (o.val : ℤ) - (r.val : ℤ)) s) k =
      Function.update (blockView r tape k) o s := by
  funext o'
  unfold blockView
  by_cases h : o' = o
  · subst h; simp
  · have hne : k * (B : ℤ) + (o'.val : ℤ) - (r.val : ℤ) ≠
        k * (B : ℤ) + (o.val : ℤ) - (r.val : ℤ) := by
      intro heq
      apply h
      apply Fin.ext
      omega
    rw [Function.update_of_ne hne, Function.update_of_ne h]

private lemma blockView_update_ne {B : ℕ} (r : Fin B) (tape : ℤ → Fin A) {k k' : ℤ}
    (hk : k' ≠ k) (o : Fin B) (s : Fin A) :
    blockView r (Function.update tape (k * (B : ℤ) + (o.val : ℤ) - (r.val : ℤ)) s) k' =
      blockView r tape k' := by
  funext o'
  unfold blockView
  have hne : k' * (B : ℤ) + (o'.val : ℤ) - (r.val : ℤ) ≠
      k * (B : ℤ) + (o.val : ℤ) - (r.val : ℤ) := by
    intro heq
    have hmul : (k' - k) * (B : ℤ) = (o.val : ℤ) - (o'.val : ℤ) := by linarith
    have ho : o.val < B := o.isLt
    have ho' : o'.val < B := o'.isLt
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : (k' - k) * (B : ℤ) ≤ -(B : ℤ) := by nlinarith
      omega
    · have : (B : ℤ) ≤ (k' - k) * (B : ℤ) := by nlinarith
      omega
  rw [Function.update_of_ne hne]

private lemma fBlock_iter_sim (tt : List Bool) {B : ℕ} (r : Fin B) (k : ℤ) :
    ∀ (dt : ℕ) (st : Fin Q) (i : ℕ) (tape : ℤ → Fin A) (o : ℤ),
      match (fBlock δ tt B)^[dt] (.inr (st, i, blockView r tape k, o)) with
      | .inl b => ∃ s ≤ dt, (fGlobal δ tt)^[s] (.inr (st, i, tape, k * B + o - r.val)) = .inl b
      | .inr (st1, i1, l', o1) =>
        ∃ (s : ℕ) (tape' : ℤ → Fin A), s ≤ dt ∧
          (fGlobal δ tt)^[s] (.inr (st, i, tape, k * B + o - r.val)) =
            .inr (st1, i1, tape', k * B + o1 - r.val) ∧
          blockView r tape' k = l' ∧
          ∀ k', k' ≠ k → blockView r tape' k' = blockView r tape k' := by
  intro dt
  induction dt with
  | zero =>
    intro st i tape o
    exact ⟨0, tape, le_rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ dt ih =>
    intro st i tape o
    rw [Function.iterate_succ_apply]
    by_cases h : 0 ≤ o ∧ o < (B : ℤ)
    · rw [fBlock_inr_pos δ tt st i (blockView r tape k) h]
      let oFin : Fin B := ⟨o.toNat, by omega⟩
      have hoFin : (oFin.val : ℤ) = o := Int.toNat_of_nonneg h.1
      have hread : blockView r tape k oFin = tape (k * B + o - r.val) := by
        unfold blockView; rw [hoFin]
      cases hδ : δ st tt[i]? (blockView r tape k oFin) with
      | inl b =>
        dsimp only
        rw [fBlock_inl]
        refine ⟨1, by omega, ?_⟩
        simp only [Function.iterate_one, fGlobal, ← hread, hδ]
      | inr nxt =>
        rcases nxt with ⟨st', adv, sym, dir⟩
        dsimp only
        let tape1 := Function.update tape (k * B + o - r.val) sym
        have hbv_same : blockView r tape1 k = Function.update (blockView r tape k) oFin sym := by
          dsimp only [tape1]
          rw [← hoFin]
          exact blockView_update_same r tape k oFin sym
        have hbv_ne : ∀ k', k' ≠ k → blockView r tape1 k' = blockView r tape k' := by
          intro k' hk'
          dsimp only [tape1]
          rw [← hoFin]
          exact blockView_update_ne r tape hk' oFin sym
        have hstep_g : fGlobal δ tt (.inr (st, i, tape, k * B + o - r.val)) =
            .inr (st', if adv then i + 1 else i, tape1, k * B + (o + dir.val - 1) - r.val) := by
          simp only [fGlobal, ← hread, hδ, Sum.inr.injEq, Prod.mk.injEq, true_and]
          exact ⟨rfl, by ring⟩
        have hrec := ih st' (if adv then i + 1 else i) tape1 (o + dir.val - 1)
        rw [← hbv_same]
        cases hres : (fBlock δ tt B)^[dt] (.inr (st', if adv then i + 1 else i, blockView r tape1 k, o + dir.val - 1)) with
        | inl b =>
          rw [hres] at hrec
          obtain ⟨s, hs, hgs⟩ := hrec
          refine ⟨s + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply, hstep_g]
          exact hgs
        | inr res =>
          rcases res with ⟨st1, i1, l', o1⟩
          rw [hres] at hrec
          obtain ⟨s, tape', hs, hgs, hsame, hne⟩ := hrec
          refine ⟨s + 1, tape', by omega, ?_, hsame, fun k' hk' => (hne k' hk').trans (hbv_ne k' hk')⟩
          rw [Function.iterate_succ_apply, hstep_g]
          exact hgs
    · rw [fBlock_inr_neg δ tt st i (blockView r tape k) h]
      have hrec := ih st i tape o
      cases hres : (fBlock δ tt B)^[dt] (.inr (st, i, blockView r tape k, o)) with
      | inl b =>
        rw [hres] at hrec
        obtain ⟨s, hs, hgs⟩ := hrec
        exact ⟨s, by omega, hgs⟩
      | inr res =>
        rcases res with ⟨st1, i1, l', o1⟩
        rw [hres] at hrec
        obtain ⟨s, tape', hs, hgs, hsame, hne⟩ := hrec
        exact ⟨s, tape', by omega, hgs, hsame, hne⟩

private def replayFold (tt : List Bool) (B : ℕ)
    (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ) (m : ℕ) : Option (Fin B → Fin A) :=
  (List.range m).foldl (fun acc j => match acc, g[j]? with
    | some l, some (kj, dt, st, o, i) => if kj = k then
        match (fBlock δ tt B)^[dt] (.inr (st, i, l, o.val)), g[j + 1]? with
        | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
          if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * B) then some l' else none
        | .inl false, none => some l
        | _, _ => none else some l
    | _, _ => none) (some (fun _ : Fin B => ⟨0, hA⟩))

private lemma replayFold_succ (tt : List Bool) (B : ℕ)
    (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ) (m : ℕ) :
    replayFold hA δ tt B g k (m + 1) =
      match replayFold hA δ tt B g k m, g[m]? with
      | some l, some (kj, dt, st, o, i) => if kj = k then
          match (fBlock δ tt B)^[dt] (.inr (st, i, l, o.val)), g[m + 1]? with
          | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
            if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * B) then some l' else none
          | .inl false, none => some l
          | _, _ => none else some l
      | _, _ => none := by
  unfold replayFold
  rw [List.range_succ, List.foldl_append]
  rfl

private lemma replayFold_isSome_mono (tt : List Bool) (B : ℕ)
    (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)) (k : ℤ) {m n : ℕ} (hmn : m ≤ n)
    (hn : (replayFold hA δ tt B g k n).isSome) :
    (replayFold hA δ tt B g k m).isSome := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact hn
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hn
    · apply ih (by omega)
      rw [replayFold_succ] at hn
      cases h : replayFold hA δ tt B g k n with
      | none => simp [h] at hn
      | some l => simp

private lemma replay_imp_global (tt : List Bool) {B T : ℕ} (r : Fin B)
    (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ))
    (h0 : ∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0))
    (hsum : (g.map (·.2.1)).sum ≤ T)
    (hfold : ∀ k : ℤ, (replayFold hA δ tt B g k g.length).isSome) :
    (fGlobal δ tt)^[T] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false := by
  obtain ⟨d0, hg0⟩ := h0
  have hglen : 0 < g.length := by
    by_contra h
    have h0' : g.length = 0 := by omega
    simp [List.getElem?_eq_none (show g.length ≤ 0 by omega)] at hg0
  have hprefix : ∀ m, m < g.length →
      ∃ (s : ℕ) (tape : ℤ → Fin A) (kj : ℤ) (dt : ℕ) (st : Fin Q) (o : Fin B) (i : ℕ),
        g[m]? = some (kj, dt, st, o, i) ∧
        s ≤ ((g.take m).map (·.2.1)).sum ∧
        (fGlobal δ tt)^[s] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) =
          .inr (st, i, tape, kj * B + o.val - r.val) ∧
        ∀ k : ℤ, replayFold hA δ tt B g k m = some (blockView r tape k) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, fun _ => ⟨0, hA⟩, 0, d0, ⟨0, hQ⟩, r, 0, hg0, by simp, ?_, ?_⟩
      · simp
      · intro k; rfl
    | succ m ih =>
      intro hm
      obtain ⟨s, tape, kj, dt, st, o, i, hgm, hs, hgs, hbv⟩ := ih (by omega)
      have hnext_some : (replayFold hA δ tt B g kj (m + 1)).isSome :=
        replayFold_isSome_mono hA δ tt B g kj (by omega) (hfold kj)
      rw [replayFold_succ, hbv kj, hgm] at hnext_some
      simp only [↓reduceIte] at hnext_some
      have hgm1_some : g[m + 1]?.isSome := by simp [List.getElem?_eq_getElem hm]
      obtain ⟨⟨k', dt', st', o', i'⟩, hgm1⟩ := Option.isSome_iff_exists.mp hgm1_some
      rw [hgm1] at hnext_some
      cases hfb : (fBlock δ tt B)^[dt] (.inr (st, i, blockView r tape kj, o.val)) with
      | inl b => simp [hfb] at hnext_some
      | inr res =>
        rcases res with ⟨st1, i1, l', o1⟩
        rw [hfb] at hnext_some
        dsimp only at hnext_some
        split_ifs at hnext_some with heq
        · rcases Prod.mk.inj heq with ⟨hst1, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hi1, ho1⟩
          subst hst1 hi1
          have hsim := fBlock_iter_sim δ tt r kj dt st i tape o.val
          rw [hfb] at hsim
          obtain ⟨s1, tape', hs1, hgs1, hbv_same, hbv_ne⟩ := hsim
          have hpos_eq : kj * (B : ℤ) + o1 - (r.val : ℤ) = k' * (B : ℤ) + (o'.val : ℤ) - (r.val : ℤ) := by
            rw [ho1]; ring
          refine ⟨s + s1, tape', k', dt', st1, o', i1, hgm1, ?_, ?_, ?_⟩
          · have htake : g.take (m + 1) = g.take m ++ [(kj, dt, st, o, i)] := by
              rw [List.take_add_one, hgm, Option.toList_some]
            rw [htake, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega
          · rw [Nat.add_comm s s1, Function.iterate_add_apply, hgs, hgs1, hpos_eq]
          · intro k
            rw [replayFold_succ, hbv k, hgm]
            by_cases hk : kj = k
            · subst hk
              simp only [↓reduceIte, hfb, hgm1, ho1, ↓reduceIte, hbv_same]
            · simp only [hk, ↓reduceIte, hbv_ne k (Ne.symm hk)]
        · simp at hnext_some
  obtain ⟨s, tape, kj, dt, st, o, i, hglast, hs, hgs, hbv⟩ := hprefix (g.length - 1) (by omega)
  have hfinal := hfold kj
  have hlen_eq : g.length = (g.length - 1) + 1 := by omega
  rw [hlen_eq, replayFold_succ, hbv kj, hglast] at hfinal
  simp only [↓reduceIte] at hfinal
  have hnone : g[(g.length - 1) + 1]? = none := List.getElem?_eq_none (by omega)
  rw [hnone] at hfinal
  cases hfb : (fBlock δ tt B)^[dt] (.inr (st, i, blockView r tape kj, o.val)) with
  | inr res => simp [hfb] at hfinal
  | inl b =>
    rw [hfb] at hfinal
    cases b with
    | true => simp at hfinal
    | false =>
      have hsim := fBlock_iter_sim δ tt r kj dt st i tape o.val
      rw [hfb] at hsim
      obtain ⟨s1, hs1, hgs1⟩ := hsim
      have htot : s + s1 ≤ T := by
        have htake : g = g.take (g.length - 1) ++ [(kj, dt, st, o, i)] := by
          have h1 := List.take_add_one (l := g) (i := g.length - 1)
          rw [show g.length - 1 + 1 = g.length by omega, List.take_length, hglast, Option.toList_some] at h1
          exact h1
        have hsum_eq : (g.map (·.2.1)).sum = ((g.take (g.length - 1)).map (·.2.1)).sum + dt := by
          conv_lhs => rw [htake]
          rw [List.map_append, List.sum_append]
          simp
        omega
      refine fGlobal_inl_mono δ tt htot ?_
      rw [Nat.add_comm s s1, Function.iterate_add_apply, hgs, hgs1]

private lemma global_step_pos_diff (tt : List Bool)
    {st st' : Fin Q} {i i' : ℕ} {tape tape' : ℤ → Fin A} {pos pos' : ℤ}
    (hstep : fGlobal δ tt (.inr (st, i, tape, pos)) = .inr (st', i', tape', pos')) :
    |pos' - pos| ≤ 1 := by
  unfold fGlobal at hstep
  cases hδ : δ st tt[i]? (tape pos) with
  | inl b => simp [hδ] at hstep
  | inr nxt =>
    rcases nxt with ⟨_, _, _, d⟩
    simp only [hδ, Sum.inr.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨_, _, _, hpos⟩
    have hd := d.isLt
    rw [abs_le]
    omega

private lemma fBlock_stay_sim (tt : List Bool) {B : ℕ} (hB : 0 < B) (r : Fin B) (k : ℤ)
    (S₀ : GState Q A) (t₀ : ℕ) :
    ∀ (t1 t2 : ℕ), t1 < t2 → t2 ≤ t₀ →
      (∀ s, t1 ≤ s → s < t2 →
        ∀ st i tape pos, (fGlobal δ tt)^[s] S₀ = .inr (st, i, tape, pos) →
          (pos + r.val) / (B : ℤ) = k) →
      ∀ st1 i1 tape1 pos1, (fGlobal δ tt)^[t1] S₀ = .inr (st1, i1, tape1, pos1) →
      match (fGlobal δ tt)^[t2] S₀ with
      | .inl b => (fBlock δ tt B)^[t2 - t1] (.inr (st1, i1, blockView r tape1 k, (pos1 + r.val) % B)) = .inl b
      | .inr (st2, i2, tape2, pos2) =>
        (fBlock δ tt B)^[t2 - t1] (.inr (st1, i1, blockView r tape1 k, (pos1 + r.val) % B)) =
          .inr (st2, i2, blockView r tape2 k, pos2 + r.val - k * B) ∧
        ∀ k', k' ≠ k → blockView r tape2 k' = blockView r tape1 k' := by
  intro t1 t2
  induction hdt : t2 - t1 generalizing t1 with
  | zero => omega
  | succ dt ih =>
    intro hlt hle hstay st1 i1 tape1 pos1 ht1
    have hBpos : (0 : ℤ) < B := by exact_mod_cast hB
    have hk1 : (pos1 + r.val) / (B : ℤ) = k := hstay t1 le_rfl hlt st1 i1 tape1 pos1 ht1
    let o1 : ℤ := (pos1 + r.val) % B
    have ho1_nonneg : 0 ≤ o1 := Int.emod_nonneg _ hBpos.ne'
    have ho1_lt : o1 < B := Int.emod_lt_of_pos _ hBpos
    have hdiv_mod : k * (B : ℤ) + o1 = pos1 + r.val := by
      rw [← hk1, mul_comm]; exact Int.mul_ediv_add_emod (pos1 + r.val) B
    have hpos1_eq : k * (B : ℤ) + o1 - r.val = pos1 := by linarith
    let oFin : Fin B := ⟨o1.toNat, by omega⟩
    have hoFin : (oFin.val : ℤ) = o1 := Int.toNat_of_nonneg ho1_nonneg
    have hread : blockView r tape1 k oFin = tape1 pos1 := by
      unfold blockView; rw [hoFin, hpos1_eq]
    have ht1_succ : (fGlobal δ tt)^[t1 + 1] S₀ = fGlobal δ tt (.inr (st1, i1, tape1, pos1)) := by
      rw [Function.iterate_succ_apply', ht1]
    cases hδ : δ st1 tt[i1]? (tape1 pos1) with
    | inl b =>
      have ht1s : (fGlobal δ tt)^[t1 + 1] S₀ = .inl b := by
        rw [ht1_succ]; simp [fGlobal, hδ]
      have ht2_eq : (fGlobal δ tt)^[t2] S₀ = .inl b := fGlobal_inl_mono δ tt (by omega) ht1s
      rw [ht2_eq]
      rw [Function.iterate_succ_apply, fBlock_inr_pos δ tt st1 i1 (blockView r tape1 k) ⟨ho1_nonneg, ho1_lt⟩]
      change (fBlock δ tt B)^[dt] (match δ st1 tt[i1]? (blockView r tape1 k oFin) with
        | .inl b => .inl b
        | .inr (st', a, s, d) =>
          .inr (st', if a then i1 + 1 else i1, Function.update (blockView r tape1 k) oFin s, o1 + d.val - 1)) = .inl b
      rw [hread, hδ, fBlock_inl]
    | inr nxt =>
      rcases nxt with ⟨st', adv, sym, dir⟩
      let i' := if adv then i1 + 1 else i1
      let tape' := Function.update tape1 pos1 sym
      let pos' := pos1 + dir.val - 1
      have ht1s : (fGlobal δ tt)^[t1 + 1] S₀ = .inr (st', i', tape', pos') := by
        rw [ht1_succ]; simp only [fGlobal, hδ, i', tape', pos']
      have hbv_same : blockView r tape' k = Function.update (blockView r tape1 k) oFin sym := by
        dsimp only [tape']
        rw [← hpos1_eq, ← hoFin]
        exact blockView_update_same r tape1 k oFin sym
      have hbv_ne : ∀ k', k' ≠ k → blockView r tape' k' = blockView r tape1 k' := by
        intro k' hk'
        dsimp only [tape']
        rw [← hpos1_eq, ← hoFin]
        exact blockView_update_ne r tape1 hk' oFin sym
      have hstep_b : fBlock δ tt B (.inr (st1, i1, blockView r tape1 k, o1)) =
          .inr (st', i', blockView r tape' k, o1 + dir.val - 1) := by
        rw [fBlock_inr_pos δ tt st1 i1 (blockView r tape1 k) ⟨ho1_nonneg, ho1_lt⟩]
        change (match δ st1 tt[i1]? (blockView r tape1 k oFin) with
          | Sum.inl b => Sum.inl b
          | Sum.inr (st', a, s, d) =>
            Sum.inr (st', if a then i1 + 1 else i1, Function.update (blockView r tape1 k) oFin s, o1 + d.val - 1)) = _
        rw [hread, hδ]
        dsimp only
        rw [← hbv_same]
      cases dt with
      | zero =>
        have ht2_eq : t2 = t1 + 1 := by omega
        subst ht2_eq
        rw [ht1s]
        refine ⟨?_, hbv_ne⟩
        rw [Function.iterate_one, hstep_b]
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
        dsimp only [pos']
        linarith
      | succ dt' =>
        have hk' : (pos' + r.val) / (B : ℤ) = k :=
          hstay (t1 + 1) (by omega) (by omega) st' i' tape' pos' ht1s
        have ho'_eq : o1 + (dir.val : ℤ) - 1 = (pos' + r.val) % B := by
          have hdm : k * (B : ℤ) + (pos' + r.val) % B = pos' + r.val := by
            rw [← hk', mul_comm]; exact Int.mul_ediv_add_emod (pos' + r.val) B
          dsimp only [pos'] at hdm ⊢
          linarith
        have hrec := ih (t1 + 1) (by omega) (by omega) hle
          (fun s hs1 hs2 => hstay s (by omega) hs2) st' i' tape' pos' ht1s
        rw [Function.iterate_succ_apply, hstep_b, ho'_eq]
        cases hres : (fGlobal δ tt)^[t2] S₀ with
        | inl b =>
          rw [hres] at hrec
          exact hrec
        | inr res =>
          rcases res with ⟨st2, i2, tape2, pos2⟩
          rw [hres] at hrec
          exact ⟨hrec.1, fun k' hk' => (hrec.2 k' hk').trans (hbv_ne k' hk')⟩

end GlobalTM

private def splitRunsAcc (K : ℕ → ℤ) : ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | 0 => (0, 1, [])
  | m + 1 =>
    let (a, b, prev) := splitRunsAcc K m
    if K (m + 1) = K m then (a, m + 2, prev)
    else (m + 1, m + 2, prev ++ [(a, b)])

private def splitRuns (K : ℕ → ℤ) (m : ℕ) : List (ℕ × ℕ) :=
  let (a, b, prev) := splitRunsAcc K m
  prev ++ [(a, b)]

private lemma splitRuns_props (K : ℕ → ℤ) (m : ℕ) :
    let L := splitRuns K m
    L.length = ((Finset.range m).filter (fun s => K (s + 1) ≠ K s)).card + 1 ∧
    (∃ b, L[0]? = some (0, b)) ∧
    (L.map (fun p => p.2 - p.1)).sum = m + 1 ∧
    (∀ j (hj : j < L.length),
      L[j].1 < L[j].2 ∧ L[j].2 ≤ m + 1 ∧
      ∀ s, L[j].1 ≤ s → s < L[j].2 → K s = K L[j].1) ∧
    (∀ j (hj : j + 1 < L.length), L[j].2 = L[j + 1].1) ∧
    (∀ h : 0 < L.length, L[L.length - 1].2 = m + 1) := by
  induction m with
  | zero =>
    dsimp only [splitRuns, splitRunsAcc]
    refine ⟨by simp, ⟨1, rfl⟩, by simp, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      refine ⟨by simp, by simp, fun s h1 h2 => ?_⟩
      simp at h1 h2
      obtain rfl : s = 0 := by omega
      simp
    · intro j hj; simp at hj
    · intro _; simp
  | succ m ih =>
    rcases hacc : splitRunsAcc K m with ⟨a, b, prev⟩
    have hL_eq : splitRuns K m = prev ++ [(a, b)] := by simp [splitRuns, hacc]
    let P : List (ℕ × ℕ) → Prop := fun L =>
      L.length = ((Finset.range m).filter (fun s => K (s + 1) ≠ K s)).card + 1 ∧
      (∃ b, L[0]? = some (0, b)) ∧
      (L.map (fun p => p.2 - p.1)).sum = m + 1 ∧
      (∀ j (hj : j < L.length),
        L[j].1 < L[j].2 ∧ L[j].2 ≤ m + 1 ∧
        ∀ s, L[j].1 ≤ s → s < L[j].2 → K s = K L[j].1) ∧
      (∀ j (hj : j + 1 < L.length), L[j].2 = L[j + 1].1) ∧
      (∀ h : 0 < L.length, L[L.length - 1].2 = m + 1)
    change P (splitRuns K m) at ih
    rw [hL_eq] at ih
    rcases ih with ⟨hlen, ⟨b0, h0⟩, hsum, hruns, hadj, hlast⟩
    have hb_eq : b = m + 1 := by
      have hpos : 0 < (prev ++ [(a, b)]).length := by simp
      have hl := hlast hpos
      simp at hl
      exact hl
    have hab_lt : a < b := by
      have hl := hruns prev.length (by simp)
      simp at hl
      exact hl.1
    have hconst_last : ∀ s, a ≤ s → s < b → K s = K a := by
      have hl := hruns prev.length (by simp)
      simp at hl
      exact hl.2.2
    have hKm : K m = K a := hconst_last m (by omega) (by omega)
    let P1 : List (ℕ × ℕ) → Prop := fun L =>
      L.length = ((Finset.range (m + 1)).filter (fun s => K (s + 1) ≠ K s)).card + 1 ∧
      (∃ b, L[0]? = some (0, b)) ∧
      (L.map (fun p => p.2 - p.1)).sum = m + 1 + 1 ∧
      (∀ j (hj : j < L.length),
        L[j].1 < L[j].2 ∧ L[j].2 ≤ m + 1 + 1 ∧
        ∀ s, L[j].1 ≤ s → s < L[j].2 → K s = K L[j].1) ∧
      (∀ j (hj : j + 1 < L.length), L[j].2 = L[j + 1].1) ∧
      (∀ h : 0 < L.length, L[L.length - 1].2 = m + 1 + 1)
    change P1 (splitRuns K (m + 1))
    by_cases hKeq : K (m + 1) = K m
    · have hL1 : splitRuns K (m + 1) = prev ++ [(a, m + 2)] := by
        simp [splitRuns, splitRunsAcc, hacc, hKeq]
      rw [hL1]
      dsimp only [P1]
      have hfilter : ((Finset.range (m + 1)).filter (fun s => K (s + 1) ≠ K s)).card =
          ((Finset.range m).filter (fun s => K (s + 1) ≠ K s)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (not_not.mpr hKeq)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
      · cases prev with
        | nil => exact ⟨m + 2, by simp at h0 ⊢; omega⟩
        | cons x xs =>
          simp only [List.cons_append, List.getElem?_cons_zero] at h0 ⊢
          exact ⟨b0, h0⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero] at hsum ⊢
        omega
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjp : j < prev.length
        · have hj1 : j < (prev ++ [(a, b)]).length := by simp; omega
          have hr := hruns j hj1
          have hget1 : (prev ++ [(a, m + 2)])[j] = prev[j] := List.getElem_append_left hjp
          have hget2 : (prev ++ [(a, b)])[j] = prev[j] := List.getElem_append_left hjp
          rw [hget1]; rw [hget2] at hr
          exact ⟨hr.1, by omega, hr.2.2⟩
        · have hjeq : j = prev.length := by omega
          subst hjeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          refine ⟨by omega, le_rfl, fun s hs1 hs2 => ?_⟩
          by_cases hsm : s = m + 1
          · rw [hsm, hKeq, hKm]
          · exact hconst_last s hs1 (by omega)
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        have hjp : j < prev.length := by omega
        have hj1 : j + 1 < (prev ++ [(a, b)]).length := by simp; omega
        have ha := hadj j hj1
        have h1 : (prev ++ [(a, m + 2)])[j] = prev[j] := List.getElem_append_left hjp
        have h2 : (prev ++ [(a, b)])[j] = prev[j] := List.getElem_append_left hjp
        rw [h1]; rw [h2] at ha
        by_cases hj1p : j + 1 < prev.length
        · rw [List.getElem_append_left hj1p]
          rw [List.getElem_append_left hj1p] at ha
          exact ha
        · have hge : prev.length ≤ j + 1 := by omega
          rw [List.getElem_append_right hge]
          rw [List.getElem_append_right hge] at ha
          have hsub : j + 1 - prev.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero] at ha ⊢
          exact ha
      · intro _; simp
    · have hL1 : splitRuns K (m + 1) = (prev ++ [(a, b)]) ++ [(m + 1, m + 2)] := by
        simp [splitRuns, splitRunsAcc, hacc, hKeq]
      rw [hL1]
      dsimp only [P1]
      have hfilter : ((Finset.range (m + 1)).filter (fun s => K (s + 1) ≠ K s)).card =
          ((Finset.range m).filter (fun s => K (s + 1) ≠ K s)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hKeq,
          Finset.card_insert_of_notMem (by simp)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
      · refine ⟨b0, ?_⟩
        rw [List.getElem?_append_left (by simp)]
        exact h0
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero] at hsum ⊢
        omega
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjp : j < (prev ++ [(a, b)]).length
        · have hr := hruns j hjp
          rw [List.getElem_append_left hjp]
          exact ⟨hr.1, by omega, hr.2.2⟩
        · have hjeq : j = (prev ++ [(a, b)]).length := by simp at hjp; simp; omega
          subst hjeq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          refine ⟨by omega, le_rfl, fun s hs1 hs2 => ?_⟩
          obtain rfl : s = m + 1 := by omega
          rfl
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hj1p : j + 1 < (prev ++ [(a, b)]).length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1p]
          exact hadj j hj1p
        · have hjeq : j = (prev ++ [(a, b)]).length - 1 := by simp at hj1p ⊢; omega
          have hj_lt : j < (prev ++ [(a, b)]).length := by simp at hj1p ⊢; omega
          rw [List.getElem_append_left hj_lt]
          have hge : (prev ++ [(a, b)]).length ≤ j + 1 := by omega
          rw [List.getElem_append_right hge]
          have hsub : j + 1 - (prev ++ [(a, b)]).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          have hl := hlast (by simp)
          have hget : (prev ++ [(a, b)])[j]'hj_lt =
              (prev ++ [(a, b)])[(prev ++ [(a, b)]).length - 1]'(by simp) := by
            congr 1
          rw [hget]
          exact hl
      · intro _; simp

section GlobalTM2

variable {Q A : ℕ} (hQ : 0 < Q) (hA : 0 < A)
  (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))

private lemma global_imp_replay (tt : List Bool) {B T : ℕ} (hB : 0 < B)
    (hrej : (fGlobal δ tt)^[T] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false) :
    ∃ (r : Fin B) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)),
      (∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0)) ∧
      B * (g.length - 1) ≤ (g.map (·.2.1)).sum ∧
      (g.map (·.2.1)).sum ≤ T ∧
      ∀ k : ℤ, (replayFold hA δ tt B g k g.length).isSome := by
  classical
  let S₀ : GState Q A := .inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)
  have hex : ∃ t, (fGlobal δ tt)^[t] S₀ = .inl false := ⟨T, hrej⟩
  let t₀ := Nat.find hex
  have ht₀_spec : (fGlobal δ tt)^[t₀] S₀ = .inl false := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := Nat.find_min' hex hrej
  have ht₀_pos : 0 < t₀ := by
    by_contra h
    have h0 : t₀ = 0 := by omega
    rw [h0] at ht₀_spec
    simp [S₀] at ht₀_spec
  have htrace : ∀ s < t₀, ∃ st i tape pos, (fGlobal δ tt)^[s] S₀ = .inr (st, i, tape, pos) := by
    intro s hs
    cases h : (fGlobal δ tt)^[s] S₀ with
    | inl b =>
      have hT := fGlobal_inl_mono δ tt (le_of_lt hs) h
      rw [ht₀_spec] at hT
      cases hT
      exact (Nat.find_min hex hs h).elim
    | inr x => rcases x with ⟨st, i, tape, pos⟩; exact ⟨st, i, tape, pos, rfl⟩
  let stAt (s : ℕ) : Fin Q := if h : s < t₀ then (htrace s h).choose else ⟨0, hQ⟩
  let iAt (s : ℕ) : ℕ := if h : s < t₀ then (htrace s h).choose_spec.choose else 0
  let tapeAt (s : ℕ) : ℤ → Fin A :=
    if h : s < t₀ then (htrace s h).choose_spec.choose_spec.choose else fun _ => ⟨0, hA⟩
  let posAt (s : ℕ) : ℤ :=
    if h : s < t₀ then (htrace s h).choose_spec.choose_spec.choose_spec.choose else 0
  have hAt : ∀ s (h : s < t₀), (fGlobal δ tt)^[s] S₀ = .inr (stAt s, iAt s, tapeAt s, posAt s) := by
    intro s h
    simp only [stAt, iAt, tapeAt, posAt, dif_pos h]
    exact (htrace s h).choose_spec.choose_spec.choose_spec.choose_spec
  have hAt0 : stAt 0 = ⟨0, hQ⟩ ∧ iAt 0 = 0 ∧ tapeAt 0 = (fun _ => ⟨0, hA⟩) ∧ posAt 0 = 0 := by
    have h0 := hAt 0 ht₀_pos
    simp only [Function.iterate_zero, id_eq, S₀, Sum.inr.injEq, Prod.mk.injEq] at h0
    exact ⟨h0.1.symm, h0.2.1.symm, h0.2.2.1.symm, h0.2.2.2.symm⟩
  have hBpos : (0 : ℤ) < B := by exact_mod_cast hB
  let blk (r : Fin B) (p : ℤ) : ℤ := (p + r.val) / (B : ℤ)
  let off (r : Fin B) (p : ℤ) : Fin B :=
    ⟨((p + r.val) % (B : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (p + r.val) hBpos.ne'
      have h2 := Int.emod_lt_of_pos (p + r.val) hBpos
      omega⟩
  have hcross_le_one : ∀ s ∈ Finset.range (t₀ - 1),
      ((Finset.univ : Finset (Fin B)).filter fun r => blk r (posAt (s + 1)) ≠ blk r (posAt s)).card ≤ 1 := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hstep : fGlobal δ tt (.inr (stAt s, iAt s, tapeAt s, posAt s)) =
        .inr (stAt (s + 1), iAt (s + 1), tapeAt (s + 1), posAt (s + 1)) := by
      rw [← hAt s (by omega), ← Function.iterate_succ_apply' (fGlobal δ tt) s S₀, hAt (s + 1) (by omega)]
    have hdiff := global_step_pos_diff δ tt hstep
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk] at hr₁ hr₂
    rw [abs_le] at hdiff
    have hcases : posAt (s + 1) = posAt s - 1 ∨ posAt (s + 1) = posAt s ∨ posAt (s + 1) = posAt s + 1 := by omega
    rcases hcases with hdec | heq | hinc
    · have hmod : ∀ r : Fin B, (posAt s - 1 + r.val) / (B : ℤ) ≠ (posAt s + r.val) / (B : ℤ) →
          (posAt s + r.val) % (B : ℤ) = 0 := by
        intro r hne
        by_contra hnz
        have hpos_m : 0 < (posAt s + r.val) % (B : ℤ) :=
          lt_of_le_of_ne (Int.emod_nonneg _ hBpos.ne') (Ne.symm hnz)
        have hlt_m : (posAt s + r.val) % (B : ℤ) < B := Int.emod_lt_of_pos _ hBpos
        have hdm : (B : ℤ) * ((posAt s + r.val) / B) + ((posAt s + r.val) % B - 1) =
            posAt s - 1 + r.val := by
          have := Int.mul_ediv_add_emod (posAt s + r.val) B
          linarith
        have h0 : 0 ≤ (posAt s + r.val) % (B : ℤ) - 1 := by linarith
        have h1 : (posAt s + r.val) % (B : ℤ) - 1 < (B : ℤ) := by linarith
        have hq : ((B : ℤ) * ((posAt s + r.val) / B) + ((posAt s + r.val) % B - 1)) / (B : ℤ) =
            (posAt s + r.val) / (B : ℤ) := by
          rw [Int.mul_add_ediv_left _ _ hBpos.ne', Int.ediv_eq_zero_of_lt h0 h1, add_zero]
        rw [hdm] at hq
        exact hne hq
      rw [hdec] at hr₁ hr₂
      have hm1 := hmod r₁ hr₁
      have hm2 := hmod r₂ hr₂
      have hsub : ((r₁.val : ℤ) - (r₂.val : ℤ)) % (B : ℤ) = 0 := by
        have : (r₁.val : ℤ) - (r₂.val : ℤ) = (posAt s + r₁.val) - (posAt s + r₂.val) := by ring
        rw [this, Int.sub_emod, hm1, hm2]; simp
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      have hq0 : q = 0 := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
      rw [hq0, mul_zero] at hq
      apply Fin.ext; omega
    · rw [heq] at hr₁; exact (hr₁ rfl).elim
    · have hmod : ∀ r : Fin B, (posAt s + 1 + r.val) / (B : ℤ) ≠ (posAt s + r.val) / (B : ℤ) →
          (posAt s + 1 + r.val) % (B : ℤ) = 0 := by
        intro r hne
        by_contra hnz
        have hpos_m : 0 < (posAt s + 1 + r.val) % (B : ℤ) :=
          lt_of_le_of_ne (Int.emod_nonneg _ hBpos.ne') (Ne.symm hnz)
        have hlt_m : (posAt s + 1 + r.val) % (B : ℤ) < B := Int.emod_lt_of_pos _ hBpos
        have hdm : (B : ℤ) * ((posAt s + 1 + r.val) / B) + ((posAt s + 1 + r.val) % B - 1) =
            posAt s + r.val := by
          have := Int.mul_ediv_add_emod (posAt s + 1 + r.val) B
          linarith
        have h0 : 0 ≤ (posAt s + 1 + r.val) % (B : ℤ) - 1 := by linarith
        have h1 : (posAt s + 1 + r.val) % (B : ℤ) - 1 < (B : ℤ) := by linarith
        have hq : ((B : ℤ) * ((posAt s + 1 + r.val) / B) + ((posAt s + 1 + r.val) % B - 1)) / (B : ℤ) =
            (posAt s + 1 + r.val) / (B : ℤ) := by
          rw [Int.mul_add_ediv_left _ _ hBpos.ne', Int.ediv_eq_zero_of_lt h0 h1, add_zero]
        rw [hdm] at hq
        exact hne hq.symm
      rw [hinc] at hr₁ hr₂
      have hm1 := hmod r₁ hr₁
      have hm2 := hmod r₂ hr₂
      have hsub : ((r₁.val : ℤ) - (r₂.val : ℤ)) % (B : ℤ) = 0 := by
        have : (r₁.val : ℤ) - (r₂.val : ℤ) = (posAt s + 1 + r₁.val) - (posAt s + 1 + r₂.val) := by ring
        rw [this, Int.sub_emod, hm1, hm2]; simp
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      have hq0 : q = 0 := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
      rw [hq0, mul_zero] at hq
      apply Fin.ext; omega
  let crossSet (r : Fin B) : Finset ℕ :=
    (Finset.range (t₀ - 1)).filter fun s => blk r (posAt (s + 1)) ≠ blk r (posAt s)
  have hsum_cross : (∑ r : Fin B, (crossSet r).card) ≤ t₀ - 1 := by
    calc
      (∑ r : Fin B, (crossSet r).card)
          = ∑ r : Fin B, ∑ s ∈ Finset.range (t₀ - 1),
              if blk r (posAt (s + 1)) ≠ blk r (posAt s) then 1 else 0 :=
            Finset.sum_congr rfl fun r _ => Finset.card_filter _ _
      _ = ∑ s ∈ Finset.range (t₀ - 1),
            ∑ r : Fin B, if blk r (posAt (s + 1)) ≠ blk r (posAt s) then 1 else 0 := Finset.sum_comm
      _ = ∑ s ∈ Finset.range (t₀ - 1),
            ((Finset.univ : Finset (Fin B)).filter fun r => blk r (posAt (s + 1)) ≠ blk r (posAt s)).card :=
            Finset.sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _s ∈ Finset.range (t₀ - 1), 1 := Finset.sum_le_sum fun s hs => hcross_le_one s hs
      _ = t₀ - 1 := by simp
  have hex_r : ∃ r : Fin B, B * (crossSet r).card ≤ t₀ - 1 := by
    by_contra hall
    push Not at hall
    have hgt : t₀ - 1 < ∑ r : Fin B, (crossSet r).card := by
      have h1 : B * (t₀ - 1) < ∑ r : Fin B, B * (crossSet r).card := by
        have hlt_sum : ∑ _r : Fin B, (t₀ - 1) < ∑ r : Fin B, B * (crossSet r).card :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hB⟩⟩) fun r _ => hall r
        simpa [Finset.sum_const, Fintype.card_fin] using hlt_sum
      rw [← Finset.mul_sum] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    omega
  obtain ⟨r, hr_bound⟩ := hex_r
  let K : ℕ → ℤ := fun s => blk r (posAt s)
  let L := splitRuns K (t₀ - 1)
  obtain ⟨hL_len, ⟨b0, hL0⟩, hL_sum, hL_runs, hL_adj, hL_last⟩ := splitRuns_props K (t₀ - 1)
  have ht0_eq : t₀ - 1 + 1 = t₀ := by omega
  let g : List (ℤ × ℕ × Fin Q × Fin B × ℕ) :=
    L.map fun p => (K p.1, p.2 - p.1, stAt p.1, off r (posAt p.1), iAt p.1)
  have hg_len : g.length = L.length := List.length_map _
  have hg_sum : (g.map (·.2.1)).sum = t₀ := by
    have : g.map (·.2.1) = L.map (fun p => p.2 - p.1) := by
      simp [g, Function.comp_def]
    rw [this, hL_sum, ht0_eq]
  refine ⟨r, g, ?_, ?_, ?_, ?_⟩
  · refine ⟨b0 - 0, ?_⟩
    dsimp only [g]
    rw [List.getElem?_map, hL0, Option.map_some]
    congr 1
    have hblk0 : K 0 = 0 := by
      simp only [K, blk, hAt0.2.2.2, zero_add]
      exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.isLt)
    have hoff0 : off r (posAt 0) = r := by
      apply Fin.ext
      simp only [off, hAt0.2.2.2, zero_add]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.isLt)]
      exact Int.toNat_natCast r.val
    rw [hblk0, hAt0.1, hoff0, hAt0.2.1]
  · rw [hg_len, hL_len, hg_sum]
    have hcard : ((Finset.range (t₀ - 1)).filter (fun s => K (s + 1) ≠ K s)).card = (crossSet r).card := rfl
    rw [hcard, Nat.add_sub_cancel]
    omega
  · rw [hg_sum]; exact ht₀_le
  · -- Prove foldl invariant for every k : ℤ
    have hinv : ∀ m, m ≤ L.length →
        ∀ k : ℤ,
          if hm : m < L.length then
            replayFold hA δ tt B g k m = some (blockView r (tapeAt L[m].1) k)
          else (replayFold hA δ tt B g k m).isSome := by
      intro m
      induction m with
      | zero =>
        intro _ k
        have hpos : 0 < L.length := by rw [hL_len]; omega
        rw [dif_pos hpos]
        have hL0_fst : L[0].1 = 0 := by
          have := List.getElem?_eq_getElem hpos
          rw [hL0] at this
          exact congrArg Prod.fst (Option.some.inj this).symm
        rw [hL0_fst, hAt0.2.2.1]
        rfl
      | succ m ih =>
        intro hm k
        have hm_lt : m < L.length := by omega
        have hprev : replayFold hA δ tt B g k m = some (blockView r (tapeAt L[m].1) k) := by
          have := ih (by omega) k
          rwa [dif_pos hm_lt] at this
        have hrun := hL_runs m hm_lt
        have ht2_le : L[m].2 ≤ t₀ := ht0_eq ▸ hrun.2.1
        have ht1_lt : L[m].1 < t₀ := lt_of_lt_of_le hrun.1 ht2_le
        have hgm : g[m]? = some (K L[m].1, L[m].2 - L[m].1, stAt L[m].1, off r (posAt L[m].1), iAt L[m].1) := by
          simp [g, List.getElem?_eq_getElem hm_lt]
        have hoff_val : ((off r (posAt L[m].1)).val : ℤ) = (posAt L[m].1 + r.val) % (B : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hBpos.ne')
        have hstay : ∀ s, L[m].1 ≤ s → s < L[m].2 →
            ∀ st i tape pos, (fGlobal δ tt)^[s] S₀ = .inr (st, i, tape, pos) →
              (pos + r.val) / (B : ℤ) = K L[m].1 := by
          intro s hs1 hs2 st i tape pos hfs
          have hs_lt : s < t₀ := by omega
          have hEq := (hAt s hs_lt).symm.trans hfs
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
          rw [← hEq.2.2.2]
          exact hrun.2.2 s hs1 hs2
        have hsim := fBlock_stay_sim δ tt hB r (K L[m].1) S₀ t₀ L[m].1 L[m].2
          hrun.1 ht2_le hstay (stAt L[m].1) (iAt L[m].1) (tapeAt L[m].1) (posAt L[m].1)
          (hAt L[m].1 ht1_lt)
        by_cases hm1 : m + 1 < L.length
        · rw [dif_pos hm1]
          have hadj_m : L[m].2 = L[m + 1].1 := hL_adj m hm1
          have ht2_lt : L[m].2 < t₀ := by
            rw [hadj_m]
            have hr1 := hL_runs (m + 1) hm1
            have hle : L[m + 1].2 ≤ t₀ := by rw [← ht0_eq]; exact hr1.2.1
            exact lt_of_lt_of_le hr1.1 hle
          have hgm1 : g[m + 1]? = some (K L[m + 1].1, L[m + 1].2 - L[m + 1].1,
              stAt L[m + 1].1, off r (posAt L[m + 1].1), iAt L[m + 1].1) := by
            simp [g, List.getElem?_eq_getElem hm1]
          rw [hAt L[m].2 ht2_lt] at hsim
          rcases hsim with ⟨hfb_eq, hbv_ne⟩
          rw [replayFold_succ, hprev, hgm]
          by_cases hk : K L[m].1 = k
          · subst hk
            dsimp only
            rw [if_pos rfl, hoff_val, hfb_eq, hgm1]
            dsimp only
            have ho'_eq : posAt L[m].2 + (r.val : ℤ) - K L[m].1 * (B : ℤ) =
                ((off r (posAt L[m + 1].1)).val : ℤ) + (K L[m + 1].1 - K L[m].1) * (B : ℤ) := by
              rw [hadj_m]
              have hval' : ((off r (posAt L[m + 1].1)).val : ℤ) = (posAt L[m + 1].1 + r.val) % (B : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg _ hBpos.ne')
              rw [hval']
              have hdm : K L[m + 1].1 * (B : ℤ) + (posAt L[m + 1].1 + r.val) % (B : ℤ) =
                  posAt L[m + 1].1 + r.val := by
                dsimp only [K, blk]; rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
              linarith
            rw [hadj_m, if_pos (by simp [ho'_eq, ← hadj_m])]
          · dsimp only
            rw [if_neg hk, ← hadj_m, hbv_ne k (Ne.symm hk)]
        · rw [dif_neg hm1]
          have hm_last : m = L.length - 1 := by omega
          have ht2_eq : L[m].2 = t₀ := by
            have heq : L[m] = L[L.length - 1]'(by omega) := by congr 1
            rw [heq, hL_last (by omega), ht0_eq]
          rw [ht2_eq, ht₀_spec] at hsim
          have hnone : g[m + 1]? = none := List.getElem?_eq_none (by omega)
          rw [replayFold_succ, hprev, hgm]
          by_cases hk : K L[m].1 = k
          · subst hk
            dsimp only
            rw [if_pos rfl, hoff_val, ht2_eq, hsim, hnone]
            rfl
          · dsimp only
            rw [if_neg hk]
            rfl
    intro k
    have hfinal := hinv L.length le_rfl k
    rw [dif_neg (lt_irrefl _), ← hg_len] at hfinal
    exact hfinal

end GlobalTM2

section CircuitBuilder

private abbrev Gates := List (ℕ × ℕ)

private def stepGate (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w.getD p.1 false && w.getD p.2 false)]

private def runGates (init : List Bool) (g : Gates) : List Bool :=
  g.foldl stepGate init

private lemma runGates_length (init : List Bool) (g : Gates) :
    (runGates init g).length = init.length + g.length := by
  induction g generalizing init with
  | nil => simp [runGates]
  | cons p g ih =>
    have hstep : runGates init (p :: g) = runGates (stepGate init p) g := rfl
    rw [hstep, ih]
    simp only [stepGate, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma runGates_append (init : List Bool) (g₁ g₂ : Gates) :
    runGates init (g₁ ++ g₂) = runGates (runGates init g₁) g₂ :=
  List.foldl_append

private lemma runGates_getD_prefix (init : List Bool) (g : Gates) {idx : ℕ}
    (h : idx < init.length) :
    (runGates init g).getD idx false = init.getD idx false := by
  induction g generalizing init with
  | nil => rfl
  | cons p g ih =>
    have hlt : idx < (stepGate init p).length := by
      simp only [stepGate, List.length_append, List.length_singleton]; omega
    have hstep : runGates init (p :: g) = runGates (stepGate init p) g := rfl
    rw [hstep, ih (stepGate init p) hlt]
    simp only [stepGate, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma runGates_snoc_last (init : List Bool) (g : Gates) (a b : ℕ) :
    (runGates init (g ++ [(a, b)])).getD (init.length + g.length) false =
      !((runGates init g).getD a false && (runGates init g).getD b false) := by
  rw [runGates_append]
  simp only [runGates, List.foldl_cons, List.foldl_nil, stepGate]
  have hlen : (g.foldl stepGate init).length = init.length + g.length := runGates_length init g
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hlen]

private def evalWire (tt : List Bool) (g : Gates) (idx : ℕ) : Bool :=
  (runGates (false :: true :: tt) g).getD idx false

private lemma evalWire_prefix {N : ℕ} {g₁ g₂ : Gates} (hpre : g₁ <+: g₂) {idx : ℕ}
    (hlt : idx < N + 2 + g₁.length) (tt : {tt : List Bool // tt.length = N}) :
    evalWire tt.1 g₂ idx = evalWire tt.1 g₁ idx := by
  obtain ⟨extra, rfl⟩ := hpre
  unfold evalWire
  rw [runGates_append]
  apply runGates_getD_prefix
  rw [runGates_length]
  simp only [List.length_cons, tt.2]
  omega

private lemma evalWire_zero (tt : List Bool) (g : Gates) : evalWire tt g 0 = false := by
  unfold evalWire
  rw [runGates_getD_prefix _ _ (by simp)]
  rfl

private lemma evalWire_one (tt : List Bool) (g : Gates) : evalWire tt g 1 = true := by
  unfold evalWire
  rw [runGates_getD_prefix _ _ (by simp)]
  rfl

private lemma evalWire_input {N : ℕ} (tt : {tt : List Bool // tt.length = N}) (g : Gates)
    (k : Fin N) : evalWire tt.1 g (k.val + 2) = tt.1[k.val]'(by omega) := by
  unfold evalWire
  rw [runGates_getD_prefix _ _ (by simp [tt.2])]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k.val < tt.1.length by omega)]

private lemma mk_nand {N : ℕ} (g : Gates) {a b : ℕ} (_ha : a < N + 2 + g.length)
    (_hb : b < N + 2 + g.length) :
    ∃ g' w, g <+: g' ∧ g'.length = g.length + 1 ∧ w < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' w = !(evalWire tt.1 g a && evalWire tt.1 g b) := by
  refine ⟨g ++ [(a, b)], N + 2 + g.length, List.prefix_append g _, by simp, by simp, ?_⟩
  intro tt
  unfold evalWire
  have hlen : (false :: true :: tt.1).length = N + 2 := by simp [tt.2]
  rw [← hlen]
  exact runGates_snoc_last (false :: true :: tt.1) g a b

private lemma mk_not {N : ℕ} (g : Gates) {a : ℕ} (ha : a < N + 2 + g.length) :
    ∃ g' w, g <+: g' ∧ g'.length = g.length + 1 ∧ w < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' w = !(evalWire tt.1 g a) := by
  obtain ⟨g', w, hpre, hlen, hw, hev⟩ := mk_nand g ha ha
  exact ⟨g', w, hpre, hlen, hw, fun tt => by rw [hev tt, Bool.and_self]⟩

private lemma mk_and {N : ℕ} (g : Gates) {a b : ℕ} (ha : a < N + 2 + g.length)
    (hb : b < N + 2 + g.length) :
    ∃ g' w, g <+: g' ∧ g'.length = g.length + 2 ∧ w < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' w = (evalWire tt.1 g a && evalWire tt.1 g b) := by
  obtain ⟨g1, w1, hp1, hl1, hw1, he1⟩ := mk_nand g ha hb
  obtain ⟨g2, w2, hp2, hl2, hw2, he2⟩ := mk_not g1 hw1
  refine ⟨g2, w2, hp1.trans hp2, by omega, hw2, fun tt => ?_⟩
  rw [he2 tt, he1 tt, Bool.not_not]

private lemma mk_or {N : ℕ} (g : Gates) {a b : ℕ} (ha : a < N + 2 + g.length)
    (hb : b < N + 2 + g.length) :
    ∃ g' w, g <+: g' ∧ g'.length = g.length + 3 ∧ w < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' w = (evalWire tt.1 g a || evalWire tt.1 g b) := by
  obtain ⟨g1, na, hp1, hl1, hna, he1⟩ := mk_not g ha
  have hb1 : b < N + 2 + g1.length := by omega
  obtain ⟨g2, nb, hp2, hl2, hnb, he2⟩ := mk_not g1 hb1
  have hna2 : na < N + 2 + g2.length := by omega
  obtain ⟨g3, w, hp3, hl3, hw, he3⟩ := mk_nand g2 hna2 hnb
  refine ⟨g3, w, (hp1.trans hp2).trans hp3, by omega, hw, fun tt => ?_⟩
  rw [he3 tt, evalWire_prefix hp2 hna tt, he1 tt, he2 tt, evalWire_prefix hp1 hb tt]
  cases evalWire tt.1 g a <;> cases evalWire tt.1 g b <;> rfl

private lemma mk_mux {N : ℕ} (g : Gates) {sel a b : ℕ} (hs : sel < N + 2 + g.length)
    (ha : a < N + 2 + g.length) (hb : b < N + 2 + g.length) :
    ∃ g' w, g <+: g' ∧ g'.length = g.length + 4 ∧ w < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' w = if evalWire tt.1 g sel then evalWire tt.1 g a else evalWire tt.1 g b := by
  obtain ⟨g1, n1, hp1, hl1, hn1, he1⟩ := mk_nand g hs ha
  obtain ⟨g2, ns, hp2, hl2, hns, he2⟩ := mk_not g1 (by omega : sel < N + 2 + g1.length)
  obtain ⟨g3, n2, hp3, hl3, hn2, he3⟩ := mk_nand g2 hns (by omega : b < N + 2 + g2.length)
  obtain ⟨g4, w, hp4, hl4, hw, he4⟩ := mk_nand g3 (by omega : n1 < N + 2 + g3.length) hn2
  refine ⟨g4, w, ((hp1.trans hp2).trans hp3).trans hp4, by omega, hw, fun tt => ?_⟩
  rw [he4 tt, evalWire_prefix (hp2.trans hp3) hn1 tt, he1 tt, he3 tt, he2 tt,
    evalWire_prefix hp1 hs tt, evalWire_prefix (hp1.trans hp2) hb tt]
  cases evalWire tt.1 g sel <;> cases evalWire tt.1 g a <;> cases evalWire tt.1 g b <;> rfl

private lemma mk_or_list {N : ℕ} (g : Gates) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < N + 2 + g.length) :
    ∃ g' out, g <+: g' ∧ g'.length ≤ g.length + 3 * ws.length ∧ out < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' out = ws.any (fun w => evalWire tt.1 g w) := by
  induction ws generalizing g with
  | nil =>
    exact ⟨g, 0, List.prefix_refl g, by simp, by omega, fun tt => by simp [evalWire_zero]⟩
  | cons a rest ih =>
    have ha : a < N + 2 + g.length := hws a (by simp)
    obtain ⟨g1, out1, hp1, hl1, ho1, he1⟩ := ih g (fun w hw => hws w (by simp [hw]))
    have ha1 : a < N + 2 + g1.length := by
      have := hp1.length_le; omega
    obtain ⟨g2, out2, hp2, hl2, ho2, he2⟩ := mk_or g1 ha1 ho1
    refine ⟨g2, out2, hp1.trans hp2, by simp only [List.length_cons]; omega, ho2, fun tt => ?_⟩
    rw [he2 tt, evalWire_prefix hp1 ha tt, he1 tt]
    rfl

private lemma build_fin_wires {N m K : ℕ} (g : Gates)
    (spec : Fin m → ({tt : List Bool // tt.length = N} → Bool))
    (hstep : ∀ (i : Fin m) (g0 : Gates), g <+: g0 →
      ∃ g1 w, g0 <+: g1 ∧ g1.length ≤ g0.length + K ∧
        w < N + 2 + g1.length ∧
        ∀ tt : {tt : List Bool // tt.length = N}, evalWire tt.1 g1 w = spec i tt) :
    ∃ (g' : Gates) (ws : Fin m → ℕ),
      g <+: g' ∧ g'.length ≤ g.length + m * K ∧
      (∀ i, ws i < N + 2 + g'.length) ∧
      ∀ (tt : {tt : List Bool // tt.length = N}) (i : Fin m),
        evalWire tt.1 g' (ws i) = spec i tt := by
  induction m with
  | zero =>
    exact ⟨g, fun i => i.elim0, List.prefix_refl g, by simp, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨g1, ws1, hp1, hl1, hws1, hev1⟩ := ih (fun i => spec i.castSucc)
      (fun i g0 hg0 => hstep i.castSucc g0 hg0)
    obtain ⟨g2, wlast, hp2, hl2, hwlast, hevlast⟩ := hstep (Fin.last m) g1 hp1
    refine ⟨g2, Fin.lastCases wlast ws1, hp1.trans hp2, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hwlast
      · intro j
        have := hp2.length_le
        have := hws1 j
        simp only [Fin.lastCases_castSucc]
        omega
    · intro tt i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hevlast tt
      · intro j
        simp only [Fin.lastCases_castSucc]
        rw [evalWire_prefix hp2 (hws1 j) tt, hev1 tt j]

private lemma mk_or_fin {N m : ℕ} (g : Gates) (ws : Fin m → ℕ)
    (hws : ∀ i, ws i < N + 2 + g.length) :
    ∃ g' out, g <+: g' ∧ g'.length ≤ g.length + 3 * m ∧ out < N + 2 + g'.length ∧
      ∀ tt : {tt : List Bool // tt.length = N},
        evalWire tt.1 g' out = decide (∃ i : Fin m, evalWire tt.1 g (ws i) = true) := by
  let L : List ℕ := List.ofFn ws
  have hL : ∀ w ∈ L, w < N + 2 + g.length := by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    exact hws i
  obtain ⟨g', out, hp, hl, ho, hev⟩ := mk_or_list g L hL
  refine ⟨g', out, hp, by simpa [L] using hl, ho, fun tt => ?_⟩
  rw [hev tt]
  apply Bool.eq_iff_iff.mpr
  simp only [L, List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨ws i, ⟨i, rfl⟩, hi⟩

end CircuitBuilder

section TMSimulation

variable {Q A : ℕ} (hQ : 0 < Q) (hA : 0 < A)
  (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))

private def optCode (ob : Option Bool) : Fin 3 :=
  match ob with
  | none => 0
  | some false => 1
  | some true => 2

private def codeOpt (c : Fin 3) : Option Bool :=
  match c.val with
  | 0 => none
  | 1 => some false
  | _ => some true

private lemma codeOpt_optCode (ob : Option Bool) : codeOpt (optCode ob) = ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> rfl

private lemma optCode_codeOpt (c : Fin 3) : optCode (codeOpt c) = c := by
  fin_cases c <;> rfl

private lemma fGlobal_pos_bound (tt : List Bool) (t : ℕ) :
    match (fGlobal δ tt)^[t] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
    | .inl _ => True
    | .inr (_, _, _, pos) => |pos| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases h : (fGlobal δ tt)^[t] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
    | inl b => simp [fGlobal]
    | inr x =>
      rcases x with ⟨st, i, tape, pos⟩
      rw [h] at ih
      simp only [fGlobal]
      cases hδ : δ st tt[i]? (tape pos) with
      | inl b => trivial
      | inr nxt =>
        rcases nxt with ⟨_, _, _, d⟩
        dsimp only
        dsimp only at ih
        have hd := d.isLt
        rw [abs_le] at ih ⊢
        omega

private def stepCost (N T Q A : ℕ) : ℕ :=
  11 * N + A * (5 * (2 * T + 1) + 4) + 1 + (Q * 3 * A) * 8 +
    (18 * (Q * 3 * A) + 6) + Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A)) +
    (N + 1) * 10 + (2 * T + 1) * 18 + (2 * T + 1) * A * 6

private lemma exists_tm_step_circuit (N T : ℕ) (hN : 0 < N) :
    ∀ t ≤ T,
      ∃ (g : Gates)
        (wHalt wRej : ℕ)
        (wSt : Fin Q → ℕ)
        (wI : Fin (N + 1) → ℕ)
        (wPos : Fin (2 * T + 1) → ℕ)
        (wTape : Fin (2 * T + 1) → Fin A → ℕ),
        g.length ≤ t * stepCost N T Q A ∧
        wHalt < N + 2 + g.length ∧ wRej < N + 2 + g.length ∧
        (∀ q, wSt q < N + 2 + g.length) ∧
        (∀ k, wI k < N + 2 + g.length) ∧
        (∀ p, wPos p < N + 2 + g.length) ∧
        (∀ p s, wTape p s < N + 2 + g.length) ∧
        ∀ tt : {tt : List Bool // tt.length = N},
          match (fGlobal δ tt.1)^[t] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
          | .inl b =>
            evalWire tt.1 g wHalt = true ∧ evalWire tt.1 g wRej = !b
          | .inr (st, i, tape, pos) =>
            evalWire tt.1 g wHalt = false ∧ evalWire tt.1 g wRej = false ∧
            (∀ q, evalWire tt.1 g (wSt q) = decide (q = st)) ∧
            (∀ k : Fin (N + 1), evalWire tt.1 g (wI k) = decide (k.val = min i N)) ∧
            (∀ p : Fin (2 * T + 1), evalWire tt.1 g (wPos p) = decide ((p.val : ℤ) = pos + T)) ∧
            (∀ (p : Fin (2 * T + 1)) (s : Fin A),
              evalWire tt.1 g (wTape p s) = decide (tape ((p.val : ℤ) - T) = s)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], 0, 0,
      fun q => if q = ⟨0, hQ⟩ then 1 else 0,
      fun k => if k.val = 0 then 1 else 0,
      fun p => if p.val = T then 1 else 0,
      fun _ s => if s = ⟨0, hA⟩ then 1 else 0,
      by simp, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; dsimp only; split_ifs <;> omega
    · intro k; dsimp only; split_ifs <;> omega
    · intro p; dsimp only; split_ifs <;> omega
    · intro p s; dsimp only; split_ifs <;> omega
    · intro tt
      simp only [Function.iterate_zero, id_eq]
      refine ⟨evalWire_zero _ _, evalWire_zero _ _, ?_, ?_, ?_, ?_⟩
      · intro q; split_ifs with h <;> simp [h, evalWire_one, evalWire_zero]
      · intro k; split_ifs with h <;> simp [h, evalWire_one, evalWire_zero]
      · intro p
        split_ifs with h
        · rw [evalWire_one]; simp [h]
        · rw [evalWire_zero]; simp [h]
      · intro p s
        split_ifs with h
        · rw [evalWire_one]; simp [h]
        · rw [evalWire_zero]; simp [Ne.symm h]
  | succ t ih =>
    intro ht
    obtain ⟨g0, wHalt, wRej, wSt, wI, wPos, wTape, hg0_len,
      hH0, hR0, hSt0, hI0, hP0, hT0, hinv0⟩ := ih (by omega)
    -- Helper: lift wire bounds across prefix extensions
    -- Layer 1: compute wInOpt : Fin 3 -> N (0: none, 1: some false, 2: some true)
    -- wInOpt 0 = wI ⟨N, _⟩
    -- wInOpt 2 = OR_{k : Fin N} (wI ⟨k, _⟩ && (k + 2))
    -- wInOpt 1 = OR_{k : Fin N} (wI ⟨k, _⟩ && !(k + 2))
    obtain ⟨g1a, wHitTrue, hp1a, hl1a, hHitT, hevHitT⟩ :=
      build_fin_wires (N := N) (m := N) (K := 2) g0
        (fun k tt => evalWire tt.1 g0 (wI ⟨k.val, by omega⟩) && tt.1[k.val]'(by omega))
        (fun k gx hgx => by
          have h1 : wI ⟨k.val, by omega⟩ < N + 2 + gx.length := by
            have := hgx.length_le; have := hI0 ⟨k.val, by omega⟩; omega
          have h2 : k.val + 2 < N + 2 + gx.length := by omega
          obtain ⟨g', w, hp, hl, hw, hev⟩ := mk_and gx h1 h2
          exact ⟨g', w, hp, by omega, hw, fun tt => by
            rw [hev tt, evalWire_prefix hgx (hI0 ⟨k.val, by omega⟩) tt, evalWire_input tt gx k]⟩)
    obtain ⟨g1b, wInTrue, hp1b, hl1b, hInT, hevInT⟩ := mk_or_fin g1a wHitTrue hHitT
    obtain ⟨g1c, wHitFalse, hp1c, hl1c, hHitF, hevHitF⟩ :=
      build_fin_wires (N := N) (m := N) (K := 3) g1b
        (fun k tt => evalWire tt.1 g0 (wI ⟨k.val, by omega⟩) && !(tt.1[k.val]'(by omega)))
        (fun k gx hgx => by
          have hpre0 : g0 <+: gx := (hp1a.trans hp1b).trans hgx
          obtain ⟨gx1, nval, hpx1, hlx1, hnval, hevx1⟩ :=
            mk_not (N := N) gx (a := k.val + 2) (by omega)
          obtain ⟨gx2, w, hpx2, hlx2, hw, hevx2⟩ :=
            mk_and (N := N) gx1 (a := wI ⟨k.val, by omega⟩) (b := nval)
              (by have := (hpre0.trans hpx1).length_le; have := hI0 ⟨k.val, by omega⟩; omega) hnval
          exact ⟨gx2, w, hpx1.trans hpx2, by omega, hw, fun tt => by
            rw [hevx2 tt, evalWire_prefix (hpre0.trans hpx1) (hI0 ⟨k.val, by omega⟩) tt,
              hevx1 tt, evalWire_input tt gx k]⟩)
    obtain ⟨g1, wInFalse, hp1d, hl1d, hInF, hevInF⟩ := mk_or_fin g1c wHitFalse hHitF
    have hp01 : g0 <+: g1 := ((hp1a.trans hp1b).trans hp1c).trans hp1d
    have hl01 : g1.length ≤ g0.length + 11 * N := by omega
    let wInOpt : Fin 3 → ℕ := fun c =>
      match c.val with
      | 0 => wI ⟨N, by omega⟩
      | 1 => wInFalse
      | _ => wInTrue
    have hInOpt_lt : ∀ c : Fin 3, wInOpt c < N + 2 + g1.length := by
      intro c
      fin_cases c
      · change wI ⟨N, by omega⟩ < N + 2 + g1.length
        have := hp01.length_le; have := hI0 ⟨N, by omega⟩; omega
      · exact hInF
      · change wInTrue < N + 2 + g1.length
        have := (hp1c.trans hp1d).length_le; omega
    -- Layer 2: wCurSym : Fin A -> N
    obtain ⟨g2, wCurSym, hp12, hl12, hCurSym_lt, hevCurSym⟩ :=
      build_fin_wires (N := N) (m := A) (K := 5 * (2 * T + 1) + 4) g1
        (fun s tt => decide (∃ p : Fin (2 * T + 1),
          evalWire tt.1 g0 (wPos p) = true ∧ evalWire tt.1 g0 (wTape p s) = true))
        (fun s gx hgx => by
          have hpre0 : g0 <+: gx := hp01.trans hgx
          obtain ⟨gx1, ws, hpx1, hlx1, hws, hevx1⟩ :=
            build_fin_wires (N := N) (m := 2 * T + 1) (K := 2) gx
              (fun p tt => evalWire tt.1 g0 (wPos p) && evalWire tt.1 g0 (wTape p s))
              (fun p gy hgy => by
                have hpy0 : g0 <+: gy := hpre0.trans hgy
                have h1 : wPos p < N + 2 + gy.length := by
                  have := hpy0.length_le; have := hP0 p; omega
                have h2 : wTape p s < N + 2 + gy.length := by
                  have := hpy0.length_le; have := hT0 p s; omega
                obtain ⟨gz, w, hpz, hlz, hw, hevz⟩ := mk_and gy h1 h2
                exact ⟨gz, w, hpz, by omega, hw, fun tt => by
                  rw [hevz tt, evalWire_prefix hpy0 (hP0 p) tt, evalWire_prefix hpy0 (hT0 p s) tt]⟩)
          obtain ⟨gx2, out, hpx2, hlx2, hout, hevx2⟩ := mk_or_fin gx1 ws hws
          refine ⟨gx2, out, hpx1.trans hpx2, by omega, hout, fun tt => ?_⟩
          rw [hevx2 tt]
          congr 1
          simp only [propext_iff]
          constructor
          · rintro ⟨p, hp⟩
            rw [hevx1 tt p, Bool.and_eq_true] at hp
            exact ⟨p, hp⟩
          · rintro ⟨p, hp⟩
            exact ⟨p, by rw [hevx1 tt p, Bool.and_eq_true]; exact hp⟩)
    have hp02 : g0 <+: g2 := hp01.trans hp12
    -- Layer 3: wFire for all (q, c, s) indexed by Fin (Q * 3 * A)
    let eQCA : Fin Q × Fin 3 × Fin A ≃ Fin (Q * 3 * A) :=
      (Equiv.prodAssoc (Fin Q) (Fin 3) (Fin A)).symm.trans
        (((finProdFinEquiv (m := Q) (n := 3)).prodCongr (Equiv.refl (Fin A))).trans
          (finProdFinEquiv (m := Q * 3) (n := A)))
    obtain ⟨g3a, wNotHalt, hp23a, hl23a, hNH, hevNH⟩ :=
      mk_not g2 (by have := hp02.length_le; omega : wHalt < N + 2 + g2.length)
    have hp03a : g0 <+: g3a := hp02.trans hp23a
    obtain ⟨g3, wFire, hp3a3, hl3a3, hFire_lt, hevFire⟩ :=
      build_fin_wires (N := N) (m := Q * 3 * A) (K := 8) g3a
        (fun idx tt =>
          let (q, c, s) := eQCA.symm idx
          !(evalWire tt.1 g0 wHalt) && evalWire tt.1 g0 (wSt q) &&
            evalWire tt.1 g1 (wInOpt c) && evalWire tt.1 g2 (wCurSym s))
        (fun idx gx hgx => by
          rcases hqcs : eQCA.symm idx with ⟨q, c, s⟩
          have hpre0 : g0 <+: gx := hp03a.trans hgx
          have hpre1 : g1 <+: gx := (hp12.trans (hp23a.trans hgx))
          have hpre2 : g2 <+: gx := hp23a.trans hgx
          obtain ⟨gx1, w1, hpx1, hlx1, hw1, hevx1⟩ := mk_and (N := N) gx (a := wNotHalt) (b := wSt q)
            (by have := hgx.length_le; omega)
            (by have := hpre0.length_le; have := hSt0 q; omega)
          obtain ⟨gx2, w2, hpx2, hlx2, hw2, hevx2⟩ := mk_and (N := N) gx1 (a := w1) (b := wInOpt c) hw1
            (by have := (hpre1.trans hpx1).length_le; have := hInOpt_lt c; omega)
          obtain ⟨gx3, w3, hpx3, hlx3, hw3, hevx3⟩ := mk_and (N := N) gx2 (a := w2) (b := wCurSym s) hw2
            (by have := (hpre2.trans (hpx1.trans hpx2)).length_le; have := hCurSym_lt s; omega)
          refine ⟨gx3, w3, (hpx1.trans hpx2).trans hpx3, by omega, hw3, fun tt => ?_⟩
          dsimp only
          rw [hevx3 tt, hevx2 tt, hevx1 tt,
            evalWire_prefix hgx hNH tt, hevNH tt, evalWire_prefix hp02 hH0 tt,
            evalWire_prefix hpre0 (hSt0 q) tt,
            evalWire_prefix (hpre1.trans hpx1) (hInOpt_lt c) tt,
            evalWire_prefix (hpre2.trans (hpx1.trans hpx2)) (hCurSym_lt s) tt])
    have hp03 : g0 <+: g3 := hp03a.trans hp3a3
    -- Helper: OR of wFire filtered by predicate P on Fin Q × Fin 3 × Fin A
    have mk_fire_or : ∀ (gx : Gates) (hgx : g3 <+: gx)
        (P : Fin Q × Fin 3 × Fin A → Bool),
        ∃ gy out, gx <+: gy ∧ gy.length ≤ gx.length + 3 * (Q * 3 * A) ∧
          out < N + 2 + gy.length ∧
          ∀ tt : {tt : List Bool // tt.length = N},
            evalWire tt.1 gy out =
              decide (∃ q c s, P (q, c, s) = true ∧ evalWire tt.1 g3 (wFire (eQCA (q, c, s))) = true) := by
      intro gx hgx P
      let L : List ℕ := ((List.finRange (Q * 3 * A)).filter (fun idx => P (eQCA.symm idx))).map wFire
      have hL_len : L.length ≤ Q * 3 * A := by
        calc L.length = ((List.finRange (Q * 3 * A)).filter (fun idx => P (eQCA.symm idx))).length := List.length_map _
          _ ≤ (List.finRange (Q * 3 * A)).length := List.length_filter_le _ _
          _ = Q * 3 * A := List.length_finRange
      have hL_lt : ∀ w ∈ L, w < N + 2 + gx.length := by
        intro w hw
        simp only [L, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hw
        rcases hw with ⟨idx, _, rfl⟩
        have := hgx.length_le; have := hFire_lt idx; omega
      obtain ⟨gy, out, hp, hl, ho, hev⟩ := mk_or_list gx L hL_lt
      refine ⟨gy, out, hp, by omega, ho, fun tt => ?_⟩
      rw [hev tt]
      apply Bool.eq_iff_iff.mpr
      simp only [L, List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨idx, hP, rfl⟩, he⟩
        rcases hqcs : eQCA.symm idx with ⟨q, c, s⟩
        rw [hqcs] at hP
        have hidx : eQCA (q, c, s) = idx := by rw [← hqcs, Equiv.apply_symm_apply]
        refine ⟨q, c, s, hP, ?_⟩
        rw [hidx, ← evalWire_prefix hgx (hFire_lt idx) tt]
        exact he
      · rintro ⟨q, c, s, hP, he⟩
        refine ⟨wFire (eQCA (q, c, s)), ⟨eQCA (q, c, s), by simpa using hP, rfl⟩, ?_⟩
        rw [evalWire_prefix hgx (hFire_lt _) tt]
        exact he
    -- Compute scalar signals from wFire
    let isHaltP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inl _ => true | .inr _ => false
    let isRejP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inl false => true | _ => false
    let isActP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inr _ => true | .inl _ => false
    let isAdvP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inr (_, true, _, _) => true | _ => false
    let isLeftP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inr (_, _, _, d) => decide (d.val = 0) | _ => false
    let isRightP : Fin Q × Fin 3 × Fin A → Bool := fun (q, c, s) =>
      match δ q (codeOpt c) s with | .inr (_, _, _, d) => decide (d.val = 2) | _ => false
    obtain ⟨g4a, wHaltFire, hp34a, hl34a, hHF, hevHF⟩ := mk_fire_or g3 (List.prefix_refl _) isHaltP
    obtain ⟨g4b, wNewHalt, hp4ab, hl4ab, hNHalt, hevNHalt⟩ :=
      mk_or g4a (a := wHalt) (b := wHaltFire) (by have := (hp03.trans hp34a).length_le; omega) hHF
    obtain ⟨g4c, wRejFire, hp4bc, hl4bc, hRF, hevRF⟩ := mk_fire_or g4b (hp34a.trans hp4ab) isRejP
    obtain ⟨g4d, wNewRej, hp4cd, hl4cd, hNRej, hevNRej⟩ :=
      mk_or g4c (a := wRej) (b := wRejFire) (by have := ((hp03.trans hp34a).trans (hp4ab.trans hp4bc)).length_le; omega) hRF
    have hp34d : g3 <+: g4d := ((hp34a.trans hp4ab).trans hp4bc).trans hp4cd
    obtain ⟨g4e, wAct, hp4de, hl4de, hAct, hevAct⟩ := mk_fire_or g4d hp34d isActP
    obtain ⟨g4f, wAdv, hp4ef, hl4ef, hAdv, hevAdv⟩ := mk_fire_or g4e (hp34d.trans hp4de) isAdvP
    obtain ⟨g4g, wLeft, hp4fg, hl4fg, hLeft, hevLeft⟩ := mk_fire_or g4f ((hp34d.trans hp4de).trans hp4ef) isLeftP
    obtain ⟨g4, wRight, hp4gh, hl4gh, hRight, hevRight⟩ :=
      mk_fire_or g4g (((hp34d.trans hp4de).trans hp4ef).trans hp4fg) isRightP
    have hp34 : g3 <+: g4 := (((hp34d.trans hp4de).trans hp4ef).trans hp4fg).trans hp4gh
    have hp04 : g0 <+: g4 := hp03.trans hp34
    -- Layer 4: wNewSt : Fin Q -> N
    obtain ⟨g5, wNewSt, hp45, hl45, hNSt_lt, hevNSt⟩ :=
      build_fin_wires (N := N) (m := Q) (K := 3 * (Q * 3 * A) + 4) g4
        (fun q' tt =>
          if evalWire tt.1 g0 wHalt then evalWire tt.1 g0 (wSt q')
          else decide (∃ q c s,
            (match δ q (codeOpt c) s with | .inr (q1, _, _, _) => decide (q1 = q') | _ => false) = true ∧
            evalWire tt.1 g3 (wFire (eQCA (q, c, s))) = true))
        (fun q' gx hgx => by
          obtain ⟨gx1, wq, hpx1, hlx1, hwq, hevx1⟩ := mk_fire_or gx (hp34.trans hgx)
            (fun (q, c, s) => match δ q (codeOpt c) s with | .inr (q1, _, _, _) => decide (q1 = q') | _ => false)
          have hpre0 : g0 <+: gx1 := (hp04.trans hgx).trans hpx1
          obtain ⟨gx2, w, hpx2, hlx2, hw, hevx2⟩ := mk_mux gx1 (sel := wHalt) (a := wSt q') (b := wq)
            (by have := hpre0.length_le; omega)
            (by have := hpre0.length_le; have := hSt0 q'; omega)
            hwq
          refine ⟨gx2, w, hpx1.trans hpx2, by omega, hw, fun tt => ?_⟩
          rw [hevx2 tt, evalWire_prefix hpre0 hH0 tt, evalWire_prefix hpre0 (hSt0 q') tt, hevx1 tt])
    have hp35 : g3 <+: g5 := hp34.trans hp45
    have hp05 : g0 <+: g5 := hp04.trans hp45
    -- Layer 5: wWriteSym : Fin A -> N
    obtain ⟨g6, wWriteSym, hp56, hl56, hWS_lt, hevWS⟩ :=
      build_fin_wires (N := N) (m := A) (K := 3 * (Q * 3 * A)) g5
        (fun s' tt => decide (∃ q c s,
          (match δ q (codeOpt c) s with | .inr (_, _, s1, _) => decide (s1 = s') | _ => false) = true ∧
          evalWire tt.1 g3 (wFire (eQCA (q, c, s))) = true))
        (fun s' gx hgx => mk_fire_or gx (hp35.trans hgx)
          (fun (q, c, s) => match δ q (codeOpt c) s with | .inr (_, _, s1, _) => decide (s1 = s') | _ => false))
    have hp06 : g0 <+: g6 := hp05.trans hp56
    -- Layer 6: wNewI : Fin (N + 1) -> N
    have hp4f6 : g4f <+: g6 := (hp4fg.trans hp4gh).trans (hp45.trans hp56)
    obtain ⟨g7, wNewI, hp67, hl67, hNI_lt, hevNI⟩ :=
      build_fin_wires (N := N) (m := N + 1) (K := 10) g6
        (fun k tt =>
          if k.val = 0 then !(evalWire tt.1 g4f wAdv) && evalWire tt.1 g0 (wI ⟨0, by omega⟩)
          else if hk : k.val < N then
            if evalWire tt.1 g4f wAdv then evalWire tt.1 g0 (wI ⟨k.val - 1, by omega⟩)
            else evalWire tt.1 g0 (wI k)
          else
            evalWire tt.1 g0 (wI ⟨N, by omega⟩) ||
              (evalWire tt.1 g4f wAdv && evalWire tt.1 g0 (wI ⟨N - 1, by omega⟩)))
        (fun k gx hgx => by
          have hpre0 : g0 <+: gx := hp06.trans hgx
          have hpre4f : g4f <+: gx := hp4f6.trans hgx
          by_cases hk0 : k.val = 0
          · obtain ⟨gx1, nadv, hpx1, hlx1, hnadv, hevx1⟩ :=
              mk_not (N := N) gx (a := wAdv) (by have := hpre4f.length_le; omega)
            obtain ⟨gx2, w, hpx2, hlx2, hw, hevx2⟩ :=
              mk_and (N := N) gx1 (a := nadv) (b := wI ⟨0, by omega⟩) hnadv
                (by have := (hpre0.trans hpx1).length_le; have := hI0 ⟨0, by omega⟩; omega)
            refine ⟨gx2, w, hpx1.trans hpx2, by omega, hw, fun tt => ?_⟩
            rw [if_pos hk0, hevx2 tt, hevx1 tt, evalWire_prefix hpre4f hAdv tt,
              evalWire_prefix (hpre0.trans hpx1) (hI0 ⟨0, by omega⟩) tt]
          · by_cases hkn : k.val < N
            · obtain ⟨gx1, w, hpx1, hlx1, hw, hevx1⟩ :=
                mk_mux (N := N) gx (sel := wAdv) (a := wI ⟨k.val - 1, by omega⟩) (b := wI k)
                  (by have := hpre4f.length_le; omega)
                  (by have := hpre0.length_le; have := hI0 ⟨k.val - 1, by omega⟩; omega)
                  (by have := hpre0.length_le; have := hI0 k; omega)
              refine ⟨gx1, w, hpx1, by omega, hw, fun tt => ?_⟩
              rw [if_neg hk0, dif_pos hkn, hevx1 tt, evalWire_prefix hpre4f hAdv tt,
                evalWire_prefix hpre0 (hI0 ⟨k.val - 1, by omega⟩) tt, evalWire_prefix hpre0 (hI0 k) tt]
            · obtain ⟨gx1, w1, hpx1, hlx1, hw1, hevx1⟩ :=
                mk_and (N := N) gx (a := wAdv) (b := wI ⟨N - 1, by omega⟩)
                  (by have := hpre4f.length_le; omega)
                  (by have := hpre0.length_le; have := hI0 ⟨N - 1, by omega⟩; omega)
              obtain ⟨gx2, w2, hpx2, hlx2, hw2, hevx2⟩ :=
                mk_or (N := N) gx1 (a := wI ⟨N, by omega⟩) (b := w1)
                  (by have := (hpre0.trans hpx1).length_le; have := hI0 ⟨N, by omega⟩; omega) hw1
              refine ⟨gx2, w2, hpx1.trans hpx2, by omega, hw2, fun tt => ?_⟩
              rw [if_neg hk0, dif_neg hkn, hevx2 tt, evalWire_prefix (hpre0.trans hpx1) (hI0 ⟨N, by omega⟩) tt,
                hevx1 tt, evalWire_prefix hpre4f hAdv tt, evalWire_prefix hpre0 (hI0 ⟨N - 1, by omega⟩) tt])
    have hp07 : g0 <+: g7 := hp06.trans hp67
    -- Layer 7: wNewPos : Fin (2 * T + 1) -> N
    have hp4g7 : g4g <+: g7 := (hp4gh.trans (hp45.trans (hp56.trans hp67)))
    have hp47 : g4 <+: g7 := hp45.trans (hp56.trans hp67)
    obtain ⟨g8, wNewPos, hp78, hl78, hNP_lt, hevNP⟩ :=
      build_fin_wires (N := N) (m := 2 * T + 1) (K := 18) g7
        (fun p tt =>
          let fromRight := if h : p.val + 1 < 2 * T + 1 then
            evalWire tt.1 g4g wLeft && evalWire tt.1 g0 (wPos ⟨p.val + 1, h⟩) else false
          let fromStay := (!(evalWire tt.1 g4g wLeft) && !(evalWire tt.1 g4 wRight)) &&
            evalWire tt.1 g0 (wPos p)
          let fromLeft := if h : 0 < p.val then
            evalWire tt.1 g4 wRight && evalWire tt.1 g0 (wPos ⟨p.val - 1, by omega⟩) else false
          (fromRight || fromStay) || fromLeft)
        (fun p gx hgx => by
          have hpre0 : g0 <+: gx := hp07.trans hgx
          have hpreL : g4g <+: gx := hp4g7.trans hgx
          have hpreR : g4 <+: gx := hp47.trans hgx
          obtain ⟨gx1, wFR, hpx1, hlx1, hwFR, hevFR⟩ :
              ∃ gx1 wFR, gx <+: gx1 ∧ gx1.length ≤ gx.length + 2 ∧ wFR < N + 2 + gx1.length ∧
                ∀ tt : {tt : List Bool // tt.length = N},
                  evalWire tt.1 gx1 wFR = if h : p.val + 1 < 2 * T + 1 then
                    evalWire tt.1 g4g wLeft && evalWire tt.1 g0 (wPos ⟨p.val + 1, h⟩) else false := by
            by_cases hp1 : p.val + 1 < 2 * T + 1
            · obtain ⟨gx1, w, hp, hl, hw, he⟩ := mk_and (N := N) gx (a := wLeft) (b := wPos ⟨p.val + 1, hp1⟩)
                (by have := hpreL.length_le; omega)
                (by have := hpre0.length_le; have := hP0 ⟨p.val + 1, hp1⟩; omega)
              exact ⟨gx1, w, hp, by omega, hw, fun tt => by
                rw [dif_pos hp1, he tt, evalWire_prefix hpreL hLeft tt, evalWire_prefix hpre0 (hP0 _) tt]⟩
            · exact ⟨gx, 0, List.prefix_refl _, by omega, by omega, fun tt => by rw [dif_neg hp1, evalWire_zero]⟩
          obtain ⟨gx2, nL, hpx2, hlx2, hnL, hevnL⟩ :=
            mk_not (N := N) gx1 (a := wLeft) (by have := (hpreL.trans hpx1).length_le; omega)
          obtain ⟨gx3, nR, hpx3, hlx3, hnR, hevnR⟩ :=
            mk_not (N := N) gx2 (a := wRight) (by have := ((hpreR.trans hpx1).trans hpx2).length_le; omega)
          obtain ⟨gx4, wSt1, hpx4, hlx4, hwSt1, hevSt1⟩ :=
            mk_and (N := N) gx3 (a := nL) (b := nR) (by have := hpx3.length_le; omega) hnR
          obtain ⟨gx5, wFS, hpx5, hlx5, hwFS, hevFS⟩ :=
            mk_and (N := N) gx4 (a := wSt1) (b := wPos p) hwSt1
              (by have := ((((hpre0.trans hpx1).trans hpx2).trans hpx3).trans hpx4).length_le; have := hP0 p; omega)
          obtain ⟨gx6, wFL, hpx6, hlx6, hwFL, hevFL⟩ :
              ∃ gx6 wFL, gx5 <+: gx6 ∧ gx6.length ≤ gx5.length + 2 ∧ wFL < N + 2 + gx6.length ∧
                ∀ tt : {tt : List Bool // tt.length = N},
                  evalWire tt.1 gx6 wFL = if h : 0 < p.val then
                    evalWire tt.1 g4 wRight && evalWire tt.1 g0 (wPos ⟨p.val - 1, by omega⟩) else false := by
            have hpreR5 : g4 <+: gx5 := (((hpreR.trans hpx1).trans hpx2).trans hpx3).trans (hpx4.trans hpx5)
            have hpre05 : g0 <+: gx5 := (((hpre0.trans hpx1).trans hpx2).trans hpx3).trans (hpx4.trans hpx5)
            by_cases hp0 : 0 < p.val
            · obtain ⟨gx6, w, hp, hl, hw, he⟩ :=
                mk_and (N := N) gx5 (a := wRight) (b := wPos ⟨p.val - 1, by omega⟩)
                  (by have := hpreR5.length_le; omega)
                  (by have := hpre05.length_le; have := hP0 ⟨p.val - 1, by omega⟩; omega)
              exact ⟨gx6, w, hp, by omega, hw, fun tt => by
                rw [dif_pos hp0, he tt, evalWire_prefix hpreR5 hRight tt, evalWire_prefix hpre05 (hP0 _) tt]⟩
            · exact ⟨gx5, 0, List.prefix_refl _, by omega, by omega, fun tt => by rw [dif_neg hp0, evalWire_zero]⟩
          have hp16 : gx1 <+: gx6 := (((hpx2.trans hpx3).trans hpx4).trans hpx5).trans hpx6
          obtain ⟨gx7, w12, hpx7, hlx7, hw12, hev12⟩ :=
            mk_or (N := N) gx6 (a := wFR) (b := wFS)
              (by have := hp16.length_le; omega) (by have := hpx6.length_le; omega)
          obtain ⟨gx8, wAll, hpx8, hlx8, hwAll, hevAll⟩ :=
            mk_or (N := N) gx7 (a := w12) (b := wFL) hw12 (by have := hpx7.length_le; omega)
          refine ⟨gx8, wAll, (((((hpx1.trans hpx2).trans hpx3).trans hpx4).trans hpx5).trans hpx6).trans (hpx7.trans hpx8),
            by omega, hwAll, fun tt => ?_⟩
          rw [hevAll tt, hev12 tt, evalWire_prefix hp16 hwFR tt, hevFR tt,
            evalWire_prefix hpx6 hwFS tt, hevFS tt, hevSt1 tt, evalWire_prefix hpx3 hnL tt,
            hevnL tt, evalWire_prefix (hpreL.trans hpx1) hLeft tt,
            hevnR tt, evalWire_prefix ((hpreR.trans hpx1).trans hpx2) hRight tt,
            evalWire_prefix ((((hpre0.trans hpx1).trans hpx2).trans hpx3).trans hpx4) (hP0 p) tt,
            evalWire_prefix hpx7 hwFL tt, hevFL tt])
    have hp08 : g0 <+: g8 := hp07.trans hp78
    -- Layer 8: wNewTape : Fin (2 * T + 1) -> Fin A -> N
    have hp4e8 : g4e <+: g8 := (((hp4ef.trans hp4fg).trans hp4gh).trans (hp45.trans (hp56.trans (hp67.trans hp78))))
    have hp68 : g6 <+: g8 := hp67.trans hp78
    let ePA : Fin (2 * T + 1) × Fin A ≃ Fin ((2 * T + 1) * A) := finProdFinEquiv
    obtain ⟨g9, wNewTapeFlat, hp89, hl89, hNT_lt, hevNT⟩ :=
      build_fin_wires (N := N) (m := (2 * T + 1) * A) (K := 6) g8
        (fun idx tt =>
          let (p, s) := ePA.symm idx
          if evalWire tt.1 g4e wAct && evalWire tt.1 g0 (wPos p)
          then evalWire tt.1 g6 (wWriteSym s) else evalWire tt.1 g0 (wTape p s))
        (fun idx gx hgx => by
          rcases hps : ePA.symm idx with ⟨p, s⟩
          have hpre0 : g0 <+: gx := hp08.trans hgx
          have hpreAct : g4e <+: gx := hp4e8.trans hgx
          have hpreWS : g6 <+: gx := hp68.trans hgx
          obtain ⟨gx1, wSel, hpx1, hlx1, hwSel, hevSel⟩ := mk_and (N := N) gx (a := wAct) (b := wPos p)
            (by have := hpreAct.length_le; omega)
            (by have := hpre0.length_le; have := hP0 p; omega)
          obtain ⟨gx2, w, hpx2, hlx2, hw, hevx2⟩ := mk_mux (N := N) gx1 (sel := wSel) (a := wWriteSym s) (b := wTape p s) hwSel
            (by have := (hpreWS.trans hpx1).length_le; have := hWS_lt s; omega)
            (by have := (hpre0.trans hpx1).length_le; have := hT0 p s; omega)
          refine ⟨gx2, w, hpx1.trans hpx2, by omega, hw, fun tt => ?_⟩
          dsimp only
          rw [hevx2 tt, hevSel tt, evalWire_prefix hpreAct hAct tt,
            evalWire_prefix hpre0 (hP0 p) tt,
            evalWire_prefix (hpreWS.trans hpx1) (hWS_lt s) tt,
            evalWire_prefix (hpre0.trans hpx1) (hT0 p s) tt])
    let wNewTape : Fin (2 * T + 1) → Fin A → ℕ := fun p s => wNewTapeFlat (ePA (p, s))
    have hp4b9 : g4b <+: g9 := (((((hp4bc.trans hp4cd).trans hp4de).trans hp4ef).trans hp4fg).trans hp4gh).trans
      (((hp45.trans hp56).trans hp67).trans (hp78.trans hp89))
    have hp4d9 : g4d <+: g9 := ((((hp4de.trans hp4ef).trans hp4fg).trans hp4gh).trans
      (((hp45.trans hp56).trans hp67).trans (hp78.trans hp89)))
    have hp59 : g5 <+: g9 := ((hp56.trans hp67).trans hp78).trans hp89
    have hp79 : g7 <+: g9 := hp78.trans hp89
    have hp89' : g8 <+: g9 := hp89
    -- Gate length bound
    have hlen9 : g9.length ≤ (t + 1) * stepCost N T Q A := by
      have hsc : g9.length ≤ g0.length + stepCost N T Q A := by
        unfold stepCost
        omega
      rw [Nat.add_mul, one_mul]
      omega
    refine ⟨g9, wNewHalt, wNewRej, wNewSt, wNewI, wNewPos, wNewTape, hlen9,
      by have := hp4b9.length_le; omega,
      by have := hp4d9.length_le; omega,
      fun q => by have := hp59.length_le; have := hNSt_lt q; omega,
      fun k => by have := hp79.length_le; have := hNI_lt k; omega,
      fun p => by have := hp89'.length_le; have := hNP_lt p; omega,
      fun p s => hNT_lt (ePA (p, s)), ?_⟩
    -- Correctness at step t + 1
    intro tt
    have hinv_t := hinv0 tt
    rw [Function.iterate_succ_apply']
    cases hst : (fGlobal δ tt.1)^[t] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
    | inl b =>
      rw [hst] at hinv_t
      rcases hinv_t with ⟨hHt, hRt⟩
      simp only [fGlobal]
      have hFire_false : ∀ q c s, evalWire tt.1 g3 (wFire (eQCA (q, c, s))) = false := by
        intro q c s
        rw [hevFire tt (eQCA (q, c, s))]
        simp [hHt]
      refine ⟨?_, ?_⟩
      · rw [evalWire_prefix hp4b9 hNHalt tt, hevNHalt tt, evalWire_prefix (hp03.trans hp34a) hH0 tt, hHt]
        simp
      · rw [evalWire_prefix hp4d9 hNRej tt, hevNRej tt,
          evalWire_prefix ((hp03.trans hp34a).trans (hp4ab.trans hp4bc)) hR0 tt, hRt, hevRF tt]
        simp [hFire_false]
    | inr x =>
      rcases x with ⟨st, i, tape, pos⟩
      rw [hst] at hinv_t
      rcases hinv_t with ⟨hHt, hRt, hStt, hIt, hPt, hTt⟩
      have hpos_bd : |pos| ≤ t := by
        have hb := fGlobal_pos_bound hQ hA δ tt.1 t
        rw [hst] at hb
        exact hb
      rw [abs_le] at hpos_bd
      -- Check wInOpt matches tt.1[i]?
      have hInOpt_eq : ∀ c : Fin 3, evalWire tt.1 g1 (wInOpt c) = decide (codeOpt c = tt.1[i]?) := by
        intro c
        fin_cases c
        · change evalWire tt.1 g1 (wI ⟨N, by omega⟩) = decide (none = tt.1[i]?)
          rw [evalWire_prefix hp01 (hI0 ⟨N, by omega⟩) tt, hIt ⟨N, by omega⟩]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro hmin
            have hiN : N ≤ i := by omega
            exact (List.getElem?_eq_none (by omega)).symm
          · intro hnone
            have hiN : tt.1.length ≤ i := List.getElem?_eq_none_iff.mp hnone.symm
            omega
        · change evalWire tt.1 g1 wInFalse = decide (some false = tt.1[i]?)
          have htt_len : tt.1.length = N := tt.2
          rw [hevInF tt]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨k, hk⟩
            rw [hevHitF tt k, Bool.and_eq_true, hIt ⟨k.val, by omega⟩, decide_eq_true_eq, Bool.not_eq_true'] at hk
            dsimp only at hk
            have hk_lt := k.isLt
            have hik : i = k.val := by omega
            subst hik
            rw [List.getElem?_eq_getElem (by omega), hk.2]
          · intro hsome
            have hiN : i < tt.1.length := by
              by_contra h
              rw [List.getElem?_eq_none (by omega)] at hsome
              cases hsome
            refine ⟨⟨i, by omega⟩, ?_⟩
            rw [hevHitF tt ⟨i, by omega⟩, Bool.and_eq_true, hIt ⟨i, by omega⟩, decide_eq_true_eq]
            refine ⟨by dsimp only; omega, ?_⟩
            rw [List.getElem?_eq_getElem hiN] at hsome
            have hval : tt.1[i]'hiN = false := (Option.some.inj hsome).symm
            simp [hval]
        · change evalWire tt.1 g1 wInTrue = decide (some true = tt.1[i]?)
          have htt_len : tt.1.length = N := tt.2
          rw [evalWire_prefix (hp1c.trans hp1d) hInT tt, hevInT tt]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨k, hk⟩
            rw [hevHitT tt k, Bool.and_eq_true, hIt ⟨k.val, by omega⟩, decide_eq_true_eq] at hk
            dsimp only at hk
            have hk_lt := k.isLt
            have hik : i = k.val := by omega
            subst hik
            rw [List.getElem?_eq_getElem (by omega), hk.2]
          · intro hsome
            have hiN : i < tt.1.length := by
              by_contra h
              rw [List.getElem?_eq_none (by omega)] at hsome
              cases hsome
            refine ⟨⟨i, by omega⟩, ?_⟩
            rw [hevHitT tt ⟨i, by omega⟩, Bool.and_eq_true, hIt ⟨i, by omega⟩, decide_eq_true_eq]
            refine ⟨by dsimp only; omega, ?_⟩
            rw [List.getElem?_eq_getElem hiN] at hsome
            have hval : tt.1[i]'hiN = true := (Option.some.inj hsome).symm
            simp [hval]
      -- Check wCurSym matches tape pos
      have hCurSym_eq : ∀ s : Fin A, evalWire tt.1 g2 (wCurSym s) = decide (tape pos = s) := by
        intro s
        rw [hevCurSym tt s]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨p, hp, htape⟩
          rw [hPt p, decide_eq_true_eq] at hp
          rw [hTt p s, decide_eq_true_eq] at htape
          have : (p.val : ℤ) - T = pos := by omega
          rwa [this] at htape
        · intro heq
          let p0 : Fin (2 * T + 1) := ⟨(pos + T).toNat, by omega⟩
          refine ⟨p0, ?_, ?_⟩
          · rw [hPt p0, decide_eq_true_eq]; dsimp only [p0]; omega
          · rw [hTt p0 s, decide_eq_true_eq]
            have : (p0.val : ℤ) - T = pos := by dsimp only [p0]; omega
            rwa [this]
      -- Check wFire is one-hot at (st, optCode tt.1[i]?, tape pos)
      have hFire_eq : ∀ q c s, evalWire tt.1 g3 (wFire (eQCA (q, c, s))) =
          decide (q = st ∧ codeOpt c = tt.1[i]? ∧ tape pos = s) := by
        intro q c s
        rw [hevFire tt (eQCA (q, c, s)), Equiv.symm_apply_apply]
        dsimp only
        rw [hHt, hStt q, hInOpt_eq c, hCurSym_eq s]
        simp only [Bool.not_false, Bool.true_and]
        by_cases h1 : q = st <;> by_cases h2 : codeOpt c = tt.1[i]? <;> by_cases h3 : tape pos = s <;>
          simp [h1, h2, h3]
      have hFire_ex : ∀ P : Fin Q × Fin 3 × Fin A → Bool,
          (decide (∃ q c s, P (q, c, s) = true ∧ evalWire tt.1 g3 (wFire (eQCA (q, c, s))) = true)) =
            P (st, optCode tt.1[i]?, tape pos) := by
        intro P
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q, c, s, hP, hf⟩
          rw [hFire_eq, decide_eq_true_eq] at hf
          rcases hf with ⟨rfl, hc, rfl⟩
          have hceq : c = optCode tt.1[i]? := by rw [← hc, optCode_codeOpt]
          rwa [← hceq]
        · intro hP
          refine ⟨st, optCode tt.1[i]?, tape pos, hP, ?_⟩
          rw [hFire_eq, decide_eq_true_eq]
          exact ⟨rfl, codeOpt_optCode _, rfl⟩
      simp only [fGlobal]
      cases hδ : δ st tt.1[i]? (tape pos) with
      | inl b =>
        refine ⟨?_, ?_⟩
        · rw [evalWire_prefix hp4b9 hNHalt tt, hevNHalt tt, hevHF tt, hFire_ex]
          simp [isHaltP, codeOpt_optCode, hδ]
        · rw [evalWire_prefix hp4d9 hNRej tt, hevNRej tt,
            evalWire_prefix ((hp03.trans hp34a).trans (hp4ab.trans hp4bc)) hR0 tt, hRt, hevRF tt, hFire_ex]
          cases b <;> simp [isRejP, codeOpt_optCode, hδ]
      | inr nxt =>
        rcases nxt with ⟨st', adv, sym, dir⟩
        have hAdv_eq : evalWire tt.1 g4f wAdv = adv := by
          rw [hevAdv tt, hFire_ex]; cases adv <;> simp [isAdvP, codeOpt_optCode, hδ]
        have hAct_eq : evalWire tt.1 g4e wAct = true := by
          rw [hevAct tt, hFire_ex]; simp [isActP, codeOpt_optCode, hδ]
        have hLeft_eq : evalWire tt.1 g4g wLeft = decide (dir.val = 0) := by
          rw [hevLeft tt, hFire_ex]; simp [isLeftP, codeOpt_optCode, hδ]
        have hRight_eq : evalWire tt.1 g4 wRight = decide (dir.val = 2) := by
          rw [hevRight tt, hFire_ex]; simp [isRightP, codeOpt_optCode, hδ]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [evalWire_prefix hp4b9 hNHalt tt, hevNHalt tt, evalWire_prefix (hp03.trans hp34a) hH0 tt, hHt,
            hevHF tt, hFire_ex]
          simp [isHaltP, codeOpt_optCode, hδ]
        · rw [evalWire_prefix hp4d9 hNRej tt, hevNRej tt,
            evalWire_prefix ((hp03.trans hp34a).trans (hp4ab.trans hp4bc)) hR0 tt, hRt,
            hevRF tt, hFire_ex]
          simp [isRejP, codeOpt_optCode, hδ]
        · intro q'
          rw [evalWire_prefix hp59 (hNSt_lt q') tt, hevNSt tt q', hHt, if_neg (by simp),
            hFire_ex (fun (q, c, s) => match δ q (codeOpt c) s with | .inr (q1, _, _, _) => decide (q1 = q') | _ => false)]
          simp [codeOpt_optCode, hδ, eq_comm]
        · intro k
          rw [evalWire_prefix hp79 (hNI_lt k) tt, hevNI tt k, hAdv_eq]
          cases adv
          · by_cases hk0 : k.val = 0
            · rw [if_pos hk0]; simp only [Bool.not_false, Bool.true_and, hIt, hk0]; rfl
            · by_cases hkn : k.val < N
              · rw [if_neg hk0, dif_pos hkn]; simp [hIt]
              · have hkN : k.val = N := by omega
                rw [if_neg hk0, dif_neg hkn]; simp [hIt, hkN]
          · by_cases hk0 : k.val = 0
            · rw [if_pos hk0]
              simp only [Bool.not_true, Bool.false_and, ↓reduceIte, hk0]
              exact (decide_eq_false (by omega)).symm
            · by_cases hkn : k.val < N
              · rw [if_neg hk0, dif_pos hkn]; simp only [↓reduceIte, hIt]
                apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
              · have hkN : k.val = N := by omega
                rw [if_neg hk0, dif_neg hkn]; simp only [Bool.true_and, ↓reduceIte, hIt]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                omega
        · intro p
          rw [evalWire_prefix hp89' (hNP_lt p) tt, hevNP tt p, hLeft_eq, hRight_eq]
          have hdir : dir.val = 0 ∨ dir.val = 1 ∨ dir.val = 2 := by have := dir.isLt; omega
          have hp_lt := p.isLt
          rcases hdir with hd0 | hd1 | hd2
          · have hL : decide (dir.val = 0) = true := by simp [hd0]
            have hR : decide (dir.val = 2) = false := by simp [hd0]
            rw [hL, hR]
            simp only [Bool.true_and, Bool.not_true, Bool.false_and, dite_eq_ite, ite_self, Bool.or_false]
            by_cases hp1 : p.val + 1 < 2 * T + 1
            · rw [dif_pos hp1, hPt ⟨p.val + 1, hp1⟩]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
            · rw [dif_neg hp1]
              exact (decide_eq_false (by omega)).symm
          · have hL : decide (dir.val = 0) = false := by simp [hd1]
            have hR : decide (dir.val = 2) = false := by simp [hd1]
            rw [hL, hR]
            simp only [Bool.false_and, dite_eq_ite, ite_self, Bool.not_false, Bool.true_and,
              Bool.false_or, Bool.or_false, hPt p]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · have hL : decide (dir.val = 0) = false := by simp [hd2]
            have hR : decide (dir.val = 2) = true := by simp [hd2]
            rw [hL, hR]
            simp only [Bool.false_and, dite_eq_ite, ite_self, Bool.not_true, Bool.and_false,
              Bool.false_or, Bool.true_and]
            by_cases hp0 : 0 < p.val
            · rw [dif_pos hp0, hPt ⟨p.val - 1, by omega⟩]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
            · rw [dif_neg hp0]
              exact (decide_eq_false (by omega)).symm
        · intro p s
          dsimp only [wNewTape]
          rw [hevNT tt (ePA (p, s)), Equiv.symm_apply_apply]
          dsimp only
          rw [hAct_eq, Bool.true_and, hPt p]
          by_cases hp_eq : (p.val : ℤ) = pos + T
          · simp only [hp_eq, decide_true, ↓reduceIte, hevWS tt s,
              hFire_ex (fun (q, c, s0) => match δ q (codeOpt c) s0 with | .inr (_, _, s1, _) => decide (s1 = s) | _ => false),
              codeOpt_optCode, hδ]
            rw [add_sub_cancel_right, Function.update_self]
          · simp only [hp_eq, decide_false, Bool.false_eq_true, ↓reduceIte, hTt p s]
            have hcell : (p.val : ℤ) - T ≠ pos := by omega
            rw [Function.update_of_ne hcell]

end TMSimulation

private lemma list_map_natCast_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma foldl_isSome_of_fn_eq {α β : Type*} (l : List β) (init : Option α)
    {f₁ f₂ : Option α → β → Option α}
    (h : ∀ a b, f₁ a b = f₂ a b) (h1 : (l.foldl f₁ init).isSome = true) :
    (l.foldl f₂ init).isSome = true := by
  have : f₁ = f₂ := funext fun a => funext fun b => h a b
  rwa [← this]

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1.H2 := by
  intro Q A C hQ hA δ
  let Kstep : ℕ :=
    32 + (11 * A + 18) * (2 * C + 1) + 4 * A + 1 +
      (Q * 3 * A) * 26 + 6 + Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A))
  let Ktot : ℕ := C * Kstep + 1
  refine ⟨Ktot + 4, fun n => ?_⟩
  let N : ℕ := 2 ^ n
  let M : ℕ := N + 2
  let T : ℕ := Nat.floor ((C : ℝ) * ((M : ℝ) ^ (1.01 : ℝ)))
  have hM3 : 3 ≤ M := by
    have : 1 ≤ N := Nat.one_le_pow n 2 (by omega)
    dsimp only [M]; omega
  have hT_le_quad : T ≤ C * M ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hpow : (M : ℝ) ^ (1.01 : ℝ) ≤ (M : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hpow2 : (M : ℝ) ^ (2 : ℝ) = ((M ^ 2 : ℕ) : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    have hmul : (C : ℝ) * (M : ℝ) ^ (1.01 : ℝ) ≤ ((C * M ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← hpow2]
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
    exact Nat.floor_le_of_le hmul
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by positivity)
  obtain ⟨gT, wHalt, wRej, _, _, _, _, hgT_len, _, hRej_lt, _, _, _, _, hinvT⟩ :=
    exists_tm_step_circuit hQ hA δ N T hN_pos T le_rfl
  obtain ⟨gates, out, _, hl_out, _, hev_out⟩ := mk_not gT hRej_lt
  refine ⟨gates, out, ?_, ?_⟩
  · have hM2 : 1 ≤ M ^ 2 := by
      have : 1 * 1 ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      simpa [sq] using this
    have hN_le_M2 : N ≤ M ^ 2 := by
      calc N ≤ M := by dsimp only [M]; omega
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * M := Nat.mul_le_mul_left M (by omega)
        _ = M ^ 2 := (sq M).symm
    have h2T : 2 * T + 1 ≤ (2 * C + 1) * M ^ 2 := by
      calc 2 * T + 1 ≤ 2 * (C * M ^ 2) + 1 := by omega
        _ ≤ 2 * (C * M ^ 2) + M ^ 2 := by omega
        _ = (2 * C + 1) * M ^ 2 := by ring
    have hstep_le : stepCost N T Q A ≤ Kstep * M ^ 2 := by
      unfold stepCost Kstep
      have h1 : 11 * N + (N + 1) * 10 ≤ 32 * M ^ 2 := by
        calc 11 * N + (N + 1) * 10 = 21 * N + 10 := by ring
          _ ≤ 21 * M ^ 2 + 10 * M ^ 2 := by omega
          _ ≤ 32 * M ^ 2 := by omega
      have h2 : A * (5 * (2 * T + 1) + 4) + (2 * T + 1) * 18 + (2 * T + 1) * A * 6 ≤
          ((11 * A + 18) * (2 * C + 1) + 4 * A) * M ^ 2 := by
        have hlin : A * (5 * (2 * T + 1) + 4) + (2 * T + 1) * 18 + (2 * T + 1) * A * 6 =
            (11 * A + 18) * (2 * T + 1) + 4 * A := by ring
        rw [hlin]
        have ha : (11 * A + 18) * (2 * T + 1) ≤ (11 * A + 18) * ((2 * C + 1) * M ^ 2) :=
          Nat.mul_le_mul_left _ h2T
        have hb : 4 * A ≤ 4 * A * M ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
        calc (11 * A + 18) * (2 * T + 1) + 4 * A
            ≤ (11 * A + 18) * ((2 * C + 1) * M ^ 2) + 4 * A * M ^ 2 := Nat.add_le_add ha hb
          _ = ((11 * A + 18) * (2 * C + 1) + 4 * A) * M ^ 2 := by ring
      let R : ℕ := 1 + (Q * 3 * A) * 26 + 6 + Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A))
      have h3 : 1 + (Q * 3 * A) * 8 + (18 * (Q * 3 * A) + 6) +
          Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A)) ≤ R * M ^ 2 := by
        have hreq : 1 + (Q * 3 * A) * 8 + (18 * (Q * 3 * A) + 6) +
            Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A)) = R := by dsimp only [R]; ring
        rw [hreq]
        exact Nat.le_mul_of_pos_right R (by omega)
      have hsum_eq : (32 + (11 * A + 18) * (2 * C + 1) + 4 * A + 1 +
            (Q * 3 * A) * 26 + 6 + Q * (3 * (Q * 3 * A) + 4) + A * (3 * (Q * 3 * A))) * M ^ 2 =
          32 * M ^ 2 + ((11 * A + 18) * (2 * C + 1) + 4 * A) * M ^ 2 + R * M ^ 2 := by
        dsimp only [R]; ring
      rw [hsum_eq]
      omega
    have hglen : gates.length ≤ Ktot * M ^ 4 := by
      have h1 : gT.length ≤ T * (Kstep * M ^ 2) := hgT_len.trans (Nat.mul_le_mul_left T hstep_le)
      have h2 : T * (Kstep * M ^ 2) ≤ (C * M ^ 2) * (Kstep * M ^ 2) :=
        Nat.mul_le_mul_right _ hT_le_quad
      have h3 : (C * M ^ 2) * (Kstep * M ^ 2) = C * Kstep * M ^ 4 := by ring
      have h4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
      calc gates.length = gT.length + 1 := hl_out
        _ ≤ C * Kstep * M ^ 4 + M ^ 4 := by omega
        _ = Ktot * M ^ 4 := by dsimp only [Ktot]; ring
    have hK_pow : ∀ k : ℕ, k ≤ 3 ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        rw [pow_succ]
        have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
        omega
    have hK_le : Ktot ≤ M ^ Ktot := (hK_pow Ktot).trans (Nat.pow_le_pow_left hM3 Ktot)
    calc
      gates.length ≤ Ktot * M ^ 4 := hglen
      _ ≤ M ^ Ktot * M ^ 4 := Nat.mul_le_mul_right _ hK_le
      _ = M ^ (Ktot + 4) := (pow_add M Ktot 4).symm
  · intro tt htt
    have hlen_tt : tt.length = N := htt
    extract_lets a B fB
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by dsimp only [B]; positivity)
    have ha_eq : a = evalWire tt gates out := rfl
    rw [ha_eq, hev_out ⟨tt, hlen_tt⟩]
    dsimp only
    have hrej_iff : ((!evalWire tt gT wRej) = false) ↔
        (fGlobal δ tt)^[T] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl false := by
      have hi := hinvT ⟨tt, hlen_tt⟩
      cases hfg : (fGlobal δ tt)^[T] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) with
      | inl b =>
        rw [hfg] at hi
        cases b <;> simp [hi.2]
      | inr x =>
        rw [hfg] at hi
        simp [hi.2.1]
    rw [hrej_iff]
    have hfb_eq : fBlock δ tt B = fB := by
      funext x
      rcases x with b | ⟨st, i, l, o⟩ <;> rfl
    constructor
    · intro hfg
      obtain ⟨r, g, h0, hBlen, hsumT, hfold⟩ := global_imp_replay hQ hA δ tt hB_pos hfg
      refine ⟨r, g, h0, hBlen, ?_, ?_⟩
      · have hM_eq : tt.length + 2 = M := by omega
        have hcast := list_map_natCast_sum g (·.2.1)
        rw [hM_eq, ← hcast]
        have hnonneg : (0 : ℝ) ≤ (C : ℝ) * (M : ℝ) ^ (1.01 : ℝ) := by positivity
        exact (Nat.cast_le.mpr hsumT).trans (Nat.floor_le hnonneg)
      · intro k
        have hk := hfold k
        unfold replayFold at hk
        refine foldl_isSome_of_fn_eq (List.range g.length) (some (fun _ : Fin B => (⟨0, hA⟩ : Fin A))) ?_ hk
        intro acc j
        cases acc with
        | none => rfl
        | some l =>
          cases g[j]? with
          | none => rfl
          | some p =>
            rcases p with ⟨kj, dt, st, o, i⟩
            dsimp only
            split_ifs with hkj
            · rw [hfb_eq]
              cases fB^[dt] (Sum.inr (st, i, l, (o.val : ℤ))) with
              | inl b => cases b <;> cases g[j + 1]? <;> rfl
              | inr r' =>
                rcases r' with ⟨st1, i1, l', o1⟩
                cases g[j + 1]? with
                | none => rfl
                | some q => rcases q with ⟨k', dt', st', o', i'⟩; rfl
            · rfl
    · rintro ⟨r, g, h0, _, hsumR, hfold⟩
      have hM_eq : tt.length + 2 = M := by omega
      have hcast := list_map_natCast_sum g (·.2.1)
      rw [hM_eq, ← hcast] at hsumR
      have hsumT : (g.map (·.2.1)).sum ≤ T := Nat.le_floor hsumR
      have hfold' : ∀ k : ℤ, (replayFold hA δ tt B g k g.length).isSome = true := by
        intro k
        unfold replayFold
        refine foldl_isSome_of_fn_eq (List.range g.length) (some (fun _ : Fin B => (⟨0, hA⟩ : Fin A))) ?_ (hfold k)
        intro acc j
        cases acc with
        | none => rfl
        | some l =>
          cases g[j]? with
          | none => rfl
          | some p =>
            rcases p with ⟨kj, dt, st, o, i⟩
            dsimp only
            split_ifs with hkj
            · rw [hfb_eq]
              cases fB^[dt] (Sum.inr (st, i, l, (o.val : ℤ))) with
              | inl b => cases b <;> cases g[j + 1]? <;> rfl
              | inr r' =>
                rcases r' with ⟨st1, i1, l', o1⟩
                cases g[j + 1]? with
                | none => rfl
                | some q => rcases q with ⟨k', dt', st', o', i'⟩; rfl
            · rfl
      exact replay_imp_global hQ hA δ tt r g h0 hsumT hfold'
