import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3

/-!
Proof of `ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3.H2`:
Share the one-hot row selection (`≤ 2 * B * m` gates) between one-hot column lookup
(`≤ 2 * m` gates) and the arbitrary row circuit `c` (`c.1.length` gates), combined by a
3-gate 2-to-1 mode multiplexer. Total size is `≤ 2 * (B * m) + c.1.length + 2 * m + 3`.
-/

namespace Proof_R2_H3_R3_H1_R1_H2_R3_H2

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev Circ := List Gate × ℕ

private def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

private def remapGate (f : ℕ → ℕ) (g : Gate) : Gate :=
  (g.1, f g.2.1, f g.2.2)

private lemma foldl_stepGate_prefix :
    ∀ (gs : List Gate) (w : List Bool),
      ∃ suf : List Bool, suf.length = gs.length ∧ gs.foldl stepGate w = w ++ suf := by
  intro gs
  induction gs with
  | nil => intro w; exact ⟨[], rfl, by simp⟩
  | cons g rest ih =>
    intro w
    simp only [List.foldl_cons, stepGate]
    obtain ⟨suf, hlen, heq⟩ := ih (w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)])
    refine ⟨g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) :: suf, by simp [hlen], ?_⟩
    rw [heq, List.append_assoc, List.singleton_append]

private lemma foldl_stepGate_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepGate w).length = w.length + gs.length := by
  obtain ⟨suf, hlen, heq⟩ := foldl_stepGate_prefix gs w
  rw [heq, List.length_append, hlen]

private lemma foldl_stepGate_getElem?_lt (gs : List Gate) (w : List Bool) (k : ℕ)
    (hk : k < w.length) : (gs.foldl stepGate w)[k]? = w[k]? := by
  obtain ⟨suf, _, heq⟩ := foldl_stepGate_prefix gs w
  rw [heq, List.getElem?_append_left hk]

private lemma getElem?_append_singleton_lt {α : Type*} (l : List α) (a : α) (i : ℕ)
    (hi : i < l.length) : (l ++ [a])[i]? = l[i]? :=
  List.getElem?_append_left hi

private lemma getElem?_append_singleton_eq {α : Type*} (l : List α) (a : α) :
    (l ++ [a])[l.length]? = some a := by
  rw [List.getElem?_append_right (le_refl _)]
  simp

private lemma foldl_remap_gen (inN outBase : ℕ) (f : ℕ → ℕ)
    (hf_lt : ∀ u t, u < inN + t → f u < outBase + t)
    (hf_eq : ∀ t, f (inN + t) = outBase + t) :
    ∀ (gs : List Gate) (t : ℕ) (wc wd : List Bool),
      wc.length = inN + t →
      wd.length = outBase + t →
      (∀ u, u < inN + t → wd[f u]?.getD false = wc[u]?.getD false) →
      (∀ i (hi : i < gs.length), gs[i].2.1 < inN + t + i ∧ gs[i].2.2 < inN + t + i) →
      ∀ u, u < inN + (t + gs.length) →
        ((gs.map (remapGate f)).foldl stepGate wd)[f u]?.getD false =
        (gs.foldl stepGate wc)[u]?.getD false := by
  intro gs
  induction gs with
  | nil =>
    intro t wc wd _ _ hagree _ u hu
    simpa using hagree u (by omega)
  | cons g rest ih =>
    intro t wc wd hwc hwd hagree hvalid u hu
    simp only [List.map_cons, List.foldl_cons]
    have hg := hvalid 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hg
    have hbit :
        g.1 (wd[f g.2.1]?.getD false) (wd[f g.2.2]?.getD false) =
        g.1 (wc[g.2.1]?.getD false) (wc[g.2.2]?.getD false) := by
      rw [hagree g.2.1 hg.1, hagree g.2.2 hg.2]
    set v := g.1 (wc[g.2.1]?.getD false) (wc[g.2.2]?.getD false)
    have hstepd : stepGate wd (remapGate f g) = wd ++ [v] := by
      unfold stepGate remapGate; dsimp only; rw [hbit]
    have hstepc : stepGate wc g = wc ++ [v] := rfl
    rw [hstepd, hstepc]
    apply ih (t + 1) (wc ++ [v]) (wd ++ [v])
    · simp [hwc]; omega
    · simp [hwd]; omega
    · intro k hk
      by_cases hlt : k < inN + t
      · have hkd : f k < wd.length := by rw [hwd]; exact hf_lt k t hlt
        have hkc : k < wc.length := by rw [hwc]; exact hlt
        rw [getElem?_append_singleton_lt wd v _ hkd, getElem?_append_singleton_lt wc v _ hkc]
        exact hagree k hlt
      · have hkeq : k = inN + t := by omega
        subst hkeq
        rw [hf_eq t, ← hwd, getElem?_append_singleton_eq, ← hwc, getElem?_append_singleton_eq]
    · intro i hi
      have hvi := hvalid (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hvi
      exact ⟨by omega, by omega⟩
    · simp only [List.length_cons] at hu
      omega

private def validFrom (base : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < base + i ∧ gs[i].2.2 < base + i

private lemma validFrom_append {base : ℕ} {g1 g2 : List Gate}
    (h1 : validFrom base g1) (h2 : validFrom (base + g1.length) g2) :
    validFrom base (g1 ++ g2) := by
  intro i hi
  by_cases hlt : i < g1.length
  · rw [List.getElem_append_left hlt]
    exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - g1.length < g2.length := by
      simp only [List.length_append] at hi; omega
    have hv := h2 (i - g1.length) hj
    exact ⟨by omega, by omega⟩

private def appendBitCirc (L base : ℕ) (inp : Fin L → ℕ) (sub : Circ) : List Gate × ℕ :=
  let f : ℕ → ℕ := fun u => if h : u < L then inp ⟨u, h⟩ else base + (u - L)
  (sub.1.map (remapGate f), f sub.2)

private lemma appendBitCirc_spec (L base : ℕ) (inp : Fin L → ℕ) (hinp : ∀ j, inp j < base)
    (sub : Circ) (hsub_out : sub.2 < L + sub.1.length)
    (hsub_ok : validFrom L sub.1) :
    let res := appendBitCirc L base inp sub
    res.1.length = sub.1.length ∧
    res.2 < base + res.1.length ∧
    validFrom base res.1 ∧
    ∀ (w v : List Bool), w.length = base → v.length = L →
      (∀ j : Fin L, w[inp j]?.getD false = v[j.val]?.getD false) →
      (res.1.foldl stepGate w)[res.2]?.getD false =
        (sub.1.foldl stepGate v)[sub.2]?.getD false := by
  dsimp only [appendBitCirc]
  let f : ℕ → ℕ := fun u => if h : u < L then inp ⟨u, h⟩ else base + (u - L)
  have hf_lt : ∀ u t, u < L + t → f u < base + t := by
    intro u t hu; dsimp only [f]
    split_ifs with h
    · have := hinp ⟨u, h⟩; omega
    · omega
  have hf_eq : ∀ t, f (L + t) = base + t := by
    intro t; dsimp only [f]; split_ifs <;> omega
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact hf_lt sub.2 sub.1.length hsub_out
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map, remapGate]
    have hsi := hsub_ok i hi
    exact ⟨hf_lt _ i hsi.1, hf_lt _ i hsi.2⟩
  · intro w v hw hv hagree
    exact foldl_remap_gen L base f hf_lt hf_eq sub.1 0 v w
      (by simp [hv]) (by simp [hw])
      (fun u hu => by
        have hu' : u < L := by omega
        have hfu : f u = inp ⟨u, hu'⟩ := by simp [f, hu']
        rw [hfu]
        exact hagree ⟨u, hu'⟩)
      (fun i hi => by simpa using hsub_ok i hi)
      sub.2 (by omega)

private lemma build_oneHot_select (K base : ℕ) (sel val : Fin K → ℕ)
    (hsel : ∀ a, sel a < base) (hval : ∀ a, val a < base) :
    ∀ t : ℕ, t < K →
      ∃ (gs : List Gate) (out : ℕ),
        gs.length = 2 * t + 1 ∧
        validFrom base gs ∧
        out < base + gs.length ∧
        ∀ (w : List Bool), w.length = base →
          (gs.foldl stepGate w)[out]?.getD false =
            decide (∃ a : Fin K, a.val ≤ t ∧
              w[sel a]?.getD false = true ∧ w[val a]?.getD false = true) := by
  intro t
  induction t with
  | zero =>
    intro h0
    let a0 : Fin K := ⟨0, h0⟩
    refine ⟨[(fun u v => u && v, sel a0, val a0)], base, rfl, ?_, by simp, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨by simpa using hsel a0, by simpa using hval a0⟩
    · intro w hw
      simp only [List.foldl_cons, List.foldl_nil, stepGate]
      rw [← hw, getElem?_append_singleton_eq, Option.getD_some]
      cases h1 : w[sel a0]?.getD false <;> cases h2 : w[val a0]?.getD false
      · simp only [Bool.and_self, Bool.false_eq, decide_eq_false_iff_not, not_exists]
        rintro a ⟨ha0, hsa, _⟩
        have : a = a0 := Fin.ext (by dsimp only [a0]; omega)
        subst this; simp [h1] at hsa
      · simp only [Bool.false_and, Bool.false_eq, decide_eq_false_iff_not, not_exists]
        rintro a ⟨ha0, hsa, _⟩
        have : a = a0 := Fin.ext (by dsimp only [a0]; omega)
        subst this; simp [h1] at hsa
      · simp only [Bool.and_false, Bool.false_eq, decide_eq_false_iff_not, not_exists]
        rintro a ⟨ha0, _, hva⟩
        have : a = a0 := Fin.ext (by dsimp only [a0]; omega)
        subst this; simp [h2] at hva
      · simp only [Bool.and_self, Bool.true_eq, decide_eq_true_eq]
        exact ⟨a0, le_rfl, h1, h2⟩
  | succ t ih =>
    intro ht
    obtain ⟨gs1, out1, hlen1, hval1, hout1, heval1⟩ := ih (by omega)
    let at1 : Fin K := ⟨t + 1, ht⟩
    let step2 : List Gate :=
      [(fun u v => u && v, sel at1, val at1),
       (fun u v => u || v, out1, base + gs1.length)]
    refine ⟨gs1 ++ step2, base + gs1.length + 1, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, hlen1, step2, List.length_cons, List.length_nil]; omega
    · apply validFrom_append hval1
      intro i hi
      simp only [step2, List.length_cons, List.length_nil] at hi
      have hs := hsel at1
      have hv := hval at1
      match i with
      | 0 => exact ⟨by simp [step2]; omega, by simp [step2]; omega⟩
      | 1 => exact ⟨by simp [step2]; omega, by simp [step2]⟩
      | k + 2 => omega
    · simp only [List.length_append, step2, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [List.foldl_append]
      set w1 := gs1.foldl stepGate w
      have hw1_len : w1.length = base + gs1.length := by rw [foldl_stepGate_length, hw]
      have hws : w1[sel at1]?.getD false = w[sel at1]?.getD false := by
        rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; exact hsel at1)]
      have hwv : w1[val at1]?.getD false = w[val at1]?.getD false := by
        rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; exact hval at1)]
      set prev := w1[out1]?.getD false
      set cur := w[sel at1]?.getD false && w[val at1]?.getD false
      have hg1 : stepGate w1 (fun u v => u && v, sel at1, val at1) = w1 ++ [cur] := by
        unfold stepGate; dsimp only; rw [hws, hwv]
      have hg2 : stepGate (w1 ++ [cur]) (fun u v => u || v, out1, base + gs1.length) =
          w1 ++ [cur, prev || cur] := by
        unfold stepGate; dsimp only
        rw [getElem?_append_singleton_lt w1 cur out1 (by omega),
            ← hw1_len, getElem?_append_singleton_eq, Option.getD_some, List.append_assoc]
        rfl
      simp only [step2, List.foldl_cons, List.foldl_nil]
      rw [hg1, hg2, List.getElem?_append_right (by omega)]
      have hsub : base + gs1.length + 1 - w1.length = 1 := by omega
      simp only [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have hprev : prev = decide (∃ a : Fin K, a.val ≤ t ∧
          w[sel a]?.getD false = true ∧ w[val a]?.getD false = true) := heval1 w hw
      rw [hprev]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, cur, Bool.and_eq_true]
      constructor
      · rintro (⟨a, hat, hsa, hva⟩ | ⟨hst, hvt⟩)
        · exact ⟨a, by omega, hsa, hva⟩
        · exact ⟨at1, le_rfl, hst, hvt⟩
      · rintro ⟨a, hat, hsa, hva⟩
        by_cases hlt : a.val ≤ t
        · exact Or.inl ⟨a, hlt, hsa, hva⟩
        · have heq : a = at1 := Fin.ext (by dsimp only [at1]; omega)
          subst heq
          exact Or.inr ⟨hsa, hva⟩

private lemma build_row_select (B m : ℕ) (hB : 0 < B) (base : ℕ) (hL : B * m + B ≤ base) :
    ∀ t : ℕ, t ≤ m →
      ∃ (gs : List Gate) (rowWires : Fin t → ℕ),
        gs.length = t * (2 * B - 1) ∧
        validFrom base gs ∧
        (∀ j : Fin t, rowWires j < base + gs.length) ∧
        ∀ (w : List Bool), w.length = base →
          ∀ (i : Fin B), (∀ a : Fin B, w[B * m + a.val]?.getD false = true ↔ a = i) →
          ∀ (j : Fin t) (hj : j.val < m),
            (gs.foldl stepGate w)[rowWires j]?.getD false =
              w[i.val * m + j.val]?.getD false := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨[], fun j => Fin.elim0 j, by simp, fun i hi => by simp at hi,
      fun j => Fin.elim0 j, fun _ _ _ _ j => Fin.elim0 j⟩
  | succ t ih =>
    intro ht
    obtain ⟨gs1, rw1, hlen1, hval1, hrw1, heval1⟩ := ih (by omega)
    let sel : Fin B → ℕ := fun a => B * m + a.val
    let val : Fin B → ℕ := fun a => a.val * m + t
    have hsel : ∀ a : Fin B, sel a < base + gs1.length := fun a => by
      dsimp only [sel]; have := a.isLt; omega
    have hval : ∀ a : Fin B, val a < base + gs1.length := fun a => by
      dsimp only [val]
      have ha : a.val + 1 ≤ B := a.isLt
      have h1 : a.val * m + t < (a.val + 1) * m := by
        have : (a.val + 1) * m = a.val * m + m := by ring
        omega
      have h2 : (a.val + 1) * m ≤ B * m := Nat.mul_le_mul_right m ha
      omega
    obtain ⟨gsCol, outCol, hlenCol, hvalCol, houtCol, hevalCol⟩ :=
      build_oneHot_select B (base + gs1.length) sel val hsel hval (B - 1) (by omega)
    refine ⟨gs1 ++ gsCol, fun j => if h : j.val < t then rw1 ⟨j.val, h⟩ else outCol,
      ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen1, hlenCol]
      have : 2 * (B - 1) + 1 = 2 * B - 1 := by omega
      rw [this]; ring
    · exact validFrom_append hval1 hvalCol
    · intro j
      dsimp only
      split_ifs with h
      · have := hrw1 ⟨j.val, h⟩; rw [List.length_append]; omega
      · rw [List.length_append]; omega
    · intro w hw i hi j hj
      rw [List.foldl_append]
      set w1 := gs1.foldl stepGate w
      have hw1_len : w1.length = base + gs1.length := by rw [foldl_stepGate_length, hw]
      dsimp only
      by_cases h : j.val < t
      · rw [dif_pos h, foldl_stepGate_getElem?_lt gsCol w1 _ (by rw [hw1_len]; exact hrw1 ⟨j.val, h⟩)]
        exact heval1 w hw i hi ⟨j.val, h⟩ hj
      · rw [dif_neg h]
        have hjt : j.val = t := by omega
        rw [hjt, hevalCol w1 hw1_len]
        have hw1_sel : ∀ a : Fin B, w1[sel a]?.getD false = w[B * m + a.val]?.getD false := fun a => by
          dsimp only [sel]
          rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; have := a.isLt; omega)]
        have hw1_val : ∀ a : Fin B, w1[val a]?.getD false = w[a.val * m + t]?.getD false := fun a => by
          dsimp only [val]
          have ha : a.val + 1 ≤ B := a.isLt
          have h1 : a.val * m + t < (a.val + 1) * m := by
            have : (a.val + 1) * m = a.val * m + m := by ring
            omega
          have h2 : (a.val + 1) * m ≤ B * m := Nat.mul_le_mul_right m ha
          rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; omega)]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨a, _, hsa, hva⟩
          rw [hw1_sel] at hsa
          have hai : a = i := (hi a).mp hsa
          subst hai
          rwa [hw1_val] at hva
        · intro hvi
          refine ⟨i, by have := i.isLt; omega, ?_, ?_⟩
          · rw [hw1_sel]; exact (hi i).mpr rfl
          · rwa [hw1_val]

end Proof_R2_H3_R3_H1_R1_H2_R3_H2

open Proof_R2_H3_R3_H1_R1_H2_R3_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3.H2 := by
  intro B m hB hm P c hc hP
  set L := B * m + B + m + 1
  -- Block 1: row selection
  obtain ⟨gsR, rowWires, hlenR, hvalR, hrow_lt, hevalR⟩ :=
    build_row_select B m hB L (by dsimp [L]; omega) m le_rfl
  -- Block 2: column lookup
  let colSel : Fin m → ℕ := fun j => B * m + B + j.val
  have hcolSel : ∀ j : Fin m, colSel j < L + gsR.length := fun j => by
    dsimp only [colSel, L]; have := j.isLt; omega
  obtain ⟨gsK, lookupWire, hlenK, hvalK, hlookup_lt, hevalK⟩ :=
    build_oneHot_select m (L + gsR.length) colSel rowWires hcolSel hrow_lt (m - 1) (by omega)
  -- Block 3: evaluate circuit c on rowWires
  let base3 := L + gsR.length + gsK.length
  let resC := appendBitCirc m base3 rowWires c
  have hresC := appendBitCirc_spec m base3 rowWires
    (fun j => by have := hrow_lt j; dsimp [base3]; omega) c hc.1 hc.2
  -- Block 4: 3-gate mode MUX
  let modeWire := B * m + B + m
  let base4 := base3 + resC.1.length
  let muxG : List Gate :=
    [(fun u v => u && v, modeWire, resC.2),
     (fun u v => !u && v, modeWire, lookupWire),
     (fun u v => u || v, base4, base4 + 1)]
  refine ⟨(gsR ++ gsK ++ resC.1 ++ muxG, base4 + 2), ?_, ?_, ?_⟩
  · constructor
    · simp only [List.length_append, muxG, List.length_cons, List.length_nil]
      dsimp only [base4, base3]; omega
    · have h12 := validFrom_append hvalR hvalK
      have hlen12 : L + (gsR ++ gsK).length = base3 := by
        simp only [List.length_append, base3]; omega
      have h123 := validFrom_append h12 (by rw [hlen12]; exact hresC.2.2.1)
      apply validFrom_append h123
      have hlen123 : L + (gsR ++ gsK ++ resC.1).length = base4 := by
        simp only [List.length_append, base4, base3]; omega
      rw [hlen123]
      intro i hi
      simp only [muxG, List.length_cons, List.length_nil] at hi
      have hmode : modeWire < base4 := by dsimp [modeWire, base4, base3, L]; omega
      have houtC : resC.2 < base4 := by
        have := hresC.2.1; dsimp [base4]; omega
      have hlook : lookupWire < base4 := by
        dsimp [base4, base3]; omega
      match i with
      | 0 => exact ⟨by simp [muxG]; omega, by simp [muxG]; omega⟩
      | 1 => exact ⟨by simp [muxG]; omega, by simp [muxG]; omega⟩
      | 2 => exact ⟨by simp [muxG], by simp [muxG]⟩
      | k + 3 => omega
  · simp only [List.length_append, muxG, List.length_cons, List.length_nil, hlenR, hlenK]
    have hres_len : resC.1.length = c.1.length := hresC.1
    have h1 : m * (2 * B - 1) ≤ 2 * (B * m) := by
      have : m * (2 * B - 1) ≤ m * (2 * B) := Nat.mul_le_mul_left m (by omega)
      have hmul : m * (2 * B) = 2 * (B * m) := by ring
      omega
    have h2 : 2 * (m - 1) + 1 ≤ 2 * m := by omega
    omega
  · intro x i hi
    dsimp only
    set w0 : List Bool := List.ofFn fun j : Fin L => x j.val
    have hw0_len : w0.length = L := List.length_ofFn
    have hw0_get : ∀ k, k < L → w0[k]?.getD false = x k := by
      intro k hk
      dsimp only [w0]
      rw [List.getElem?_ofFn, dif_pos hk]
      rfl
    rw [List.foldl_append, List.foldl_append, List.foldl_append]
    set w1 := gsR.foldl stepGate w0
    have hw1_len : w1.length = L + gsR.length := by rw [foldl_stepGate_length, hw0_len]
    set w2 := gsK.foldl stepGate w1
    have hw2_len : w2.length = base3 := by rw [foldl_stepGate_length, hw1_len]
    set w3 := resC.1.foldl stepGate w2
    have hw3_len : w3.length = base4 := by rw [foldl_stepGate_length, hw2_len]
    have hi_w0 : ∀ a : Fin B, w0[B * m + a.val]?.getD false = true ↔ a = i := fun a => by
      rw [hw0_get (B * m + a.val) (by dsimp [L]; have := a.isLt; omega)]
      exact hi a
    have hrow_w1 : ∀ j : Fin m, w1[rowWires j]?.getD false = x (i.val * m + j.val) := fun j => by
      rw [hevalR w0 hw0_len i hi_w0 j j.isLt]
      have ha : i.val + 1 ≤ B := i.isLt
      have h1 : i.val * m + j.val < (i.val + 1) * m := by
        have : (i.val + 1) * m = i.val * m + m := by ring
        have := j.isLt; omega
      have h2 : (i.val + 1) * m ≤ B * m := Nat.mul_le_mul_right m ha
      exact hw0_get (i.val * m + j.val) (by dsimp [L]; omega)
    set y : List Bool := List.ofFn fun j : Fin m => x (i.val * m + j.val)
    have hy_len : y.length = m := List.length_ofFn
    have hagreeC : ∀ j : Fin m, w2[rowWires j]?.getD false = y[j.val]?.getD false := fun j => by
      rw [foldl_stepGate_getElem?_lt gsK w1 _ (by rw [hw1_len]; exact hrow_lt j), hrow_w1 j]
      dsimp only [y]
      rw [List.getElem?_ofFn, dif_pos j.isLt]
      rfl
    have hevalC : w3[resC.2]?.getD false = (c.1.foldl stepGate y)[c.2]?.getD false :=
      hresC.2.2.2 w2 y hw2_len hy_len hagreeC
    have hw3_mode : w3[modeWire]?.getD false = x (B * m + B + m) := by
      have hm_lt : modeWire < L := by dsimp [modeWire, L]; omega
      rw [foldl_stepGate_getElem?_lt resC.1 w2 _ (by rw [hw2_len]; dsimp [base3]; omega),
          foldl_stepGate_getElem?_lt gsK w1 _ (by rw [hw1_len]; omega),
          foldl_stepGate_getElem?_lt gsR w0 _ (by rw [hw0_len]; omega)]
      exact hw0_get modeWire hm_lt
    have hw3_look : w3[lookupWire]?.getD false = w2[lookupWire]?.getD false := by
      rw [foldl_stepGate_getElem?_lt resC.1 w2 _ (by rw [hw2_len]; dsimp [base3]; omega)]
    -- Evaluate the 3-gate mode MUX
    set mbit := x (B * m + B + m)
    set cbit := (c.1.foldl stepGate y)[c.2]?.getD false
    set lbit := w2[lookupWire]?.getD false
    have hmux_eval : (muxG.foldl stepGate w3)[base4 + 2]?.getD false =
        if mbit then cbit else lbit := by
      have hg1 : stepGate w3 (fun u v => u && v, modeWire, resC.2) = w3 ++ [mbit && cbit] := by
        unfold stepGate; dsimp only; rw [hw3_mode, hevalC]
      have hg2 : stepGate (w3 ++ [mbit && cbit]) (fun u v => !u && v, modeWire, lookupWire) =
          w3 ++ [mbit && cbit, !mbit && lbit] := by
        unfold stepGate; dsimp only
        rw [getElem?_append_singleton_lt w3 _ modeWire (by rw [hw3_len]; dsimp [modeWire, base4, base3, L]; omega),
            getElem?_append_singleton_lt w3 _ lookupWire (by rw [hw3_len]; dsimp [base4, base3]; omega),
            hw3_mode, hw3_look, List.append_assoc]
        rfl
      have hg3 : stepGate (w3 ++ [mbit && cbit, !mbit && lbit]) (fun u v => u || v, base4, base4 + 1) =
          w3 ++ [mbit && cbit, !mbit && lbit, (mbit && cbit) || (!mbit && lbit)] := by
        unfold stepGate; dsimp only
        have ha' : (w3 ++ [mbit && cbit, !mbit && lbit])[base4]? = some (mbit && cbit) := by
          rw [List.getElem?_append_right (by omega), hw3_len]; simp
        have hb' : (w3 ++ [mbit && cbit, !mbit && lbit])[base4 + 1]? = some (!mbit && lbit) := by
          rw [List.getElem?_append_right (by omega)]
          have : base4 + 1 - w3.length = 1 := by omega
          simp [this]
        rw [ha', hb', List.append_assoc]
        rfl
      simp only [muxG, List.foldl_cons, List.foldl_nil]
      rw [hg1, hg2, hg3, List.getElem?_append_right (by omega)]
      have hsub : base4 + 2 - w3.length = 2 := by omega
      simp only [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      cases mbit <;> simp
    change (mbit = true → ((muxG.foldl stepGate w3)[base4 + 2]?.getD false = true ↔ P y)) ∧
      (∀ j : Fin m, mbit = false → (∀ b : Fin m, x (B * m + B + b.val) = true ↔ b = j) →
        (muxG.foldl stepGate w3)[base4 + 2]?.getD false = x (i.val * m + j.val))
    rw [hmux_eval]
    constructor
    · intro hmode
      simp only [mbit, hmode, ↓reduceIte]
      exact hP y hy_len
    · intro j hmode hj
      simp only [mbit, hmode, Bool.false_eq_true, ↓reduceIte]
      dsimp only [lbit, w2]
      rw [hevalK w1 hw1_len]
      have hw1_col : ∀ b : Fin m, w1[colSel b]?.getD false = x (B * m + B + b.val) := fun b => by
        dsimp only [colSel]
        rw [foldl_stepGate_getElem?_lt gsR w0 _ (by rw [hw0_len]; dsimp [L]; have := b.isLt; omega)]
        exact hw0_get (B * m + B + b.val) (by dsimp [L]; have := b.isLt; omega)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨b, _, hsb, hvb⟩
        rw [hw1_col] at hsb
        have hbj : b = j := (hj b).mp hsb
        subst hbj
        rwa [hrow_w1] at hvb
      · intro hxj
        refine ⟨j, by have := j.isLt; omega, ?_, ?_⟩
        · rw [hw1_col]; exact (hj j).mpr rfl
        · rwa [hrow_w1]
