import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R2

/-!
Proof of `ComplexityTheory.P_ne_NP.R3.H3.R2.H3`:
Compile a two-seed test by expanding both subtrees `T d x` and `T d y` in a fixed
context `l, r` and feeding `l ++ (T d x ++ T d y) ++ r` into the circuit `c`.
Total size is `≤ 2 + 2^(d+1) * (2 * L * n^8) + c.1.length ≤ 2^(3 * n)` for `n ≥ 156`.
-/

namespace Proof_R3_H3_R2_H3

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
      unfold stepGate remapGate
      dsimp only
      rw [hbit]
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
    intro u t hu
    dsimp only [f]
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

private lemma build_eval_G {n : ℕ} (L : ℕ)
    (sub : Fin (2 * L) → Circ)
    (hsub_ok : ∀ i, (sub i).2 < L + (sub i).1.length ∧ validFrom L (sub i).1)
    (hsub_len : ∀ i, (sub i).1.length ≤ n ^ 8)
    (base : ℕ) (inp : Fin L → ℕ) (hinp : ∀ j, inp j < base) :
    ∀ t : ℕ, t ≤ 2 * L →
      ∃ (gs : List Gate) (outs : Fin t → ℕ),
        gs.length ≤ t * n ^ 8 ∧
        validFrom base gs ∧
        (∀ i : Fin t, outs i < base + gs.length) ∧
        ∀ (w v : List Bool), w.length = base → v.length = L →
          (∀ j : Fin L, w[inp j]?.getD false = v[j.val]?.getD false) →
          ∀ (i : Fin t) (hi : i.val < 2 * L),
            (gs.foldl stepGate w)[outs i]?.getD false =
              ((sub ⟨i.val, hi⟩).1.foldl stepGate v)[(sub ⟨i.val, hi⟩).2]?.getD false := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨[], fun i => Fin.elim0 i, by simp, fun i hi => by simp at hi,
      fun i => Fin.elim0 i, fun _ _ _ _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    obtain ⟨gs1, outs1, hlen1, hval1, hout1, heval1⟩ := ih (by omega)
    let idx : Fin (2 * L) := ⟨t, by omega⟩
    let res := appendBitCirc L (base + gs1.length) inp (sub idx)
    have hres := appendBitCirc_spec L (base + gs1.length) inp
      (fun j => by have := hinp j; omega) (sub idx) (hsub_ok idx).1 (hsub_ok idx).2
    refine ⟨gs1 ++ res.1, fun i => if h : i.val < t then outs1 ⟨i.val, h⟩ else res.2, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hres.1]
      have hlen_t := hsub_len idx
      have : (t + 1) * n ^ 8 = t * n ^ 8 + n ^ 8 := by ring
      omega
    · exact validFrom_append hval1 hres.2.2.1
    · intro i
      dsimp only
      split_ifs with h
      · have := hout1 ⟨i.val, h⟩
        rw [List.length_append]; omega
      · have h1 := hres.1; have h2 := hres.2.1; rw [List.length_append]; dsimp only [res] at *; omega
    · intro w v hw hv hagree i hi
      rw [List.foldl_append]
      set w1 := gs1.foldl stepGate w
      have hw1_len : w1.length = base + gs1.length := by rw [foldl_stepGate_length, hw]
      dsimp only
      split_ifs with h
      · rw [foldl_stepGate_getElem?_lt res.1 w1 _ (by rw [hw1_len]; exact hout1 ⟨i.val, h⟩)]
        exact heval1 w v hw hv hagree ⟨i.val, h⟩ hi
      · have hieq : i.val = t := by omega
        have hagree1 : ∀ j : Fin L, w1[inp j]?.getD false = v[j.val]?.getD false := by
          intro j
          rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; exact hinp j)]
          exact hagree j
        have hev := hres.2.2.2 w1 v hw1_len hv hagree1
        have hfin : (⟨i.val, hi⟩ : Fin (2 * L)) = idx := Fin.ext hieq
        rw [hfin]
        exact hev

private lemma tree_length {α : Type*} (G : (Bool × α) → (Bool × α) × (Bool × α)) :
    ∀ (d : ℕ) (s : Bool × α),
      ((Nat.rec (motive := fun _ => (Bool × α) → List Bool) (fun s => [s.1])
        (fun _ t s => t (G s).1 ++ t (G s).2) d s) : List Bool).length = 2 ^ d := by
  intro d
  induction d with
  | zero => intro s; simp
  | succ d ih =>
    intro s
    simp only [List.length_append, ih, pow_succ]
    ring

private lemma fourteen_mul_le_two_pow : ∀ k : ℕ, 7 ≤ k → 14 * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h7 : k < 7
    · have hk6 : k = 6 := by omega
      subst hk6
      decide
    · have hih := ih (by omega)
      have hpos : 14 ≤ 2 ^ k := by omega
      rw [pow_succ]
      omega

private lemma four_mul_pow_ten_le_two_pow (n : ℕ) (hn : 156 ≤ n) : 4 * n ^ 10 ≤ 2 ^ n := by
  set k := n / 11
  have hk14 : 14 ≤ k := by omega
  have hn_le : n ≤ 12 * k := by omega
  have h14 : 14 * k ≤ 2 ^ k := fourteen_mul_le_two_pow k (by omega)
  have hnk : n ≤ 2 ^ k := by omega
  have hpow : n ^ 11 ≤ (2 ^ k) ^ 11 := Nat.pow_le_pow_left hnk 11
  rw [← pow_mul] at hpow
  have h4n : 4 * n ^ 10 ≤ n ^ 11 := by
    have : 4 * n ^ 10 ≤ n * n ^ 10 := Nat.mul_le_mul_right _ (by omega)
    simpa [pow_succ, Nat.mul_comm] using this
  exact le_trans (le_trans h4n hpow) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma sub_two_pow_lt {d x : ℕ} (h : x < 2 ^ (d + 1)) : x - 2 ^ d < 2 ^ d := by
  rw [pow_succ] at h; omega

private lemma build_expand_tree {n : ℕ}
    (G : (Bool × (Fin (n ^ 2) → Bool)) → (Bool × (Fin (n ^ 2) → Bool)) × (Bool × (Fin (n ^ 2) → Bool)))
    (sub : Fin (2 * (n ^ 2 + 1)) → Circ)
    (hsub_ok : ∀ i, (sub i).2 < (n ^ 2 + 1) + (sub i).1.length ∧ validFrom (n ^ 2 + 1) (sub i).1)
    (hsub_len : ∀ i, (sub i).1.length ≤ n ^ 8)
    (hsub_eval : ∀ (i : Fin (2 * (n ^ 2 + 1))) (s : Bool × (Fin (n ^ 2) → Bool)),
      ((sub i).1.foldl stepGate (s.1 :: List.ofFn s.2))[(sub i).2]?.getD false =
        ((G s).1.1 :: List.ofFn (G s).1.2 ++ ((G s).2.1 :: List.ofFn (G s).2.2))[i.val]?.getD false) :
    ∀ (d base : ℕ) (inp : Fin (n ^ 2 + 1) → ℕ),
      (∀ j, inp j < base) →
      ∃ (gs : List Gate) (outs : Fin (2 ^ d) → ℕ),
        gs.length ≤ (2 ^ d - 1) * (2 * (n ^ 2 + 1) * n ^ 8) ∧
        validFrom base gs ∧
        (∀ i : Fin (2 ^ d), outs i < base + gs.length) ∧
        ∀ (w : List Bool) (s : Bool × (Fin (n ^ 2) → Bool)),
          w.length = base →
          (∀ j : Fin (n ^ 2 + 1), w[inp j]?.getD false = (s.1 :: List.ofFn s.2)[j.val]?.getD false) →
          ∀ i : Fin (2 ^ d),
            (gs.foldl stepGate w)[outs i]?.getD false =
              (Nat.rec (motive := fun _ => (Bool × (Fin (n ^ 2) → Bool)) → List Bool)
                (fun s => [s.1]) (fun _ t s => t (G s).1 ++ t (G s).2) d s)[i.val]?.getD false := by
  intro d
  induction d with
  | zero =>
    intro base inp hinp
    refine ⟨[], fun _ => inp ⟨0, by omega⟩, by simp, fun i hi => by simp at hi,
      fun _ => by simpa using hinp ⟨0, by omega⟩, fun w s _ hagree i => ?_⟩
    have hi0 : i.val = 0 := by have := i.isLt; omega
    simp only [List.foldl_nil, hi0]
    simpa using hagree ⟨0, by omega⟩
  | succ d ih =>
    intro base inp hinp
    let L := n ^ 2 + 1
    obtain ⟨gsG, outsG, hlenG, hvalG, houtG, hevalG⟩ :=
      build_eval_G L sub hsub_ok hsub_len base inp hinp (2 * L) le_rfl
    let outL : Fin L → ℕ := fun j => outsG ⟨j.val, by have := j.isLt; omega⟩
    let outR : Fin L → ℕ := fun j => outsG ⟨L + j.val, by have := j.isLt; omega⟩
    obtain ⟨gs1, outs1, hlen1, hval1, hout1, heval1⟩ :=
      ih (base + gsG.length) outL (fun j => houtG ⟨j.val, by have := j.isLt; omega⟩)
    obtain ⟨gs2, outs2, hlen2, hval2, hout2, heval2⟩ :=
      ih (base + gsG.length + gs1.length) outR
        (fun j => by dsimp only [outR]; have := houtG ⟨L + j.val, by have := j.isLt; omega⟩; omega)
    refine ⟨gsG ++ gs1 ++ gs2,
      fun i => if h : i.val < 2 ^ d then outs1 ⟨i.val, h⟩
               else outs2 ⟨i.val - 2 ^ d, sub_two_pow_lt i.isLt⟩,
      ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hpow : 2 ^ (d + 1) - 1 = 1 + (2 ^ d - 1) + (2 ^ d - 1) := by
        rw [pow_succ]; omega
      rw [hpow]
      have hmul : (1 + (2 ^ d - 1) + (2 ^ d - 1)) * (2 * (n ^ 2 + 1) * n ^ 8) =
          2 * (n ^ 2 + 1) * n ^ 8 + (2 ^ d - 1) * (2 * (n ^ 2 + 1) * n ^ 8) +
          (2 ^ d - 1) * (2 * (n ^ 2 + 1) * n ^ 8) := by ring
      dsimp only [L] at hlenG
      omega
    · have h12 := validFrom_append hvalG hval1
      apply validFrom_append h12
      simpa [List.length_append, Nat.add_assoc] using hval2
    · intro i
      dsimp only
      split_ifs with h
      · have := hout1 ⟨i.val, h⟩
        simp only [List.length_append]; omega
      · have := hout2 ⟨i.val - 2 ^ d, sub_two_pow_lt i.isLt⟩
        simp only [List.length_append]; omega
    · intro w s hw hagree i
      rw [List.foldl_append, List.foldl_append]
      set wG := gsG.foldl stepGate w
      have hwG_len : wG.length = base + gsG.length := by rw [foldl_stepGate_length, hw]
      set w1 := gs1.foldl stepGate wG
      have hw1_len : w1.length = base + gsG.length + gs1.length := by
        rw [foldl_stepGate_length, hwG_len]
      have henc_s : (s.1 :: List.ofFn s.2).length = L := by simp [L]
      have hagreeL : ∀ j : Fin L, wG[outL j]?.getD false = ((G s).1.1 :: List.ofFn (G s).1.2)[j.val]?.getD false := by
        intro j
        have hev := hevalG w (s.1 :: List.ofFn s.2) hw henc_s hagree
          ⟨j.val, by have := j.isLt; omega⟩ (by have := j.isLt; omega)
        rw [hev, hsub_eval ⟨j.val, by have := j.isLt; omega⟩ s]
        rw [List.getElem?_append_left (by simp [L]; have := j.isLt; omega)]
      have hagreeR : ∀ j : Fin L, w1[outR j]?.getD false = ((G s).2.1 :: List.ofFn (G s).2.2)[j.val]?.getD false := by
        intro j
        rw [foldl_stepGate_getElem?_lt gs1 wG _ (by rw [hwG_len]; exact houtG ⟨L + j.val, by have := j.isLt; omega⟩)]
        have hev := hevalG w (s.1 :: List.ofFn s.2) hw henc_s hagree
          ⟨L + j.val, by have := j.isLt; omega⟩ (by have := j.isLt; omega)
        rw [hev, hsub_eval ⟨L + j.val, by have := j.isLt; omega⟩ s]
        rw [List.getElem?_append_right (by simp [L])]
        have hsubL : L + j.val - ((G s).1.1 :: List.ofFn (G s).1.2).length = j.val := by
          simp [L]
        rw [hsubL]
      dsimp only
      split_ifs with h
      · rw [foldl_stepGate_getElem?_lt gs2 w1 _ (by rw [hw1_len]; exact hout1 ⟨i.val, h⟩)]
        rw [heval1 wG (G s).1 hwG_len hagreeL ⟨i.val, h⟩]
        rw [List.getElem?_append_left (by rw [tree_length]; exact h)]
      · rw [heval2 w1 (G s).2 hw1_len hagreeR ⟨i.val - 2 ^ d, sub_two_pow_lt i.isLt⟩]
        rw [List.getElem?_append_right (by rw [tree_length]; omega)]
        rw [tree_length]

end Proof_R3_H3_R2_H3

open Proof_R3_H3_R2_H3

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H3 := by
  refine ⟨156, fun n hn => ?_⟩
  set L := n ^ 2 + 1
  have hn_pos : 0 < n := by omega
  dsimp only
  intro G hG c hc hc_len d l r hlr
  let sub : Fin (2 * L) → Circ := fun i => Classical.choose (hG i)
  have hsub : ∀ i : Fin (2 * L),
      ((sub i).2 < L + (sub i).1.length ∧ validFrom L (sub i).1) ∧
      (sub i).1.length ≤ n ^ 8 ∧
      ∀ s : Bool × (Fin (n ^ 2) → Bool),
        ((sub i).1.foldl stepGate (s.1 :: List.ofFn s.2))[(sub i).2]?.getD false =
          ((G s).1.1 :: List.ofFn (G s).1.2 ++ ((G s).2.1 :: List.ofFn (G s).2.2))[i.val]?.getD false :=
    fun i => Classical.choose_spec (hG i)
  let gConst : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  have hgConst_val : validFrom (2 * L) gConst := by
    intro i hi
    match i with
    | 0 => exact ⟨by simp [gConst, L], by simp [gConst, L]⟩
    | 1 => exact ⟨by simp [gConst, L], by simp [gConst, L]⟩
    | k + 2 => simp [gConst] at hi
  obtain ⟨gsX, outsX, hlenX, hvalX, houtX, hevalX⟩ :=
    build_expand_tree G sub (fun i => (hsub i).1) (fun i => (hsub i).2.1) (fun i => (hsub i).2.2)
      d (2 * L + 2) (fun j => j.val) (fun j => by have := j.isLt; omega)
  obtain ⟨gsY, outsY, hlenY, hvalY, houtY, hevalY⟩ :=
    build_expand_tree G sub (fun i => (hsub i).1) (fun i => (hsub i).2.1) (fun i => (hsub i).2.2)
      d (2 * L + 2 + gsX.length) (fun j => L + j.val) (fun j => by have := j.isLt; omega)
  let inpC : Fin (2 ^ n) → ℕ := fun i =>
    if h1 : i.val < l.length then
      if l[i.val]?.getD false then 2 * L + 1 else 2 * L
    else if h2 : i.val < l.length + 2 ^ d then
      outsX ⟨i.val - l.length, by omega⟩
    else if h3 : i.val < l.length + 2 ^ (d + 1) then
      outsY ⟨i.val - (l.length + 2 ^ d), by rw [pow_succ] at h3; omega⟩
    else
      if r[i.val - (l.length + 2 ^ (d + 1))]?.getD false then 2 * L + 1 else 2 * L
  have hinpC : ∀ i : Fin (2 ^ n), inpC i < 2 * L + 2 + gsX.length + gsY.length := by
    intro i
    dsimp only [inpC]
    split_ifs with h1 _ h2 h3 _
    · omega
    · omega
    · have := houtX ⟨i.val - l.length, by omega⟩; omega
    · have := houtY ⟨i.val - (l.length + 2 ^ d), by rw [pow_succ] at h3; omega⟩; omega
    · omega
    · omega
  let resC := appendBitCirc (2 ^ n) (2 * L + 2 + gsX.length + gsY.length) inpC c
  have hresC := appendBitCirc_spec (2 ^ n) (2 * L + 2 + gsX.length + gsY.length) inpC hinpC
    c hc.1 hc.2
  refine ⟨(gConst ++ gsX ++ gsY ++ resC.1, resC.2), ?_, ?_, ?_⟩
  · constructor
    · have h1 := hresC.1
      have h2 := hresC.2.1
      dsimp only [resC] at h1 h2 ⊢
      simp only [List.length_append, gConst, List.length_cons, List.length_nil] at h1 h2 ⊢
      omega
    · have h1 := validFrom_append hgConst_val (by simpa [gConst] using hvalX)
      have hlen2 : 2 * L + (gConst ++ gsX).length = 2 * L + 2 + gsX.length := by
        simp [gConst]; omega
      have h2 := validFrom_append h1 (by rw [hlen2]; exact hvalY)
      apply validFrom_append h2
      have hlen3 : 2 * L + (gConst ++ gsX ++ gsY).length = 2 * L + 2 + gsX.length + gsY.length := by
        simp [gConst]; omega
      rw [hlen3]
      exact hresC.2.2.1
  · simp only [List.length_append, gConst, List.length_cons, List.length_nil]
    have hres_len : resC.1.length = c.1.length := hresC.1
    have hc_le : c.1.length ≤ 2 ^ (2 * n) := by
      have h1 : c.1.length ^ 10 ≤ (2 ^ (2 * n)) ^ 10 := by
        rw [← pow_mul]
        exact le_trans hc_len (Nat.pow_le_pow_right (by decide) (by omega))
      by_contra hgt
      push_neg at hgt
      have h2 : (2 ^ (2 * n)) ^ 10 < c.1.length ^ 10 := Nat.pow_lt_pow_left hgt (by omega)
      omega
    have h2d : 2 ^ (d + 1) ≤ 2 ^ n := by omega
    have hL_le : 2 * L * n ^ 8 ≤ 2 ^ n := by
      have hL2 : L ≤ 2 * n ^ 2 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn_pos; omega
      have h4 : 2 * L * n ^ 8 ≤ 4 * n ^ 10 := by
        calc 2 * L * n ^ 8 ≤ 2 * (2 * n ^ 2) * n ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hL2)
          _ = 4 * n ^ 10 := by ring
      exact le_trans h4 (four_mul_pow_ten_le_two_pow n hn)
    have hXY : gsX.length + gsY.length ≤ 2 ^ (2 * n) := by
      have hsum : (2 ^ d - 1) + (2 ^ d - 1) ≤ 2 ^ (d + 1) := by rw [pow_succ]; omega
      have h1 : gsX.length + gsY.length ≤ 2 ^ (d + 1) * (2 * L * n ^ 8) := by
        calc gsX.length + gsY.length
            ≤ (2 ^ d - 1) * (2 * L * n ^ 8) + (2 ^ d - 1) * (2 * L * n ^ 8) := Nat.add_le_add hlenX hlenY
          _ = ((2 ^ d - 1) + (2 ^ d - 1)) * (2 * L * n ^ 8) := by ring
          _ ≤ 2 ^ (d + 1) * (2 * L * n ^ 8) := Nat.mul_le_mul_right _ hsum
      have h2 : 2 ^ (d + 1) * (2 * L * n ^ 8) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h2d hL_le
      have h3 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      omega
    have h3n : 2 + 2 ^ (2 * n) + 2 ^ (2 * n) ≤ 2 ^ (3 * n) := by
      have hpow : 2 ^ (3 * n) = 2 ^ n * 2 ^ (2 * n) := by rw [← pow_add]; congr 1; omega
      have h4 : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ 2 (by decide)
      rw [hpow]
      nlinarith
    omega
  · intro x y
    dsimp only
    rw [List.foldl_append, List.foldl_append, List.foldl_append]
    set w0 := (x.1 :: List.ofFn x.2) ++ (y.1 :: List.ofFn y.2)
    have hx_len : (x.1 :: List.ofFn x.2).length = L := by simp [L]
    have hy_len : (y.1 :: List.ofFn y.2).length = L := by simp [L]
    have hw0_len : w0.length = 2 * L := by simp [w0, hx_len, hy_len]; omega
    set wC := gConst.foldl stepGate w0
    have hwC_eq : wC = w0 ++ [false, true] := by
      simp [wC, gConst, stepGate, List.append_assoc]
    have hwC_len : wC.length = 2 * L + 2 := by rw [hwC_eq, List.length_append, hw0_len]; rfl
    set wX := gsX.foldl stepGate wC
    have hwX_len : wX.length = 2 * L + 2 + gsX.length := by rw [foldl_stepGate_length, hwC_len]
    set wY := gsY.foldl stepGate wX
    have hwY_len : wY.length = 2 * L + 2 + gsX.length + gsY.length := by
      rw [foldl_stepGate_length, hwX_len]
    have hagreeX : ∀ j : Fin L, wC[j.val]?.getD false = (x.1 :: List.ofFn x.2)[j.val]?.getD false := by
      intro j
      rw [hwC_eq, List.getElem?_append_left (by rw [hw0_len]; have := j.isLt; omega)]
      rw [List.getElem?_append_left (by rw [hx_len]; exact j.isLt)]
    have hagreeY : ∀ j : Fin L, wX[L + j.val]?.getD false = (y.1 :: List.ofFn y.2)[j.val]?.getD false := by
      intro j
      rw [foldl_stepGate_getElem?_lt gsX wC _ (by rw [hwC_len]; have := j.isLt; omega)]
      rw [hwC_eq, List.getElem?_append_left (by rw [hw0_len]; have := j.isLt; omega)]
      rw [List.getElem?_append_right (by rw [hx_len]; omega)]
      have : L + j.val - (x.1 :: List.ofFn x.2).length = j.val := by rw [hx_len]; omega
      rw [this]
    set Tx := Nat.rec (motive := fun _ => (Bool × (Fin (n ^ 2) → Bool)) → List Bool)
      (fun s => [s.1]) (fun _ t s => t (G s).1 ++ t (G s).2) d x
    set Ty := Nat.rec (motive := fun _ => (Bool × (Fin (n ^ 2) → Bool)) → List Bool)
      (fun s => [s.1]) (fun _ t s => t (G s).1 ++ t (G s).2) d y
    have hTx_len : Tx.length = 2 ^ d := tree_length G d x
    have hTy_len : Ty.length = 2 ^ d := tree_length G d y
    set full := l ++ (Tx ++ Ty) ++ r
    have hfull_len : full.length = 2 ^ n := by
      simp only [full, List.length_append, hTx_len, hTy_len]
      have : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; ring
      omega
    have hfalse_wY : wY[2 * L]?.getD false = false := by
      rw [foldl_stepGate_getElem?_lt gsY wX _ (by rw [hwX_len]; omega),
          foldl_stepGate_getElem?_lt gsX wC _ (by rw [hwC_len]; omega),
          hwC_eq, List.getElem?_append_right (by rw [hw0_len])]
      simp [hw0_len]
    have htrue_wY : wY[2 * L + 1]?.getD false = true := by
      rw [foldl_stepGate_getElem?_lt gsY wX _ (by rw [hwX_len]; omega),
          foldl_stepGate_getElem?_lt gsX wC _ (by rw [hwC_len]; omega),
          hwC_eq, List.getElem?_append_right (by rw [hw0_len]; omega)]
      have : 2 * L + 1 - w0.length = 1 := by omega
      simp [this]
    have hagreeC : ∀ i : Fin (2 ^ n), wY[inpC i]?.getD false = full[i.val]?.getD false := by
      intro i
      dsimp only [inpC]
      split_ifs with h1 hb1 h2 h3 hb2
      · rw [htrue_wY]
        dsimp only [full]
        rw [List.getElem?_append_left (by simp [List.length_append]; omega),
            List.getElem?_append_left h1]
        exact hb1.symm
      · rw [hfalse_wY]
        dsimp only [full]
        rw [List.getElem?_append_left (by simp [List.length_append]; omega),
            List.getElem?_append_left h1]
        cases h : l[i.val]?.getD false
        · rfl
        · exact (hb1 h).elim
      · rw [foldl_stepGate_getElem?_lt gsY wX _ (by rw [hwX_len]; exact houtX ⟨i.val - l.length, by omega⟩)]
        rw [hevalX wC x hwC_len hagreeX ⟨i.val - l.length, by omega⟩]
        dsimp only [full]
        rw [List.getElem?_append_left (by simp [List.length_append, hTx_len, hTy_len]; omega),
            List.getElem?_append_right (by omega),
            List.getElem?_append_left (by rw [hTx_len]; omega)]
      · rw [hevalY wX y hwX_len hagreeY ⟨i.val - (l.length + 2 ^ d), by rw [pow_succ] at h3; omega⟩]
        dsimp only [full]
        have hlt_lr : i.val < (l ++ (Tx ++ Ty)).length := by
          simp only [List.length_append, hTx_len, hTy_len]; rw [pow_succ] at h3; omega
        rw [List.getElem?_append_left hlt_lr,
            List.getElem?_append_right (by omega),
            List.getElem?_append_right (by rw [hTx_len]; omega)]
        have hsub : i.val - l.length - Tx.length = i.val - (l.length + 2 ^ d) := by
          rw [hTx_len]; omega
        rw [hsub]
      · rw [htrue_wY]
        dsimp only [full]
        have hge : (l ++ (Tx ++ Ty)).length ≤ i.val := by
          simp only [List.length_append, hTx_len, hTy_len]; rw [pow_succ] at h3; omega
        rw [List.getElem?_append_right hge]
        have hsub : i.val - (l ++ (Tx ++ Ty)).length = i.val - (l.length + 2 ^ (d + 1)) := by
          simp only [List.length_append, hTx_len, hTy_len]; rw [pow_succ]; omega
        rw [hsub]
        exact hb2.symm
      · rw [hfalse_wY]
        dsimp only [full]
        have hge : (l ++ (Tx ++ Ty)).length ≤ i.val := by
          simp only [List.length_append, hTx_len, hTy_len]; rw [pow_succ] at h3; omega
        rw [List.getElem?_append_right hge]
        have hsub : i.val - (l ++ (Tx ++ Ty)).length = i.val - (l.length + 2 ^ (d + 1)) := by
          simp only [List.length_append, hTx_len, hTy_len]; rw [pow_succ]; omega
        rw [hsub]
        cases h : r[i.val - (l.length + 2 ^ (d + 1))]?.getD false
        · rfl
        · exact (hb2 h).elim
    exact hresC.2.2.2 wY full hwY_len hfull_len hagreeC

