import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R2

/-!
Proof of `ComplexityTheory.P_ne_NP.R3.H3.R2.H2`:
Path compilation for a binary seed tree with fixed root seed `s`.
Given input bits `x` of length `n = q * m`, the circuit initializes `L = n^2 + 1`
constant wires to `enc s`, then performs `n` layers: each layer evaluates all `2 * L`
bit-circuits of `G` on the current `L` seed wires and uses `L` 3-gate 2-to-1
multiplexers controlled by input wire `x[k]` to select either `(G s_k).1` or `(G s_k).2`.
Total size is `≤ L + n * (2 * L * n^8 + 3 * L) ≤ 12 * n^11 ≤ 2^m / (10 * n)` for large `m`.
-/

namespace Proof_R3_H3_R2_H2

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

private lemma bits_foldl_shift (l : List Bool) (a : ℕ) :
    l.foldl (fun acc b => 2 * acc + cond b 1 0) a =
      a * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + cond b 1 0) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * a + cond b 1 0), ih (cond b 1 0), pow_succ]
    ring

private lemma bits_foldl_lt (l : List Bool) :
    l.foldl (fun acc b => 2 * acc + cond b 1 0) 0 < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [bits_foldl_shift, pow_succ]
    cases b <;> simp <;> omega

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

private def pathSeed {S : Type*} (G : S → S × S) : S → List Bool → S
  | s, [] => s
  | s, b :: rest => pathSeed G (if b then (G s).2 else (G s).1) rest

private lemma pathSeed_append {S : Type*} (G : S → S × S) (s : S) (xs ys : List Bool) :
    pathSeed G s (xs ++ ys) = pathSeed G (pathSeed G s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, pathSeed]
    exact ih _

private lemma tree_getElem?_eq_pathSeed {n : ℕ}
    (G : (Bool × (Fin (n ^ 2) → Bool)) → (Bool × (Fin (n ^ 2) → Bool)) × (Bool × (Fin (n ^ 2) → Bool))) :
    ∀ (d : ℕ) (s : Bool × (Fin (n ^ 2) → Bool)) (x : List Bool), x.length = d →
      ((Nat.rec (motive := fun _ => (Bool × (Fin (n ^ 2) → Bool)) → List Bool) (fun s => [s.1])
        (fun _ t s => t (G s).1 ++ t (G s).2) d s)[x.foldl (fun a b => 2 * a + cond b 1 0) 0]?.getD false) =
      (pathSeed G s x).1 := by
  intro d
  induction d with
  | zero =>
    intro s x hx
    cases x with
    | nil => rfl
    | cons _ _ => simp at hx
  | succ d ih =>
    intro s x hx
    cases x with
    | nil => simp at hx
    | cons b rest =>
      simp only [List.length_cons] at hx
      have hrest : rest.length = d := by omega
      simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add, pathSeed]
      rw [bits_foldl_shift, hrest]
      have hlt : rest.foldl (fun acc c => 2 * acc + cond c 1 0) 0 < 2 ^ d := by
        simpa [hrest] using bits_foldl_lt rest
      cases b
      · simp only [cond_false, Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [tree_length]; exact hlt)]
        exact ih (G s).1 rest hrest
      · simp only [cond_true, Nat.one_mul, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [tree_length]; omega)]
        have hsub : 2 ^ d + rest.foldl (fun acc c => 2 * acc + cond c 1 0) 0 -
            (Nat.rec (motive := fun _ => (Bool × (Fin (n ^ 2) → Bool)) → List Bool)
              (fun s => [s.1]) (fun _ t s => t (G s).1 ++ t (G s).2) d (G s).1).length =
            rest.foldl (fun acc c => 2 * acc + cond c 1 0) 0 := by
          rw [tree_length]; omega
        rw [hsub]
        exact ih (G s).2 rest hrest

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

private lemma pow_thirteen_le_two_pow (m : ℕ) (hm : 156 ≤ m) : m ^ 13 ≤ 2 ^ m := by
  set k := m / 13
  have hk12 : 12 ≤ k := by omega
  have hm_le : m ≤ 14 * k := by omega
  have h14 : 14 * k ≤ 2 ^ k := fourteen_mul_le_two_pow k (by omega)
  have hmk : m ≤ 2 ^ k := le_trans hm_le h14
  have hpow : m ^ 13 ≤ (2 ^ k) ^ 13 := Nat.pow_le_pow_left hmk 13
  rw [← pow_mul] at hpow
  exact le_trans hpow (Nat.pow_le_pow_right (by decide) (by omega))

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

private lemma build_eval_G {n : ℕ} (L : ℕ) (hL : L = n ^ 2 + 1)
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

private def muxOne (sel a b base : ℕ) : List Gate :=
  [ (fun u v => u && v, sel, b),
    (fun u v => !u && v, sel, a),
    (fun u v => u || v, base, base + 1) ]

private lemma build_mux (L sel : ℕ) (outL outR : Fin L → ℕ) (base : ℕ)
    (hsel : sel < base) (hL_lt : ∀ j, outL j < base) (hR_lt : ∀ j, outR j < base) :
    ∀ t : ℕ, t ≤ L →
      ∃ (gs : List Gate) (outs : Fin t → ℕ),
        gs.length = 3 * t ∧
        validFrom base gs ∧
        (∀ j : Fin t, outs j < base + gs.length) ∧
        ∀ (w : List Bool), w.length = base →
          ∀ (j : Fin t) (hj : j.val < L),
            (gs.foldl stepGate w)[outs j]?.getD false =
              if w[sel]?.getD false then w[outR ⟨j.val, hj⟩]?.getD false
              else w[outL ⟨j.val, hj⟩]?.getD false := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨[], fun i => Fin.elim0 i, rfl, fun i hi => by simp at hi,
      fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    obtain ⟨gs1, outs1, hlen1, hval1, hout1, heval1⟩ := ih (by omega)
    let jt : Fin L := ⟨t, by omega⟩
    let mg := muxOne sel (outL jt) (outR jt) (base + gs1.length)
    refine ⟨gs1 ++ mg, fun j => if h : j.val < t then outs1 ⟨j.val, h⟩ else base + gs1.length + 2,
      ?_, ?_, ?_, ?_⟩
    · simp [List.length_append, hlen1, mg, muxOne]; omega
    · apply validFrom_append hval1
      intro i hi
      simp only [mg, muxOne, List.length_cons, List.length_nil] at hi
      have h1 := hL_lt jt
      have h2 := hR_lt jt
      match i with
      | 0 => exact ⟨by simp [mg, muxOne]; omega, by simp [mg, muxOne]; omega⟩
      | 1 => exact ⟨by simp [mg, muxOne]; omega, by simp [mg, muxOne]; omega⟩
      | 2 => exact ⟨by simp [mg, muxOne], by simp [mg, muxOne]⟩
      | k + 3 => omega
    · intro j
      dsimp only
      split_ifs with h
      · have := hout1 ⟨j.val, h⟩
        rw [List.length_append]; omega
      · simp [List.length_append, mg, muxOne]; omega
    · intro w hw j hj
      rw [List.foldl_append]
      set w1 := gs1.foldl stepGate w
      have hw1_len : w1.length = base + gs1.length := by rw [foldl_stepGate_length, hw]
      dsimp only
      by_cases h : j.val < t
      · rw [dif_pos h, foldl_stepGate_getElem?_lt mg w1 _ (by rw [hw1_len]; exact hout1 ⟨j.val, h⟩)]
        exact heval1 w hw ⟨j.val, h⟩ hj
      · rw [dif_neg h]
        have hjeq : j.val = t := by omega
        have hfin : (⟨j.val, hj⟩ : Fin L) = jt := Fin.ext hjeq
        rw [hfin]
        have ws : w1[sel]?.getD false = w[sel]?.getD false := by
          rw [foldl_stepGate_getElem?_lt gs1 w sel (by rw [hw]; exact hsel)]
        have wa : w1[outL jt]?.getD false = w[outL jt]?.getD false := by
          rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; exact hL_lt jt)]
        have wb : w1[outR jt]?.getD false = w[outR jt]?.getD false := by
          rw [foldl_stepGate_getElem?_lt gs1 w _ (by rw [hw]; exact hR_lt jt)]
        set sbit := w[sel]?.getD false
        set abit := w[outL jt]?.getD false
        set bbit := w[outR jt]?.getD false
        have h1 : stepGate w1 (fun u v => u && v, sel, outR jt) = w1 ++ [sbit && bbit] := by
          unfold stepGate; dsimp only; rw [ws, wb]
        have h2 : stepGate (w1 ++ [sbit && bbit]) (fun u v => !u && v, sel, outL jt) =
            w1 ++ [sbit && bbit, !sbit && abit] := by
          unfold stepGate; dsimp only
          rw [getElem?_append_singleton_lt w1 _ sel (by omega),
              getElem?_append_singleton_lt w1 _ (outL jt) (by have := hL_lt jt; omega),
              ws, wa, List.append_assoc]
          rfl
        have h3 : stepGate (w1 ++ [sbit && bbit, !sbit && abit])
            (fun u v => u || v, base + gs1.length, base + gs1.length + 1) =
            w1 ++ [sbit && bbit, !sbit && abit, (sbit && bbit) || (!sbit && abit)] := by
          unfold stepGate; dsimp only
          have ha' : (w1 ++ [sbit && bbit, !sbit && abit])[base + gs1.length]? = some (sbit && bbit) := by
            rw [List.getElem?_append_right (by omega)]
            have : base + gs1.length - w1.length = 0 := by omega
            simp [this]
          have hb' : (w1 ++ [sbit && bbit, !sbit && abit])[base + gs1.length + 1]? = some (!sbit && abit) := by
            rw [List.getElem?_append_right (by omega)]
            have : base + gs1.length + 1 - w1.length = 1 := by omega
            simp [this]
          rw [ha', hb', List.append_assoc]
          rfl
        simp only [mg, muxOne, List.foldl_cons, List.foldl_nil]
        rw [h1, h2, h3]
        rw [List.getElem?_append_right (by omega)]
        have hsub : base + gs1.length + 2 - w1.length = 2 := by omega
        simp only [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        cases sbit <;> simp

end Proof_R3_H3_R2_H2

open Proof_R3_H3_R2_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H2 := by
  intro q hq
  refine ⟨max 156 (120 * q ^ 12), fun m hm => ?_⟩
  set n := q * m
  have hm156 : 156 ≤ m := le_trans (le_max_left _ _) hm
  have hmq : 120 * q ^ 12 ≤ m := le_trans (le_max_right _ _) hm
  have hn_pos : 0 < n := by
    have : 2 * 156 ≤ q * m := Nat.mul_le_mul hq hm156
    omega
  set L := n ^ 2 + 1
  dsimp only
  intro G hG s₀
  let sub : Fin (2 * L) → Circ := fun i => Classical.choose (hG i)
  have hsub : ∀ i : Fin (2 * L),
      ((sub i).2 < L + (sub i).1.length ∧ validFrom L (sub i).1) ∧
      (sub i).1.length ≤ n ^ 8 ∧
      ∀ s : Bool × (Fin (n ^ 2) → Bool),
        ((sub i).1.foldl stepGate (s.1 :: List.ofFn s.2))[(sub i).2]?.getD false =
          ((G s).1.1 :: List.ofFn (G s).1.2 ++ ((G s).2.1 :: List.ofFn (G s).2.2))[i.val]?.getD false :=
    fun i => Classical.choose_spec (hG i)
  let enc : (Bool × (Fin (n ^ 2) → Bool)) → List Bool := fun s => s.1 :: List.ofFn s.2
  have henc_len : ∀ s, (enc s).length = L := by intro s; simp [enc, L]
  -- Step 0: initialize L constant wires holding enc s₀
  let initGates : List Gate := List.ofFn fun j : Fin L => (fun _ _ => (enc s₀)[j.val]?.getD false, 0, 0)
  have hinit_len : initGates.length = L := List.length_ofFn
  have hinit_val : validFrom n initGates := by
    intro i hi
    simp only [initGates, List.length_ofFn] at hi
    simp only [initGates, List.getElem_ofFn]
    exact ⟨by omega, by omega⟩
  have hinit_eval : ∀ x : List Bool, x.length = n → ∀ j : Fin L,
      (initGates.foldl stepGate x)[n + j.val]?.getD false = (enc s₀)[j.val]?.getD false := by
    intro x hx j
    have hgen : ∀ (bs : List Bool) (w : List Bool) (k : ℕ), k < bs.length →
        ((bs.map (fun b => ((fun _ _ => b, 0, 0) : Gate))).foldl stepGate w)[w.length + k]?.getD false =
          bs[k]?.getD false := by
      intro bs
      induction bs with
      | nil => intro _ k hk; simp at hk
      | cons b rest ih =>
        intro w k hk
        simp only [List.map_cons, List.foldl_cons]
        have hstep : stepGate w (fun _ _ => b, 0, 0) = w ++ [b] := rfl
        rw [hstep]
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
          rw [foldl_stepGate_getElem?_lt _ (w ++ [b]) w.length (by simp)]
          rw [getElem?_append_singleton_eq]
          rfl
        | succ k =>
          simp only [List.length_cons] at hk
          have hidx : w.length + (k + 1) = (w ++ [b]).length + k := by simp; omega
          rw [hidx]
          simpa using ih (w ++ [b]) k (by omega)
    have hmap : initGates = (enc s₀).map (fun b => ((fun _ _ => b, 0, 0) : Gate)) := by
      apply List.ext_getElem
      · simp [initGates, henc_len, L]
      · intro i hi1 hi2
        simp only [initGates, List.getElem_ofFn, List.getElem_map]
        have hiL : i < (enc s₀).length := by rw [henc_len]; simp only [initGates, List.length_ofFn] at hi1; exact hi1
        simp [List.getElem?_eq_getElem hiL]
    rw [hmap, ← hx]
    exact hgen (enc s₀) x j.val (by rw [henc_len]; exact j.isLt)
  -- Induction over k ≤ n layers
  have hlayers : ∀ k : ℕ, k ≤ n →
      ∃ (gs : List Gate) (wires : Fin L → ℕ),
        gs.length ≤ L + k * (2 * L * n ^ 8 + 3 * L) ∧
        validFrom n gs ∧
        (∀ j : Fin L, wires j < n + gs.length) ∧
        ∀ (x : List Bool), x.length = n → ∀ j : Fin L,
          (gs.foldl stepGate x)[wires j]?.getD false =
            (enc (pathSeed G s₀ (x.take k)))[j.val]?.getD false := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨initGates, fun j => n + j.val, by rw [hinit_len]; omega, hinit_val,
        fun j => by dsimp only; rw [hinit_len]; have := j.isLt; omega, fun x hx j => ?_⟩
      simpa [pathSeed] using hinit_eval x hx j
    | succ k ih =>
      intro hk
      obtain ⟨gs1, wires1, hlen1, hval1, hw1, heval1⟩ := ih (by omega)
      obtain ⟨gsG, outsG, hlenG, hvalG, houtG, hevalG⟩ :=
        build_eval_G L rfl sub (fun i => (hsub i).1) (fun i => (hsub i).2.1)
          (n + gs1.length) wires1 hw1 (2 * L) le_rfl
      let outL : Fin L → ℕ := fun j => outsG ⟨j.val, by have := j.isLt; omega⟩
      let outR : Fin L → ℕ := fun j => outsG ⟨L + j.val, by have := j.isLt; omega⟩
      obtain ⟨gsM, outsM, hlenM, hvalM, houtM, hevalM⟩ :=
        build_mux L k outL outR (n + gs1.length + gsG.length)
          (by omega)
          (fun j => houtG ⟨j.val, by have := j.isLt; omega⟩)
          (fun j => houtG ⟨L + j.val, by have := j.isLt; omega⟩)
          L le_rfl
      refine ⟨gs1 ++ gsG ++ gsM, outsM, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hlenM]
        have hmul : (k + 1) * (2 * L * n ^ 8 + 3 * L) =
            k * (2 * L * n ^ 8 + 3 * L) + (2 * L * n ^ 8 + 3 * L) := by ring
        omega
      · have h12 := validFrom_append hval1 hvalG
        apply validFrom_append h12
        simpa [List.length_append, Nat.add_assoc] using hvalM
      · intro j
        have := houtM j
        simp only [List.length_append]; omega
      · intro x hx j
        rw [List.foldl_append, List.foldl_append]
        set w1 := gs1.foldl stepGate x
        have hw1_len : w1.length = n + gs1.length := by rw [foldl_stepGate_length, hx]
        set w2 := gsG.foldl stepGate w1
        have hw2_len : w2.length = n + gs1.length + gsG.length := by rw [foldl_stepGate_length, hw1_len]
        have hm := hevalM w2 hw2_len j j.isLt
        rw [hm]
        set sk := pathSeed G s₀ (x.take k)
        have hsel_eq : w2[k]?.getD false = x[k]?.getD false := by
          rw [foldl_stepGate_getElem?_lt gsG w1 k (by omega),
              foldl_stepGate_getElem?_lt gs1 x k (by omega)]
        have hG_L : w2[outL j]?.getD false = (enc (G sk).1)[j.val]?.getD false := by
          have hev := hevalG w1 (enc sk) hw1_len (henc_len sk)
            (fun i => heval1 x hx i) ⟨j.val, by have := j.isLt; omega⟩ (by have := j.isLt; omega)
          rw [hev, (hsub ⟨j.val, by have := j.isLt; omega⟩).2.2 sk]
          rw [List.getElem?_append_left (by rw [show ((G sk).1.1 :: List.ofFn (G sk).1.2).length = L from henc_len (G sk).1]; exact j.isLt)]
        have hG_R : w2[outR j]?.getD false = (enc (G sk).2)[j.val]?.getD false := by
          have hev := hevalG w1 (enc sk) hw1_len (henc_len sk)
            (fun i => heval1 x hx i) ⟨L + j.val, by have := j.isLt; omega⟩ (by have := j.isLt; omega)
          rw [hev, (hsub ⟨L + j.val, by have := j.isLt; omega⟩).2.2 sk]
          rw [List.getElem?_append_right (by rw [show ((G sk).1.1 :: List.ofFn (G sk).1.2).length = L from henc_len (G sk).1]; dsimp only; omega)]
          have hsubL : L + j.val - ((G sk).1.1 :: List.ofFn (G sk).1.2).length = j.val := by
            rw [show ((G sk).1.1 :: List.ofFn (G sk).1.2).length = L from henc_len (G sk).1]; omega
          dsimp only
          rw [hsubL]
        rw [hsel_eq, hG_L, hG_R]
        have htake : x.take (k + 1) = x.take k ++ [x[k]'(by omega)] := by
          rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
          simp
        rw [htake, pathSeed_append]
        have hxk : x[k]?.getD false = x[k]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        rw [hxk]
        simp only [pathSeed]
        cases x[k]'(by omega) <;> rfl
  obtain ⟨gs, wires, hlen, hval, hw, heval⟩ := hlayers n le_rfl
  refine ⟨(gs, wires ⟨0, by omega⟩), ?_, ?_, ?_⟩
  · exact ⟨hw ⟨0, by omega⟩, hval⟩
  · have hbound : gs.length * (10 * n) ≤ 2 ^ m := by
      have hL2 : L ≤ 2 * n ^ 2 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn_pos
        omega
      have h1 : L + n * (2 * L * n ^ 8 + 3 * L) ≤ 12 * n ^ 11 := by
        have h2 : 2 * n ^ 8 + 3 ≤ 5 * n ^ 8 := by
          have : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n hn_pos
          omega
        have h3 : n * (2 * L * n ^ 8 + 3 * L) ≤ n * (L * (5 * n ^ 8)) := by
          apply Nat.mul_le_mul_left
          have : 2 * L * n ^ 8 + 3 * L = L * (2 * n ^ 8 + 3) := by ring
          rw [this]
          exact Nat.mul_le_mul_left L h2
        have h4 : n * (L * (5 * n ^ 8)) ≤ n * (2 * n ^ 2 * (5 * n ^ 8)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hL2)
        have h5 : n * (2 * n ^ 2 * (5 * n ^ 8)) = 10 * n ^ 11 := by ring
        have h6 : 2 * n ^ 2 ≤ 2 * n ^ 11 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hn_pos (by omega))
        omega
      have h2 : gs.length * (10 * n) ≤ 120 * n ^ 12 := by
        have : (12 * n ^ 11) * (10 * n) = 120 * n ^ 12 := by ring
        calc gs.length * (10 * n) ≤ (12 * n ^ 11) * (10 * n) :=
              Nat.mul_le_mul_right _ (le_trans hlen h1)
          _ = 120 * n ^ 12 := this
      have h3 : 120 * n ^ 12 ≤ m ^ 13 := by
        have hn12 : 120 * n ^ 12 = (120 * q ^ 12) * m ^ 12 := by
          dsimp only [n]; rw [mul_pow]; ring
        rw [hn12]
        calc (120 * q ^ 12) * m ^ 12 ≤ m * m ^ 12 := Nat.mul_le_mul_right _ hmq
          _ = m ^ 13 := by ring
      exact le_trans (le_trans h2 h3) (pow_thirteen_le_two_pow m hm156)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hbound
  · intro x hx
    dsimp only
    rw [tree_getElem?_eq_pathSeed G n s₀ x hx]
    have hev := heval x hx ⟨0, by omega⟩
    rw [List.take_of_length_le (by omega)] at hev
    exact hev
