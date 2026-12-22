import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2

/-!
Proof of `ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.H1`:
Given a selector circuit `c` on `m` bits and a continuation circuit `d` on `n` bits,
we construct a circuit `e` on `n + m + n` bits (`x ++ y ++ z`) of size
`c.1.length + 3 * n + d.1.length` computing `run d (if run c y then z else x)`:
1. Run `c` on the middle slice `y` (wires `n .. n + m - 1`) to obtain selector wire `s`.
2. Run `n` 3-gate 2-to-1 multiplexers `(s && z_i) || (!s && x_i)` for `i < n`.
3. Run `d` wired to the `n` multiplexer outputs.
-/

namespace Proof_R2_H3_R3_H1_R1_H2_R2_H1

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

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

private def muxBlock (n m s base k : ℕ) : List Gate :=
  [ (fun a b => a && b, s, n + m + k),
    (fun a b => !a && b, s, k),
    (fun a b => a || b, base + 3 * k, base + 3 * k + 1) ]

private def muxGates (n m s base : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 => muxGates n m s base k ++ muxBlock n m s base k

private lemma muxGates_length (n m s base : ℕ) :
    ∀ k, (muxGates n m s base k).length = 3 * k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [muxGates, muxBlock, ih]; omega

private lemma muxGates_valid (n m s base : ℕ) (hs : s < base) (hnm : n + m + n ≤ base) :
    ∀ k, k ≤ n → ∀ i (hi : i < (muxGates n m s base k).length),
      (muxGates n m s base k)[i].2.1 < base + i ∧
      (muxGates n m s base k)[i].2.2 < base + i := by
  intro k
  induction k with
  | zero => intro _ i hi; simp [muxGates] at hi
  | succ k ih =>
    intro hk i hi
    simp only [muxGates] at hi ⊢
    by_cases hlt : i < (muxGates n m s base k).length
    · rw [List.getElem_append_left hlt]
      exact ih (by omega) i hlt
    · rw [List.getElem_append_right (by omega)]
      have hlen : (muxGates n m s base k).length = 3 * k := muxGates_length n m s base k
      have hi_lt : i < 3 * k + 3 := by
        simp only [List.length_append, hlen, muxBlock, List.length_cons, List.length_nil] at hi
        omega
      have hr : i - (muxGates n m s base k).length = 0 ∨
                i - (muxGates n m s base k).length = 1 ∨
                i - (muxGates n m s base k).length = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · simp only [hr0, muxBlock, List.getElem_cons_zero]
        exact ⟨by omega, by omega⟩
      · simp only [hr1, muxBlock, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨by omega, by omega⟩
      · simp only [hr2, muxBlock, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨by omega, by omega⟩

private lemma muxGates_eval (n m s base : ℕ) (hs : s < base) (hnm : n + m + n ≤ base)
    (w : List Bool) (hw : w.length = base) (sel : Bool) (x z : List Bool)
    (hxs : ∀ i, i < n → w[i]?.getD false = x[i]?.getD false)
    (hzs : ∀ i, i < n → w[n + m + i]?.getD false = z[i]?.getD false)
    (hsel : w[s]?.getD false = sel) :
    ∀ k, k ≤ n → ∀ i, i < k →
      ((muxGates n m s base k).foldl stepGate w)[base + 3 * i + 2]?.getD false =
        (if sel then z else x)[i]?.getD false := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    simp only [muxGates, List.foldl_append]
    set w1 := (muxGates n m s base k).foldl stepGate w
    have hw1_len : w1.length = base + 3 * k := by
      rw [foldl_stepGate_length, hw, muxGates_length]
    by_cases hlt : i < k
    · have hidx : base + 3 * i + 2 < w1.length := by omega
      rw [foldl_stepGate_getElem?_lt (muxBlock n m s base k) w1 _ hidx]
      exact ih (by omega) i hlt
    · have hieq : i = k := by omega
      subst i
      have hw1_s : w1[s]?.getD false = sel := by
        rw [foldl_stepGate_getElem?_lt _ w s (by omega), hsel]
      have hw1_x : w1[k]?.getD false = x[k]?.getD false := by
        rw [foldl_stepGate_getElem?_lt _ w k (by omega), hxs k (by omega)]
      have hw1_z : w1[n + m + k]?.getD false = z[k]?.getD false := by
        rw [foldl_stepGate_getElem?_lt _ w (n + m + k) (by omega), hzs k (by omega)]
      set a := sel && z[k]?.getD false
      set b := !sel && x[k]?.getD false
      have hstep1 : stepGate w1 (fun u v => u && v, s, n + m + k) = w1 ++ [a] := by
        unfold stepGate; dsimp only; rw [hw1_s, hw1_z]
      have hstep2 : stepGate (w1 ++ [a]) (fun u v => !u && v, s, k) = w1 ++ [a, b] := by
        unfold stepGate; dsimp only
        rw [getElem?_append_singleton_lt w1 a s (by omega),
            getElem?_append_singleton_lt w1 a k (by omega),
            hw1_s, hw1_x, List.append_assoc]
        rfl
      have hstep3 : stepGate (w1 ++ [a, b]) (fun u v => u || v, base + 3 * k, base + 3 * k + 1) =
          w1 ++ [a, b, a || b] := by
        unfold stepGate; dsimp only
        have ha : (w1 ++ [a, b])[base + 3 * k]? = some a := by
          rw [List.getElem?_append_right (by omega)]
          have : base + 3 * k - w1.length = 0 := by omega
          simp [this]
        have hb : (w1 ++ [a, b])[base + 3 * k + 1]? = some b := by
          rw [List.getElem?_append_right (by omega)]
          have : base + 3 * k + 1 - w1.length = 1 := by omega
          simp [this]
        rw [ha, hb, List.append_assoc]
        rfl
      simp only [muxBlock, List.foldl_cons, List.foldl_nil]
      rw [hstep1, hstep2, hstep3]
      rw [List.getElem?_append_right (by omega)]
      have hsub : base + 3 * k + 2 - w1.length = 2 := by omega
      simp only [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      cases sel <;> simp [a, b]

end Proof_R2_H3_R3_H1_R1_H2_R2_H1

open Proof_R2_H3_R3_H1_R1_H2_R2_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2.H1 := by
  intro m n c d hc hd
  let fC : ℕ → ℕ := fun u => if u < m then n + u else n + m + n + (u - m)
  let s : ℕ := fC c.2
  let base : ℕ := n + m + n + c.1.length
  let fD : ℕ → ℕ := fun u => if u < n then base + 3 * u + 2 else base + 3 * n + (u - n)
  let gC : List Gate := c.1.map (remapGate fC)
  let gM : List Gate := muxGates n m s base n
  let gD : List Gate := d.1.map (remapGate fD)
  have hfC_lt : ∀ u t, u < m + t → fC u < n + m + n + t := by
    intro u t hu; dsimp only [fC]; split_ifs <;> omega
  have hfC_eq : ∀ t, fC (m + t) = n + m + n + t := by
    intro t; dsimp only [fC]; split_ifs <;> omega
  have hs_lt : s < base := hfC_lt c.2 c.1.length hc.1
  have hfD_lt : ∀ u t, u < n + t → fD u < base + 3 * n + t := by
    intro u t hu; dsimp only [fD]; split_ifs <;> omega
  have hfD_eq : ∀ t, fD (n + t) = base + 3 * n + t := by
    intro t; dsimp only [fD]; split_ifs <;> omega
  have hgM_len : gM.length = 3 * n := muxGates_length n m s base n
  refine ⟨(gC ++ gM ++ gD, fD d.2), ?_, ?_, ?_⟩
  · constructor
    · simp only [List.length_append, List.length_map, gC, gD, hgM_len]
      have hlt := hfD_lt d.2 d.1.length hd.1
      dsimp only [base] at hlt
      omega
    · intro i hi
      by_cases h1 : i < gC.length
      · have h1' : i < (gC ++ gM).length := by simp [List.length_append]; omega
        rw [List.getElem_append_left h1', List.getElem_append_left h1]
        have hic : i < c.1.length := by simpa [gC] using h1
        have hci := hc.2 i hic
        simp only [gC, List.getElem_map, remapGate]
        exact ⟨hfC_lt _ i hci.1, hfC_lt _ i hci.2⟩
      · by_cases h2 : i < (gC ++ gM).length
        · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          have hj : i - gC.length < gM.length := by
            simp only [List.length_append] at h2; omega
          have hv := muxGates_valid n m s base hs_lt (by dsimp [base]; omega) n le_rfl (i - gC.length) hj
          have hgC_len : gC.length = c.1.length := List.length_map _
          dsimp only [base] at hv
          dsimp only [gM, base]
          exact ⟨by omega, by omega⟩
        · rw [List.getElem_append_right (by omega)]
          have hj : i - (gC ++ gM).length < gD.length := by
            simp only [List.length_append] at hi h2 ⊢; omega
          have hjd : i - (gC ++ gM).length < d.1.length := by simpa [gD] using hj
          have hdi := hd.2 (i - (gC ++ gM).length) hjd
          simp only [gD, List.getElem_map, remapGate]
          have h1' := hfD_lt _ (i - (gC ++ gM).length) hdi.1
          have h2' := hfD_lt _ (i - (gC ++ gM).length) hdi.2
          have hlen12 : (gC ++ gM).length = c.1.length + 3 * n := by
            simp only [List.length_append, gC, List.length_map, hgM_len]
          dsimp only [base] at h1' h2'
          exact ⟨by omega, by omega⟩
  · simp only [List.length_append, List.length_map, gC, gD, hgM_len]
    omega
  · intro x y z hx hy hz
    dsimp only
    change ((gC ++ gM ++ gD).foldl stepGate (x ++ y ++ z))[fD d.2]?.getD false =
      (d.1.foldl stepGate (if (c.1.foldl stepGate y)[c.2]?.getD false then z else x))[d.2]?.getD false
    rw [List.foldl_append, List.foldl_append]
    set w0 := x ++ y ++ z
    have hw0_len : w0.length = n + m + n := by simp [w0, hx, hy, hz]; omega
    set w1 := gC.foldl stepGate w0
    have hw1_len : w1.length = base := by
      rw [foldl_stepGate_length, hw0_len]; simp [gC, base]
    have hw0_y : ∀ u, u < m + 0 → w0[fC u]?.getD false = y[u]?.getD false := by
      intro u hu
      have hum : u < m := by omega
      have hfu : fC u = n + u := by simp [fC, hum]
      rw [hfu]
      dsimp only [w0]
      rw [List.getElem?_append_left (by simp [hx, hy]; omega),
          List.getElem?_append_right (by rw [hx]; omega)]
      have : n + u - x.length = u := by omega
      simp [this]
    have hsel : w1[s]?.getD false = (c.1.foldl stepGate y)[c.2]?.getD false := by
      exact foldl_remap_gen m (n + m + n) fC hfC_lt hfC_eq c.1 0 y w0
        (by simp [hy]) (by simp [hw0_len]) hw0_y (fun i hi => by simpa using hc.2 i hi)
        c.2 (by have := hc.1; omega)
    set sel := (c.1.foldl stepGate y)[c.2]?.getD false
    have hw1_x : ∀ i, i < n → w1[i]?.getD false = x[i]?.getD false := by
      intro i hi
      rw [foldl_stepGate_getElem?_lt gC w0 i (by omega)]
      dsimp only [w0]
      rw [List.getElem?_append_left (by simp [hx]; omega),
          List.getElem?_append_left (by omega)]
    have hw1_z : ∀ i, i < n → w1[n + m + i]?.getD false = z[i]?.getD false := by
      intro i hi
      rw [foldl_stepGate_getElem?_lt gC w0 (n + m + i) (by omega)]
      dsimp only [w0]
      rw [List.getElem?_append_right (by simp [hx, hy]), List.length_append]
      have hsub : n + m + i - (x.length + y.length) = i := by omega
      rw [hsub]
    set w2 := gM.foldl stepGate w1
    have hw2_len : w2.length = base + 3 * n := by
      rw [foldl_stepGate_length, hw1_len, hgM_len]
    have hw2_mux : ∀ u, u < n + 0 → w2[fD u]?.getD false = (if sel then z else x)[u]?.getD false := by
      intro u hu
      have hun : u < n := by omega
      have hfu : fD u = base + 3 * u + 2 := by simp [fD, hun]
      rw [hfu]
      exact muxGates_eval n m s base hs_lt (by dsimp [base]; omega) w1 hw1_len sel x z
        hw1_x hw1_z hsel n le_rfl u hun
    have hsel_len : (if sel then z else x).length = n := by cases sel <;> simp [hx, hz]
    exact foldl_remap_gen n (base + 3 * n) fD hfD_lt hfD_eq d.1 0 (if sel then z else x) w2
      (by simp [hsel_len]) (by simp [hw2_len]) hw2_mux (fun i hi => by simpa using hd.2 i hi)
      d.2 (by have := hd.1; omega)
