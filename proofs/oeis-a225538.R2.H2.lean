import OMAReductions.R_oeis_a225538_R2

-- Step oeis-a225538.R2.H2: hypothesis H2 of reduction oeis-a225538.R2
-- Credit: @zianyan233

-- Write u for an orbit value plus one. After three jumps from a word of
-- at least eight digits, its first four opposing pairs cannot all have
-- sums in {0, 11}. We check the shorter initial segment of the orbit directly.
namespace ThreeColumns

private abbrev Word := List Nat
private def small (w : Word) := ∀ d ∈ w, d < 10
private def cols (w : Word) := w.zipWith (· + ·) w.reverse
private def wrap (a : Nat) (w : Word) (b : Nat) := a :: (w ++ [b])

private theorem cols_wrap (a b : Nat) (w : Word) :
    cols (wrap a w b) = wrap (a+b) (cols w) (a+b) := by
  simp [cols, wrap, List.zipWith_append, Nat.add_comm]

private theorem cols_bound {w : Word} (hw : small w) : ∀ s ∈ cols w, s ≤ 18 := by
  intro s hs
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hs
  simp only [cols, List.length_zipWith, List.length_reverse, min_self] at hi
  have hr : i < w.reverse.length := by simpa using hi
  have h₁ := hw _ (List.getElem_mem hi)
  have h₂ := hw _ (List.mem_reverse.mp (List.getElem_mem hr))
  simp only [cols, List.getElem_zipWith] at eq
  omega

-- Carry the initial unit through a list of uncarried column sums.
private def addCols (p : Nat) : Word → Word × Nat
  | [] => ([], p)
  | s :: ss =>
    let z := addCols ((s+p)/10) ss
    ((s+p)%10 :: z.1, z.2)

private theorem add_length (p : Nat) (ss : Word) :
    (addCols p ss).1.length = ss.length := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

private theorem add_small (p : Nat) (ss : Word) : small (addCols p ss).1 := by
  induction ss generalizing p with
  | nil => simp [small, addCols]
  | cons s ss ih =>
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · subst d; exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

private theorem carry_bound {p : Nat} (hp : p ≤ 1) (ss : Word)
    (hs : ∀ s ∈ ss, s ≤ 18) : (addCols p ss).2 ≤ 1 := by
  induction ss generalizing p with
  | nil => exact hp
  | cons s ss ih =>
    have h := hs s (by simp)
    exact ih (by omega) (fun d hd => hs d (by simp [hd]))

private theorem add_append (p : Nat) (ss ts : Word) :
    addCols p (ss ++ ts) =
      let z := addCols p ss
      let u := addCols z.2 ts
      (z.1 ++ u.1, u.2) := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

private theorem add_value (p : Nat) (ss : Word) :
    Nat.ofDigits 10 (addCols p ss).1 + 10 ^ ss.length * (addCols p ss).2 =
      Nat.ofDigits 10 ss + p := by
  induction ss generalizing p with
  | nil => simp [addCols]
  | cons s ss ih =>
    have h := congrArg (10 * ·) (ih ((s+p)/10))
    simp only [addCols, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_add] at h
    have hm := Nat.mod_add_div (s+p) 10
    nlinarith only [h, hm]

private structure Frame where
  lo : Nat
  hi : Nat
  extra : Option Nat

private def initial (q : Nat) : Frame := ⟨1, q, if q = 0 then none else some q⟩

private def jump (u : Nat) := u + Nat.ofDigits 10 (Nat.digits 10 u).reverse + 1

private theorem decimal_jump (u : Nat) :
    let w := Nat.digits 10 u
    let z := addCols 1 (cols w)
    z.2 ≤ 1 ∧ Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList := by
  let w := Nat.digits 10 u
  let z := addCols 1 (cols w)
  have hw : small w := fun _ hd => Nat.digits_lt_base (by decide) hd
  have hc : z.2 ≤ 1 := carry_bound (by decide) _ (cols_bound hw)
  refine ⟨hc, ?_⟩
  change Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList
  have hz : small z.1 := add_small _ _
  have hlen : z.1.length = w.length := by
    simp [z, add_length, cols]
  have hval : Nat.ofDigits 10 z.1 + 10^w.length*z.2 = jump u := by
    have hv := add_value 1 (cols w)
    have hcols := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
      (b := 10) (l1 := w) (l2 := w.reverse) (by simp)
    change _ = Nat.ofDigits 10 (cols w) at hcols
    rw [← hcols] at hv
    simpa only [cols, List.length_zipWith, List.length_reverse, min_self,
      z, w, jump, Nat.ofDigits_digits] using hv
  by_cases hq : z.2 = 0
  · simp [initial, hq]
    simp [hq] at hval
    refine Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) ?_ (fun _ h => Nat.digits_lt_base (by decide) h) hz ?_
    · apply Nat.le_antisymm
      · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        rw [← hval]
        exact Nat.ofDigits_lt_base_pow_length (by decide) hz
      · rw [hlen]
        exact Nat.le_length_digits_le 10 u (jump u) (by unfold jump; omega)
    · rw [Nat.ofDigits_digits, hval]
  · have hq' : z.2 = 1 := by omega
    simp only [initial, hq', one_ne_zero, if_false, Option.toList_some]
    have hv : Nat.ofDigits 10 (z.1 ++ [1]) = jump u := by
      simpa [Nat.ofDigits_append, hlen, hq'] using hval
    rw [← hv]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hz d hd
      · simp at hd; omega
    · simp

-- A frame records the carry entering the low end, the carry leaving the
-- high end, and an optional high digit waiting for the next reversal.
private def fits : List Frame → Word → Prop
  | [], w => ∀ s ∈ cols w, s = 0 ∨ s = 11
  | f :: fs, w =>
    let z := addCols f.lo (cols w)
    small w ∧ f.lo ≤ 1 ∧ z.2 = f.hi ∧ fits fs (z.1 ++ f.extra.toList)

private def bits : List Nat := [0, 1]

private theorem bit_mem {r : Nat} (h : r ≤ 1) : r ∈ bits := by
  simp [bits]; omega

private def innerFrame (f : Frame) (s r : Nat) : Frame :=
  ⟨(s+f.lo)/10, r, f.extra.map fun _ => (s+r)%10⟩

private def outerSum (f : Frame) (s r : Nat) : Nat :=
  (s+f.lo)%10 + f.extra.getD ((s+r)%10)

-- Removing the two ends requires guessing only the carry entering the
-- high column. In the last word we keep the transition only for 0 or 11.
private def moves (s : Nat) : List Frame → List (List Frame)
  | [] => if s = 0 ∨ s = 11 then [[]] else []
  | f :: fs =>
    bits.flatMap fun r =>
      if (s+r)/10 = f.hi then
        (moves (outerSum f s r) fs).map (innerFrame f s r :: ·)
      else []

private theorem peel (fs : List Frame) (a b : Nat) (w : Word)
    (hf : fits fs (wrap a w b)) :
    ∃ ts ∈ moves (a+b) fs, fits ts w := by
  induction fs generalizing a b w with
  | nil =>
    change ∀ s ∈ cols (wrap a w b), _ at hf
    rw [cols_wrap] at hf
    have h := hf (a+b) (by simp [wrap])
    refine ⟨[], by rw [moves, if_pos h]; exact List.mem_cons_self, ?_⟩
    exact fun s hs => hf s (by simp [wrap, hs])
  | cons f fs ih =>
    obtain ⟨hw, hp, hc, hfs⟩ := hf
    let s := a+b
    let z := addCols ((s+f.lo)/10) (cols w)
    let r := z.2
    have hw' : small w := fun d hd => hw d (by simp [wrap, hd])
    have ha := hw a (by simp [wrap])
    have hb := hw b (by simp [wrap])
    have hp' : (s+f.lo)/10 ≤ 1 := by dsimp [s]; omega
    have hr : r ≤ 1 := carry_bound hp' _ (cols_bound hw')
    have hv : addCols f.lo (cols (wrap a w b)) =
        (wrap ((s+f.lo)%10) z.1 ((s+r)%10), (s+r)/10) := by
      rw [cols_wrap]
      simp [wrap, addCols, add_append, z, r, s]
    rw [hv] at hc hfs
    change (s+r)/10 = f.hi at hc
    let t := innerFrame f s r
    have eq : wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList =
        wrap ((s+f.lo)%10) (z.1 ++ t.extra.toList) (f.extra.getD ((s+r)%10)) := by
      cases he : f.extra <;> simp [wrap, t, innerFrame, he]
    change fits fs (wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList) at hfs
    rw [eq] at hfs
    obtain ⟨ts, ht, hh⟩ := ih _ _ _ hfs
    refine ⟨t :: ts, ?_, hw', hp', rfl, hh⟩
    apply List.mem_flatMap.mpr
    refine ⟨r, bit_mem hr, ?_⟩
    change _ ∈ (if (s+r)/10 = f.hi then _ else _)
    rw [if_pos hc]
    exact List.mem_map.mpr ⟨ts, ht, rfl⟩

private theorem wrap_of_length {w : Word} (h : 2 ≤ w.length) :
    ∃ a m b, w = wrap a m b := by
  cases w with
  | nil => simp at h
  | cons a t =>
    have hn : t ≠ [] := by rintro rfl; simp at h
    exact ⟨a, t.dropLast, t.getLast hn, by simp only [wrap, List.dropLast_concat_getLast hn]⟩

private def possible : Nat → List Frame → Bool
  | 0, _ => true
  | k+1, fs =>
    (List.range 19).any fun s => (moves s fs).any (possible k)

private theorem possible_of_fits {w : Word} {fs : List Frame} (k : Nat)
    (hw : small w) (hl : 2*k ≤ w.length) (hf : fits fs w) :
    possible k fs = true := by
  induction k generalizing w fs with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,m,b,rfl⟩ := wrap_of_length (w := w) (by omega)
    have ha := hw a (by simp [wrap])
    have hb := hw b (by simp [wrap])
    obtain ⟨ts, hts, h⟩ := peel _ _ _ _ hf
    apply List.any_eq_true.mpr
    refine ⟨a+b, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨ts, hts, ?_⟩⟩
    apply ih (w := m) (fun d hd => hw d (by simp [wrap, hd])) _ h
    simp [wrap] at hl
    omega

private def canStart (q₁ q₂ q₃ : Nat) : Bool :=
  (List.range 18).any fun j =>
    (moves (j+1) [initial q₁, initial q₂, initial q₃]).any (possible 3)

-- All triples of final carries and all four pairs of exterior columns.
private theorem checked : (bits.any fun q₁ => bits.any fun q₂ =>
    bits.any fun q₃ => canStart q₁ q₂ q₃) = false := by decide +kernel

private theorem start_frame (u : Nat) (fs : List Frame) (h : fits fs (Nat.digits 10 (jump u))) :
    ∃ q ∈ bits, fits (initial q :: fs) (Nat.digits 10 u) := by
  obtain ⟨hq, hv⟩ := decimal_jump u
  exact ⟨_, bit_mem hq, fun _ hd => Nat.digits_lt_base (by decide) hd, Nat.le_refl 1, rfl, hv ▸ h⟩

private theorem three_jumps (u : Nat) (hl : 8 ≤ (Nat.digits 10 u).length) :
    ¬ fits [] (Nat.digits 10 (jump (jump (jump u)))) := by
  intro h
  obtain ⟨q₃,h₃,h⟩ := start_frame _ _ h
  obtain ⟨q₂,h₂,h⟩ := start_frame _ _ h
  obtain ⟨q₁,h₁,h⟩ := start_frame _ _ h
  obtain ⟨a,m,b,eq⟩ := wrap_of_length (w := Nat.digits 10 u) (by omega)
  have hw : small (wrap a m b) := eq ▸ (fun _ hd => Nat.digits_lt_base (by decide : 1 < 10) hd : small (Nat.digits 10 u))
  have ha := hw a (by simp [wrap])
  have hb := hw b (by simp [wrap])
  have nz : u ≠ 0 := by rintro rfl; simp at hl
  have hn := Nat.getLast_digit_ne_zero 10 nz
  have hpos : b ≠ 0 := by simpa [eq, wrap] using hn
  rw [eq] at h hl
  obtain ⟨ts,hm,hf⟩ := peel _ _ _ _ h
  have hs : canStart q₁ q₂ q₃ = true := by
    apply List.any_eq_true.mpr
    refine ⟨a+b-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show a+b-1+1 = a+b by omega]
    apply List.any_eq_true.mpr
    refine ⟨ts, hm, possible_of_fits _ (fun d hd => hw d (by simp [wrap, hd])) ?_ hf⟩
    simp [wrap] at hl
    omega
  suffices yes : (bits.any fun x => bits.any fun y => bits.any (canStart x y)) = true from
    Bool.noConfusion (checked.symm.trans yes)
  exact List.any_eq_true.mpr ⟨q₁, h₁, List.any_eq_true.mpr
    ⟨q₂, h₂, List.any_eq_true.mpr ⟨q₃, h₃, hs⟩⟩⟩

-- Unroll decimal division at small, explicitly checked orbit indices.
private def decimal : Nat → Nat → Word
  | 0, u => Nat.digits 10 u
  | k+1, u => if u = 0 then [] else u%10 :: decimal k (u/10)

private theorem decimal_eq (k u : Nat) : decimal k u = Nat.digits 10 u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    by_cases h : u = 0
    · simp [decimal, h]
    · rw [decimal, if_neg h, ih, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]

private def term : Nat → Nat
  | 0 => 8878
  | j+1 => let u := term j
           u + Nat.ofDigits 10 (decimal 12 u).reverse + 1

private theorem term_succ (j : Nat) : term (j+1) = jump (term j) := by
  simp only [term, jump, decimal_eq]

private theorem term_mono : Monotone term :=
  monotone_nat_of_le_succ fun j => by rw [term_succ]; unfold jump; omega

private def other (s : Nat) : Bool := decide (s ≠ 0 ∧ s ≠ 11)

private theorem term_good (j : Nat) : ¬ fits [] (Nat.digits 10 (term j)) := by
  by_cases hj : j < 10
  · have early : (List.range 10).all (fun k =>
        (cols (decimal 12 (term k))).any other) = true := by decide +kernel
    obtain ⟨s, hs, good⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp early j (List.mem_range.mpr hj))
    rw [decimal_eq] at hs
    intro h
    exact (h s hs).elim (of_decide_eq_true good).1 (of_decide_eq_true good).2
  · let k := j-3
    have hk : 7 ≤ k := by dsimp [k]; omega
    have bound : 10^7 ≤ term 7 := by decide +kernel
    have len : 8 ≤ (Nat.digits 10 (term k)).length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (bound.trans (term_mono hk))
    rw [show j = k+1+1+1 by dsimp [k]; omega, term_succ, term_succ, term_succ]
    exact three_jumps _ len

private theorem witness {w : Word} (h : ¬ fits [] w) :
    ∃ i < w.length, w[i]?.getD 0 + w.reverse[i]?.getD 0 ≠ 0 ∧
      w[i]?.getD 0 + w.reverse[i]?.getD 0 ≠ 11 := by
  classical
  change ¬ ∀ s ∈ cols w, s = 0 ∨ s = 11 at h
  push Not at h
  obtain ⟨s, hs, h₀, h₁₁⟩ := h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hs
  have hi' : i < w.length := by simpa [cols] using hi
  have hr : i < w.reverse.length := by simpa using hi'
  refine ⟨i, hi', ?_⟩
  simp only [cols, List.getElem_zipWith] at he
  simpa only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hr,
    Option.getD_some, he] using (show s ≠ 0 ∧ s ≠ 11 from ⟨h₀,h₁₁⟩)

end ThreeColumns

open ThreeColumns OMA.S_oeis_a225538

theorem OMA.solution : OMA.R_oeis_a225538_R2.H2 := by
  have orbit (j : Nat) : (step^[j] 8877) + 1 = term j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', term_succ]
      change jump ((step^[j] 8877) + 1) = jump (term j)
      rw [ih]
  intro j
  rw [orbit]
  exact witness (term_good j)
