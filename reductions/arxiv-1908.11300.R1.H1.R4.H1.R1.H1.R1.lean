import OMAReductions.R_arxiv_1908_11300_R1_H1_R4_H1_R1

-- Reduction arxiv-1908.11300.R1.H1.R4.H1.R1.H1.R1 of step arxiv-1908.11300.R1.H1.R4.H1.R1.H1
-- Credit: @lettucrisp

/-!
The triangle induction below is adapted from the accepted proof of
arxiv-1908.11300.R1.H1.R1.H1 (Left to Solve, i-kacba). It now also keeps small
differences unused or unique; the base tables are new.
-/

namespace TriWindow5

private structure Layout where
  lower : Bool
  mid : ℕ
  top : ℕ
  group : ℕ
  mediumOffset : ℕ
  bigOffset : ℕ

/-- The six endpoint triangles reserve the largest difference and leave the regular pairs intact. -/
private def layout (a : ℕ) : Layout :=
  if a = 1 then ⟨false, 1, 2, 2, 1, 3⟩ else
  if a = 2 then ⟨true, 1, 3, 1, 4, 5⟩ else
  if a = 3 then ⟨true, 3, 4, 0, 7, 7⟩ else
  if a = 4 then ⟨true, 2, 0, 2, 2, 4⟩ else
  if a = 5 then ⟨false, 2, 1, 0, 6, 6⟩ else
  if a = 6 then ⟨false, 3, 5, 3, 8, 11⟩ else
  if a % 2 = 1 then
    let p := a / 2
    ⟨true, p+1, 2*p, p, 3*p+1, 4*p+1⟩
  else
    let p := a / 2
    ⟨false, p, 2*p-1, p, 3*p-1, 4*p-1⟩

private theorem layout_cases {a : ℕ} (ha : 0 < a) :
    (a = 1 ∧ layout a = ⟨false, 1, 2, 2, 1, 3⟩) ∨
    (a = 2 ∧ layout a = ⟨true, 1, 3, 1, 4, 5⟩) ∨
    (a = 3 ∧ layout a = ⟨true, 3, 4, 0, 7, 7⟩) ∨
    (a = 4 ∧ layout a = ⟨true, 2, 0, 2, 2, 4⟩) ∨
    (a = 5 ∧ layout a = ⟨false, 2, 1, 0, 6, 6⟩) ∨
    (a = 6 ∧ layout a = ⟨false, 3, 5, 3, 8, 11⟩) ∨
    (∃ p ≥ 3, a = 2*p+1 ∧ layout a = ⟨true, p+1, 2*p, p, 3*p+1, 4*p+1⟩) ∨
    (∃ p ≥ 4, a = 2*p ∧ layout a = ⟨false, p, 2*p-1, p, 3*p-1, 4*p-1⟩) := by
  by_cases h : a ≤ 6
  · interval_cases a <;> simp [layout]
  by_cases hodd : a % 2 = 1
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a/2, by omega, by omega, ?_⟩))))))
    simp [layout, hodd, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega,
      show a ≠ 4 by omega, show a ≠ 5 by omega, show a ≠ 6 by omega]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a/2, by omega, by omega, ?_⟩))))))
    simp [layout, hodd, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega,
      show a ≠ 4 by omega, show a ≠ 5 by omega, show a ≠ 6 by omega]

private theorem layout_bounds {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let L := layout a
    0 < L.mid ∧ (if L.lower then L.mid ≤ h else L.mid ≤ h-r) ∧
    L.top < 2*h-r ∧
    3*t-3 ≤ 2*h-r-L.group ∧
    L.group ≤ h ∧ (r = 1 ∨ L.group < h ∨ a = 2*h) ∧
    L.mediumOffset < 2*h-r+3*t ∧
    3 ≤ L.bigOffset := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp only [hL, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem layout_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((layout a).lower = (layout b).lower → (layout a).mid = (layout b).mid → a = b) ∧
    ((layout a).top = (layout b).top → a = b) ∧
    ((layout a).lower = (layout b).lower → (layout a).group = (layout b).group → a = b) ∧
    ((layout a).mediumOffset = (layout b).mediumOffset → a = b) ∧
    ((layout a).bigOffset = (layout b).bigOffset → a = b) := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    rcases layout_cases hb with ⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|
      ⟨q,hq,rfl,hR⟩|⟨q,hq,rfl,hR⟩ <;>
    simp [hL,hR] <;> omega

private def groupKey (p : ℕ) : ℕ := if p ≤ 3 then 0 else p

private def baseFlip (p : ℕ) : Bool := decide (p = 2 ∨ p = 3)

private def mediumSign (a : ℕ) : Bool :=
  (layout a).lower ^^ baseFlip (layout a).group

private theorem adjacent_medium {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : (layout a).mediumOffset = (layout b).mediumOffset + 2) :
    groupKey (layout a).group = groupKey (layout b).group ∧ mediumSign a ≠ mediumSign b := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    rcases layout_cases hb with ⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|
      ⟨q,hq,rfl,hR⟩|⟨q,hq,rfl,hR⟩ <;>
    simp [mediumSign, baseFlip, groupKey, hL, hR] at hm ⊢ <;>
    try omega
  have heq : p = q := by omega
  simp [heq, show q ≠ 2 by omega, show q ≠ 3 by omega]

private theorem source_regular {E a b : ℕ} (hE : 18 ≤ E) (ha : 0 < a)
    (hm : E + (layout b).mediumOffset = (layout a).bigOffset) :
    3 < (layout a).group ∧
    (layout a).bigOffset = (if (layout a).lower then 4*(layout a).group+1
      else 4*(layout a).group-1) := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp [hL] at hm ⊢ <;> omega

private theorem target_smaller {h r a b : ℕ} (hE : 18 ≤ 2*h-r) (hr : r ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b)
    (hm : (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset) :
    (layout b).group < (layout a).group := by
  have ⟨hreg, hf⟩ := source_regular hE ha hm
  have hle : (layout a).group ≤ h := by
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at * <;> omega
  rw [hf] at hm
  split at hm <;>
    rcases layout_cases hb with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at * <;> omega

private theorem matching_requests {E a b c d : ℕ} (hE : 18 ≤ E)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hgroup : (layout a).group = (layout c).group)
    (hab : E + (layout b).mediumOffset = (layout a).bigOffset)
    (hcd : E + (layout d).mediumOffset = (layout c).bigOffset) :
    groupKey (layout b).group = groupKey (layout d).group ∧
    ((layout a).lower ^^ mediumSign b) = ((layout c).lower ^^ mediumSign d) := by
  obtain ⟨hap, ha'⟩ := source_regular hE ha hab
  obtain ⟨hcp, hc'⟩ := source_regular hE hc hcd
  rw [ha'] at hab
  rw [hc',← hgroup] at hcd
  cases hsa : (layout a).lower <;> cases hsc : (layout c).lower
  · simp [hsa,hsc] at hab hcd ⊢
    have heq := (layout_inj hb hd).2.2.2.1 (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset)
    subst d
    simp
  · simp [hsa,hsc] at hab hcd ⊢
    obtain ⟨hk, hs⟩ := adjacent_medium hd hb (by omega :
      (layout d).mediumOffset = (layout b).mediumOffset + 2)
    exact ⟨hk.symm, by cases hbS : mediumSign b <;> cases hdS : mediumSign d <;> simp_all⟩
  · simp [hsa,hsc] at hab hcd ⊢
    obtain ⟨hk, hs⟩ := adjacent_medium hb hd (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset + 2)
    exact ⟨hk, by cases hbS : mediumSign b <;> cases hdS : mediumSign d <;> simp_all⟩
  · simp [hsa,hsc] at hab hcd ⊢
    have heq := (layout_inj hb hd).2.2.2.1 (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset)
    subst d
    simp

private theorem assign_colors (R : ℕ → ℕ → Bool → Prop)
    (hlt : ∀ i j s, R i j s → j < i)
    (huniq : ∀ i j k s t, R i j s → R i k t → j = k ∧ s = t)
    (limit : ℕ) : ∃ f : ℕ → Bool, ∀ i j s, i ≤ limit → R i j s → f i = (f j ^^ s) := by
  classical
  induction limit with
  | zero =>
    exact ⟨fun _ => false, fun i j s hi he => by have := hlt i j s he; omega⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : ∃ j s, R (n+1) j s
    · obtain ⟨j,s,hj⟩ := h
      let g : ℕ → Bool := fun i => if i = n+1 then f j ^^ s else f i
      refine ⟨g,?_⟩
      intro i k t hi he
      have hk := hlt i k t he
      by_cases hn : i = n+1
      · subst i
        obtain ⟨rfl,rfl⟩ := huniq _ _ _ _ _ hj he
        simp [g, show j ≠ n+1 by omega]
      · simpa [g, hn, show k ≠ n+1 by omega] using hf i k t (by omega) he
    · refine ⟨f,?_⟩
      intro i j s hi he
      by_cases hn : i = n+1
      · subst i
        exact (h ⟨j,s,he⟩).elim
      · exact hf i j s (by omega) he

private def matchRequest (E : ℕ) (p q : ℕ) (s : Bool) : Prop :=
  ∃ a b, 0 < a ∧ a ≤ E ∧ 0 < b ∧ b ≤ E ∧
    (layout a).group = p ∧ groupKey (layout b).group = q ∧
    s = ((layout a).lower ^^ mediumSign b) ∧
    E + (layout b).mediumOffset = (layout a).bigOffset

private def signOf (f : ℕ → Bool) (a : ℕ) : Bool :=
  mediumSign a ^^ f (groupKey (layout a).group)

private theorem avoid_matches {h r : ℕ} (hr : r ≤ 1) (hE : 18 ≤ 2*h-r) :
    ∃ f : ℕ → Bool, ∀ a b, 0 < a → a ≤ 2*h-r → 0 < b → b ≤ 2*h-r →
      (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset → signOf f a = signOf f b := by
  let E := 2*h-r
  have hl : ∀ p q s, matchRequest E p q s → q < p := by
    rintro _ _ _ ⟨a,b,ha,ha',hb,_,rfl,rfl,_,hm⟩
    have hs := target_smaller hE hr ha ha' hb hm
    unfold groupKey
    split <;> omega
  have hu : ∀ p q v s u, matchRequest E p q s → matchRequest E p v u → q = v ∧ s = u := by
    rintro _ _ _ _ _ ⟨a,b,ha,_,hb,_,rfl,rfl,rfl,hm⟩ ⟨c,d,hc,_,hd,_,hg,rfl,rfl,hm'⟩
    exact matching_requests hE ha hb hc hd hg.symm hm hm'
  obtain ⟨f,hf⟩ := assign_colors (matchRequest E) hl hu (2*h-r)
  refine ⟨f,?_⟩
  intro a b ha ha' hb hb' hm
  have hreg := (source_regular hE ha hm).1
  have hacap : (layout a).group ≤ 2*h-r := by
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] <;> omega
  have hcol := hf _ _ _ hacap ⟨a,b,ha,ha',hb,hb',rfl,rfl,rfl,hm⟩
  unfold signOf
  rw [show groupKey (layout a).group = (layout a).group by simp [groupKey, not_le.mpr hreg], hcol]
  have hflip : mediumSign a = (layout a).lower := by
    have h2 : (layout a).group ≠ 2 := by omega
    have h3 : (layout a).group ≠ 3 := by omega
    simp [mediumSign, baseFlip, h2, h3]
  rw [hflip]
  cases (layout a).lower <;> cases mediumSign b <;> cases f (groupKey (layout b).group) <;> rfl

private def mediumLabel (E N : ℕ) (a : ℕ) : ℤ :=
  if (layout a).lower then E + ((layout a).mid : ℤ) else
    N - (E : ℤ) + 1 - (layout a).mid

private def highLabel (N a : ℕ) : ℤ := N - ((layout a).top : ℤ)

private def rawLabel (E N a : ℕ) (j : Fin 3) : ℤ :=
  if j = 0 then a else if j = 1 then mediumLabel E N a else highLabel N a

private def rotateSlot (sign : Bool) (j : Fin 3) : Fin 3 :=
  if sign then j else if j = 0 then 0 else if j = 1 then 2 else 1

private theorem rotateSlot_inj (sign : Bool) : Function.Injective (rotateSlot sign) := by
  cases sign <;> decide

private def actualLabel (E N a : ℕ) (sign : Bool) (j : Fin 3) : ℤ :=
  rawLabel E N a (rotateSlot sign j)

private def magnitude (E N a : ℕ) (kind : Fin 3) : ℤ :=
  if kind = 0 then E - ((layout a).group : ℤ) else
    if kind = 1 then N - (E : ℤ) - (layout a).mediumOffset else
      N - ((layout a).bigOffset : ℤ)

private def edgeKind (low sign : Bool) (j : Fin 3) : Fin 3 :=
  if sign then
    if j = 0 then (if low then 0 else 1) else
      if j = 1 then (if low then 1 else 0) else 2
  else
    if j = 0 then 2 else
      if j = 1 then (if low then 1 else 0) else (if low then 0 else 1)

private theorem edgeKind_inj (low sign : Bool) : Function.Injective (edgeKind low sign) := by
  cases low <;> cases sign <;> decide

private def signedMagnitude (sign : Bool) (value : ℤ) : ℤ := if sign then value else -value

private theorem raw_gaps {E N a : ℕ} (ha : 0 < a) :
    highLabel N a - (a : ℤ) = magnitude E N a 2 ∧
    (if (layout a).lower then mediumLabel E N a - a else highLabel N a - mediumLabel E N a) =
      magnitude E N a 0 ∧
    (if (layout a).lower then highLabel N a - mediumLabel E N a else mediumLabel E N a - a) =
      magnitude E N a 1 := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp [mediumLabel, highLabel, magnitude, hL] <;> omega

private theorem actual_gap {E N a : ℕ} (ha : 0 < a) (sign : Bool) (j : Fin 3) :
    actualLabel E N a sign (finRotate 3 j) - actualLabel E N a sign j =
      let k := edgeKind (layout a).lower sign j
      signedMagnitude (if k = 2 then !sign else sign) (magnitude E N a k) := by
  obtain ⟨hB,hS,hM⟩ := raw_gaps (E := E) (N := N) ha
  have step0 : (finRotate 3) 0 = 1 := by decide
  have step1 : (finRotate 3) 1 = 2 := by decide
  have step2 : (finRotate 3) 2 = 0 := by decide
  cases hL : (layout a).lower <;> cases sign <;> fin_cases j <;>
    simp [hL, actualLabel, signedMagnitude, rotateSlot, rawLabel, edgeKind, step0, step1, step2] at * <;>
    omega

private theorem labels_in_blocks {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let E := 2*h-r
    let N := 3*(t+E)
    (if (layout a).lower then
      (E : ℤ) < mediumLabel E N a ∧ mediumLabel E N a ≤ E+h
    else
      (E : ℤ)+h+3*t < mediumLabel E N a ∧ mediumLabel E N a ≤ (N : ℤ)-E) ∧
    (N : ℤ)-E < highLabel N a ∧ highLabel N a ≤ N := by
  have ⟨hm,hm',hT,_,_,_,_,_⟩ := layout_bounds ht hr hh hl ha ha'
  unfold mediumLabel highLabel
  dsimp only
  split_ifs at hm' ⊢ <;> omega

private theorem raw_label_inj {t h r a b : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b) (hb' : b ≤ 2*h-r)
    (i j : Fin 3) (he : rawLabel (2*h-r) (3*(t+(2*h-r))) a i =
      rawLabel (2*h-r) (3*(t+(2*h-r))) b j) : a = b ∧ i = j := by
  have ⟨hmA, hTA, hTA'⟩ := labels_in_blocks ht hr hh hl ha ha'
  have ⟨hmB, hTB, hTB'⟩ := labels_in_blocks ht hr hh hl hb hb'
  obtain ⟨hmid,hhi,_,_,_⟩ := layout_inj ha hb
  cases hA : (layout a).lower <;> cases hB : (layout b).lower <;>
    fin_cases i <;> fin_cases j <;>
    simp [hA, hB, rawLabel] at hmA hmB hmid he ⊢ <;> try omega
  all_goals first
    | apply hmid
      simp [mediumLabel,hA,hB] at he
      omega
    | apply hhi
      unfold highLabel at he
      omega

private theorem positive_magnitudes {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let E := 2*h-r
    let N := 3*(t+E)
    (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) ∧
    ((E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3) ∧
    ((E : ℤ) < magnitude E N a 2 ∧ magnitude E N a 2 ≤ (N : ℤ)-3) := by
  let E := 2*h-r
  let N := 3*(t+E)
  have ⟨_,_,_,hS,hP,_,hM,hB⟩ := layout_bounds ht hr hh hl ha ha'
  have hsum : magnitude E N a 2 = magnitude E N a 0 + magnitude E N a 1 := by
    obtain ⟨h1,h2,h3⟩ := raw_gaps (E := E) (N := N) ha
    cases hd : (layout a).lower <;> simp [hd] at h2 h3 <;> omega
  change (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) ∧
    ((E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3) ∧
    ((E : ℤ) < magnitude E N a 2 ∧ magnitude E N a 2 ≤ (N : ℤ)-3)
  have hlo : (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) := by
    simp [magnitude, E]
    omega
  have hmed : (E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3 := by
    simp [magnitude, E, N]
    omega
  refine ⟨hlo, hmed, ?_, ?_⟩
  · omega
  · simp [magnitude]
    omega

private theorem min_index {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r)
    (k : Fin 3) (he : magnitude (2*h-r) (3*(t+(2*h-r))) a k = 3*(t : ℤ)-3) :
    a = 2*h ∧ k = 0 := by
  obtain ⟨hS,hM,hB⟩ := positive_magnitudes ht hr hh hl ha ha'
  fin_cases k
  · simp [magnitude] at he ⊢
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at he <;> omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 1 = _ at he
    omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 2 = _ at he
    omega

private theorem max_index {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r)
    (k : Fin 3) (he : magnitude (2*h-r) (3*(t+(2*h-r))) a k = ((3*(t+(2*h-r)) : ℕ) : ℤ)-3) :
    a = 1 ∧ k = 2 := by
  obtain ⟨hS,hM,hB⟩ := positive_magnitudes ht hr hh hl ha ha'
  fin_cases k
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 0 = _ at he
    omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 1 = _ at he
    omega
  · simp [magnitude] at he ⊢
    apply (layout_inj ha (by decide : 0 < 1)).2.2.2.2
    change (layout a).bigOffset = 3
    omega

private theorem magnitude_eq {s u : Bool} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (he : signedMagnitude s x = signedMagnitude u y) : x = y ∧ s = u := by
  cases s <;> cases u <;> simp [signedMagnitude] at he ⊢ <;> omega

private theorem same_group_sign {f : ℕ → Bool} {a b : ℕ}
    (hg : (layout a).group = (layout b).group) (hs : signOf f a = signOf f b) :
    (layout a).lower = (layout b).lower := by
  unfold signOf mediumSign at hs
  rw [hg] at hs
  cases hl : (layout a).lower <;> cases hr : (layout b).lower <;>
    cases hf : f (groupKey (layout b).group) <;> cases hb : baseFlip (layout b).group <;>
    simp_all

private theorem extra_diff_inj {t h r a b : ℕ} {f : ℕ → Bool} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b) (hb' : b ≤ 2*h-r)
    (hf : ∀ a b, 0 < a → a ≤ 2*h-r → 0 < b → b ≤ 2*h-r →
      (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset → signOf f a = signOf f b)
    (j k : Fin 3)
    (he : let E := 2*h-r; let N := 3*(t+E)
      signedMagnitude (if j = 2 then !(signOf f a) else signOf f a) (magnitude E N a j) =
        signedMagnitude (if k = 2 then !(signOf f b) else signOf f b) (magnitude E N b k)) :
    a = b ∧ j = k := by
  let E := 2*h-r
  let N := 3*(t+E)
  obtain ⟨hS1,hM1,hB1⟩ := positive_magnitudes ht hr hh hl ha ha'
  obtain ⟨hS2,hM2,hB2⟩ := positive_magnitudes ht hr hh hl hb hb'
  change (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) at hS1
  change (E : ℤ) < magnitude E N a 1 ∧ _ at hM1
  change (E : ℤ) < magnitude E N a 2 ∧ _ at hB1
  change (3*(t : ℤ)-3 ≤ magnitude E N b 0 ∧ magnitude E N b 0 ≤ E) at hS2
  change (E : ℤ) < magnitude E N b 1 ∧ _ at hM2
  change (E : ℤ) < magnitude E N b 2 ∧ _ at hB2
  have hj : 0 < magnitude E N a j := by
    fin_cases j
    · change 0 < magnitude E N a 0; omega
    · change 0 < magnitude E N a 1; omega
    · change 0 < magnitude E N a 2; omega
  have hk : 0 < magnitude E N b k := by
    fin_cases k
    · change 0 < magnitude E N b 0; omega
    · change 0 < magnitude E N b 1; omega
    · change 0 < magnitude E N b 2; omega
  obtain ⟨hm,hs⟩ := magnitude_eq hj hk he
  have hI := layout_inj ha hb
  fin_cases j <;> fin_cases k <;> simp at hs ⊢
  · have hg : (layout a).group = (layout b).group := by
      change magnitude E N a 0 = magnitude E N b 0 at hm
      simp [magnitude] at hm
      omega
    exact hI.2.2.1 (same_group_sign hg hs) hg
  · change magnitude E N a 0 = magnitude E N b 1 at hm; omega
  · change magnitude E N a 0 = magnitude E N b 2 at hm; omega
  · change magnitude E N a 1 = magnitude E N b 0 at hm; omega
  · change magnitude E N a 1 = magnitude E N b 1 at hm
    simp [magnitude] at hm
    exact hI.2.2.2.1 (by omega)
  · change magnitude E N a 1 = magnitude E N b 2 at hm
    simp [magnitude, E] at hm
    have h := hf b a hb hb' ha ha' (by omega)
    rw [h] at hs
    cases hs' : signOf f a <;> simp [hs'] at hs
  · change magnitude E N a 2 = magnitude E N b 0 at hm; omega
  · change magnitude E N a 2 = magnitude E N b 1 at hm
    simp [magnitude, E] at hm
    have h := hf a b ha ha' hb hb' (by omega)
    rw [h] at hs
    cases hs' : signOf f b <;> simp [hs'] at hs
  · change magnitude E N a 2 = magnitude E N b 2 at hm
    simp [magnitude] at hm
    exact hI.2.2.2.2 (by omega)

private abbrev TriangleVertices (n : ℕ) := Fin n × Fin 3

private def difference {n : ℕ} (lab : TriangleVertices n → ℤ) (v : TriangleVertices n) : ℤ :=
  lab (v.1, finRotate 3 v.2) - lab v

private def cap (n : ℕ) : ℤ := 3*(n : ℤ)-3

private def uniqueMagnitude {n : ℕ} (lab : TriangleVertices n → ℤ) (m : ℤ) : Prop :=
  ∀ v w, |difference lab v| = m → |difference lab w| = m → v = w

private structure ValidLabels (R U n : ℕ) (lab : TriangleVertices n → ℤ) : Prop where
  bounds : ∀ v, 1 ≤ lab v ∧ lab v ≤ 3*(n : ℤ)
  label_inj : Function.Injective lab
  diff_inj : Function.Injective (difference lab)
  diff_bound : ∀ v, |difference lab v| ≤ cap n
  cap_unique : uniqueMagnitude lab (cap n)
  small_unique : ∀ a : ℤ, 1 ≤ a → a ≤ (U : ℤ) → uniqueMagnitude lab a
  small_unused : ∀ v, (R : ℤ) < |difference lab v|

private abbrev CappedGDL (R U n : ℕ) : Prop := ∃ lab, ValidLabels R U n lab

private def addLabels {t e : ℕ} (lab : TriangleVertices t → ℤ) (extra : TriangleVertices e → ℤ)
    (v : TriangleVertices (t+e)) : ℤ :=
  Fin.addCases (fun i => lab (i,v.2)) (fun i => extra (i,v.2)) v.1

private theorem abs_signedMagnitude (sign : Bool) {m : ℤ} (hm : 0 ≤ m) :
    |signedMagnitude sign m| = m := by
  cases sign <;> simp [signedMagnitude, abs_of_nonneg hm]

private theorem extra_labels {t h r : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) :
    let E := 2*h-r
    ∃ extra : TriangleVertices E → ℤ,
      (∀ v, 1 ≤ extra v ∧ extra v ≤ 3*(t+E : ℕ) ∧
        (extra v ≤ (E : ℤ)+h ∨ (E : ℤ)+h+3*t < extra v)) ∧
      Function.Injective extra ∧ Function.Injective (difference extra) ∧
      (∀ v, cap t ≤ |difference extra v| ∧ |difference extra v| ≤ cap (t+E)) ∧
      uniqueMagnitude extra (cap t) ∧ uniqueMagnitude extra (cap (t+E)) := by
  let E := 2*h-r
  let N := 3*(t+E)
  obtain ⟨f,hf⟩ := avoid_matches hr (by omega : 18 ≤ 2*h-r)
  let row (v : TriangleVertices E) := v.1.val+1
  let kind (v : TriangleVertices E) : Fin 3 :=
    edgeKind (layout (row v)).lower (signOf f (row v)) v.2
  let extra (v : TriangleVertices E) : ℤ := actualLabel E N (row v) (signOf f (row v)) v.2
  have lo (v : TriangleVertices E) : 0 < row v := Nat.succ_pos _
  have hi (v : TriangleVertices E) : row v ≤ 2*h-r := v.1.isLt
  have diffs (v : TriangleVertices E) : difference extra v =
      signedMagnitude (if kind v = 2 then !(signOf f (row v)) else signOf f (row v))
        (magnitude E N (row v) (kind v)) :=
    actual_gap (lo v) _ _
  have limits (v : TriangleVertices E) : cap t ≤ magnitude E N (row v) (kind v) ∧
      magnitude E N (row v) (kind v) ≤ cap (t+E) := by
    obtain ⟨hs,hm,hb⟩ := positive_magnitudes ht hr hh hl (lo v) (hi v)
    change cap t ≤ magnitude E N (row v) 0 ∧ magnitude E N (row v) 0 ≤ E at hs
    change (E : ℤ) < magnitude E N (row v) 1 ∧ magnitude E N (row v) 1 < cap (t+E) at hm
    change (E : ℤ) < magnitude E N (row v) 2 ∧ magnitude E N (row v) 2 ≤ cap (t+E) at hb
    have hcap : cap t ≤ E := by unfold cap E; omega
    have hcap' : (E : ℤ) ≤ cap (t+E) := by unfold cap; omega
    generalize kind v = k
    fin_cases k
    · change cap t ≤ magnitude E N (row v) 0 ∧ magnitude E N (row v) 0 ≤ cap (t+E)
      omega
    · change cap t ≤ magnitude E N (row v) 1 ∧ magnitude E N (row v) 1 ≤ cap (t+E)
      omega
    · change cap t ≤ magnitude E N (row v) 2 ∧ magnitude E N (row v) 2 ≤ cap (t+E)
      omega
  have absDiff (v : TriangleVertices E) : |difference extra v| = magnitude E N (row v) (kind v) := by
    rw [diffs, abs_signedMagnitude]
    have hh' := (limits v).1
    unfold cap at hh'
    omega
  have row_kind_inj (v w : TriangleVertices E) (he : row v = row w) (hk : kind v = kind w) : v = w := by
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel he
    · unfold kind at hk
      rw [he] at hk
      exact edgeKind_inj _ _ hk
  refine ⟨extra, ?_, ?_, ?_, fun v => absDiff v ▸ limits v, ?_, ?_⟩
  · intro v
    have ⟨hm,hb,hb'⟩ := labels_in_blocks ht hr hh hl (lo v) (hi v)
    change (if (layout (row v)).lower then
        (E : ℤ) < mediumLabel E N (row v) ∧ mediumLabel E N (row v) ≤ (E : ℤ)+h
      else (E : ℤ)+h+3*t < mediumLabel E N (row v) ∧
        mediumLabel E N (row v) ≤ (N : ℤ)-E) at hm
    change (N : ℤ)-E < highLabel N (row v) at hb
    change highLabel N (row v) ≤ N at hb'
    have hv := lo v
    have hv' : row v ≤ E := hi v
    have hx : (E : ℤ)+h+3*t ≤ (N : ℤ)-E := by unfold N; omega
    unfold extra actualLabel
    generalize rotateSlot (signOf f (row v)) v.2 = j
    cases hmid : (layout (row v)).lower <;> fin_cases j <;>
      simp [rawLabel, hmid] at hm ⊢ <;> dsimp only [N] at hb hb' hm hx ⊢ <;> omega
  · intro v w he
    change rawLabel E N (row v) (rotateSlot (signOf f (row v)) v.2) =
      rawLabel E N (row w) (rotateSlot (signOf f (row w)) w.2) at he
    obtain ⟨hrw,hs⟩ := raw_label_inj ht hr hh hl (lo v) (hi v) (lo w) (hi w) _ _ he
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel hrw
    · rw [hrw] at hs
      exact rotateSlot_inj _ hs
  · intro v w he
    rw [diffs v,diffs w] at he
    obtain ⟨hrow,hkind⟩ := extra_diff_inj ht hr hh hl (lo v) (hi v) (lo w) (hi w) hf _ _ he
    exact row_kind_inj v w hrow hkind
  · intro v w hv hw
    rw [absDiff] at hv hw
    obtain ⟨hvj,hvi⟩ := min_index ht hr hh hl (lo v) (hi v) _ hv
    obtain ⟨hwj,hwi⟩ := min_index ht hr hh hl (lo w) (hi w) _ hw
    exact row_kind_inj v w (hvj.trans hwj.symm) (hvi.trans hwi.symm)
  · intro v w hv hw
    rw [absDiff] at hv hw
    obtain ⟨hvj,hvi⟩ := max_index ht hr hh hl (lo v) (hi v) _ hv
    obtain ⟨hwj,hwi⟩ := max_index ht hr hh hl (lo w) (hi w) _ hw
    exact row_kind_inj v w (hvj.trans hwj.symm) (hvi.trans hwi.symm)

private theorem extend_gdl {R U t h r : ℕ} (hR : R ≤ 8) (hU : U ≤ 8) (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (hold : CappedGDL R U t) :
    CappedGDL R U (t+(2*h-r)) := by
  classical
  let E := 2*h-r
  obtain ⟨lab,old⟩ := hold
  obtain ⟨extra,ebounds,einj,edinj,edbound,emin,emax⟩ := extra_labels ht hr hh hl
  let collide := ∃ v w, difference lab v = difference extra w
  let inner : TriangleVertices t → ℤ := fun v => (E : ℤ)+h +
    if collide then 3*(t : ℤ)+1-lab v else lab v
  have innerBounds (v : TriangleVertices t) :
      (E : ℤ)+h < inner v ∧ inner v ≤ (E : ℤ)+h+3*t := by
    have := old.bounds v
    unfold inner
    split <;> omega
  have innerInj : Function.Injective inner := by
    intro v w he
    apply old.label_inj
    unfold inner at he
    by_cases hc : collide <;> simp only [hc, if_true, if_false] at he <;> omega
  have innerDiff (v : TriangleVertices t) : difference inner v =
      if collide then -difference lab v else difference lab v := by
    unfold difference inner
    by_cases hc : collide <;> simp only [hc, if_true, if_false] <;> omega
  have innerAbs (v : TriangleVertices t) : |difference inner v| = |difference lab v| := by
    rw [innerDiff]
    split <;> simp
  have innerDiffInj : Function.Injective (difference inner) := by
    intro v w hc
    rw [innerDiff v,innerDiff w] at hc
    by_cases hc' : collide <;> simp only [hc', if_true, if_false] at hc
    · exact old.diff_inj (by omega)
    · exact old.diff_inj hc
  have equal_cap (v : TriangleVertices t) (w : TriangleVertices E)
      (he : |difference lab v| = |difference extra w|) :
      |difference lab v| = cap t ∧ |difference extra w| = cap t := by
    have h1 := old.diff_bound v
    have h2 := (edbound w).1
    omega
  have different (v : TriangleVertices t) (w : TriangleVertices E) :
      difference inner v ≠ difference extra w := by
    intro he
    by_cases hc : collide
    · obtain ⟨v₀,w₀,hc₀⟩ := hc
      obtain ⟨ha₀,hb₀⟩ := equal_cap v₀ w₀ (congrArg abs hc₀)
      obtain ⟨ha,hb⟩ := equal_cap v w (by rw [← innerAbs v, he])
      have hv := old.cap_unique v v₀ ha ha₀
      have hw := emin w w₀ hb hb₀
      subst v₀
      subst w₀
      rw [innerDiff, if_pos (show collide from ⟨v,w,hc₀⟩), hc₀] at he
      have hz : difference extra w = 0 := by omega
      rw [hz, abs_zero] at hb
      unfold cap at hb
      omega
    · rw [innerDiff, if_neg hc] at he
      exact hc ⟨v,w,he⟩
  let both : TriangleVertices (t+E) → ℤ := addLabels inner extra
  have left (i : Fin t) (j : Fin 3) : both (i.castAdd E,j) = inner (i,j) := by
    simp [both, addLabels]
  have right (i : Fin E) (j : Fin 3) : both (i.natAdd t,j) = extra (i,j) := by
    simp [both, addLabels]
  have leftDiff (i : Fin t) (j : Fin 3) : difference both (i.castAdd E,j) = difference inner (i,j) := by
    simp only [difference, left]
  have rightDiff (i : Fin E) (j : Fin 3) : difference both (i.natAdd t,j) = difference extra (i,j) := by
    simp only [difference, right]
  have hcN : cap t < cap (t+(2*h-r)) := by unfold cap; omega
  refine ⟨both, ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨i,j⟩
    cases i using Fin.addCases with
    | left i =>
      rw [left]
      have := innerBounds (i,j)
      omega
    | right i =>
      rw [right]
      exact ⟨(ebounds (i,j)).1,(ebounds (i,j)).2.1⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases <;> cases k using Fin.addCases
    · intro he
      rw [left, left] at he
      have h := innerInj he
      cases h
      rfl
    · intro he
      rw [left, right] at he
      rename_i i k
      have h1 := innerBounds (i,j)
      have h2 := (ebounds (k,l)).2.2
      omega
    · intro he
      rw [left, right] at he
      rename_i i k
      have h1 := innerBounds (k,l)
      have h2 := (ebounds (i,j)).2.2
      omega
    · intro he
      simp only [right] at he
      have h := einj he
      cases h
      rfl
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases <;> cases k using Fin.addCases
    · intro he
      rw [leftDiff, leftDiff] at he
      have h := innerDiffInj he
      cases h
      rfl
    · intro he
      rw [leftDiff, rightDiff] at he
      exact (different _ _ he).elim
    · intro he
      rw [leftDiff, rightDiff] at he
      exact (different _ _ he.symm).elim
    · intro he
      simp only [rightDiff] at he
      have h := edinj he
      cases h
      rfl
  · rintro ⟨i,j⟩
    cases i using Fin.addCases with
    | left i =>
      rw [leftDiff, innerAbs]
      exact (old.diff_bound _).trans hcN.le
    | right i =>
      rw [rightDiff]
      exact (edbound _).2
  · have le (v : TriangleVertices t) : |difference inner v| ≤ cap t := by
      rw [innerAbs]
      exact old.diff_bound _
    rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases with
    | left i =>
      rw [leftDiff]
      intro hi _
      exact (hcN.not_ge (hi.symm.le.trans (le (i,j)))).elim
    | right i =>
      cases k using Fin.addCases with
      | left k =>
        rw [leftDiff]
        intro _ hk
        exact (hcN.not_ge (hk.symm.le.trans (le (k,l)))).elim
      | right k =>
        simp only [rightDiff]
        intro hi hk
        have h := emax (i,j) (k,l) hi hk
        cases h
        rfl

  · intro a ha1 ha4
    rintro ⟨i,j⟩ ⟨k,l⟩
    have capBig : (U : ℤ) < cap t := by unfold cap; omega
    cases i using Fin.addCases with
    | left i =>
      cases k using Fin.addCases with
      | left k =>
        rw [leftDiff, leftDiff, innerAbs, innerAbs]
        intro hi hk
        have h := old.small_unique a ha1 ha4 (i,j) (k,l) hi hk
        cases h
        rfl
      | right k =>
        rw [rightDiff]
        intro _ hk
        have := (edbound (k,l)).1
        omega
    | right i =>
      rw [rightDiff]
      intro hi _
      have := (edbound (i,j)).1
      omega
  · rintro ⟨i,j⟩
    have capBig : (R : ℤ) < cap t := by unfold cap; omega
    cases i using Fin.addCases with
    | left i =>
      rw [leftDiff, innerAbs]
      exact old.small_unused (i,j)
    | right i =>
      rw [rightDiff]
      have := (edbound (i,j)).1
      omega

private def tableLabel {n : ℕ} (row : Array ℕ) (v : TriangleVertices n) : ℤ :=
  row[(finProdFinEquiv v).val]!

private def edgeCode (limit d : ℤ) : ℤ := if |d| = limit then 0 else d

private def smallCode (U : ℕ) (limit d : ℤ) : ℤ :=
  if |d| = limit then 0 else if |d| ≤ U then |d| else d

private theorem certified {R U n : ℕ} (hn : 4 ≤ n) (hU : U ≤ 4) (row : Array ℕ)
    (hbound : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).all
      (fun x => decide (1 ≤ x ∧ x ≤ 3*(n : ℤ))) = true)
    (hlabel : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup)
    (hcap : (List.ofFn (difference (tableLabel row) ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).all
      (fun d => decide ((R : ℤ) < |d| ∧ |d| ≤ cap n)) = true)
    (hcode : (List.ofFn (smallCode U (cap n) ∘ difference (tableLabel row) ∘
      (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup) : CappedGDL R U n := by
  have hu : Function.Injective (smallCode U (cap n) ∘ difference (tableLabel row)) :=
    ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hcode)
  simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Function.comp_apply, decide_eq_true_eq] at hcap
  refine ⟨tableLabel row, ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro v
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Function.comp_apply, decide_eq_true_eq] at hbound
    simpa using hbound (finProdFinEquiv v)
  · exact ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hlabel)
  · intro v w he
    exact hu (congrArg (smallCode U (cap n)) he)
  · intro v
    simpa using (hcap (finProdFinEquiv v)).2
  · intro v w hv hw
    apply hu
    simp [smallCode,hv,hw]
  · intro a ha1 ha4 v w hv hw
    apply hu
    have hne : a ≠ cap n := by unfold cap; omega
    have hle : a ≤ (U : ℤ) := ha4
    simp only [Function.comp_apply, smallCode, hv, hw, if_neg hne, if_pos hle]
  · intro v
    simpa using (hcap (finProdFinEquiv v)).1

private abbrev WindowGDL (n : ℕ) (S : ℤ → Prop) : Prop :=
  ∃ lab : TriangleVertices n → ℤ, (∀ v, 1 ≤ lab v ∧ lab v ≤ 3*(n : ℤ)) ∧
    Function.Injective lab ∧ Function.Injective (difference lab) ∧
    ∀ a, S a → uniqueMagnitude lab a

private theorem certified_window {n : ℕ} (row : Array ℕ) (a : ℤ)
    (hbound : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).all
      (fun x => decide (1 ≤ x ∧ x ≤ 3*(n : ℤ))) = true)
    (hlabel : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup)
    (hcode : (List.ofFn (edgeCode a ∘ difference (tableLabel row) ∘
      (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup) : WindowGDL n (fun x => x = a) := by
  have hu : Function.Injective (edgeCode a ∘ difference (tableLabel row)) :=
    ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hcode)
  refine ⟨tableLabel row, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Function.comp_apply, decide_eq_true_eq] at hbound
    simpa using hbound (finProdFinEquiv v)
  · exact ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hlabel)
  · intro v w he
    exact hu (congrArg (edgeCode a) he)
  · intro x hx v w hv hw
    subst hx
    apply hu
    simp [edgeCode,hv,hw]


private theorem all_capped_from (R U n0 : ℕ) (hR : R ≤ 8) (hU : U ≤ 8) (h4 : 4 ≤ n0)
    (base : ∀ n, n0 ≤ n → n ≤ 7*n0 - 7 → CappedGDL R U n) (n : ℕ) (hn : n0 ≤ n) :
    CappedGDL R U n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 7*n0 - 7
    · exact base n hn hsmall
    let t := (n+6)/7
    let k := 7*t-n
    let r := k%2
    let h := 3*t-k/2
    have ht₀ : n0 ≤ t := by dsimp [t]; omega
    have ht₁ : 4 ≤ t := by omega
    have ht₂ : t < n := by dsimp [t]; omega
    have hk : k ≤ 6 := by dsimp [k,t]; omega
    have hr : r ≤ 1 := by dsimp [r]; omega
    have hh₁ : h ≤ 3*t := Nat.sub_le _ _
    have hh₂ : 3*t+r ≤ h+3 := by dsimp [r,h]; omega
    have heq : n = t+(2*h-r) := by dsimp [r,h,k,t]; omega
    rw [heq]
    exact extend_gdl hR hU ht₁ hr hh₁ hh₂ (ih t ht₂ ht₀)

open OMA.S_arxiv_1908_11300

private def asProduct (n : ℕ) : Vert (List.replicate n 3) ≃ TriangleVertices n :=
  (Equiv.sigmaEquivProdOfEquiv fun i : Fin (List.replicate n 3).length =>
    finCongr (show (List.replicate n 3)[i] = 3 by simp)).trans
      ((finCongr (by simp)).prodCongr (Equiv.refl _))

private theorem asProduct_next {n : ℕ} (v : Vert (List.replicate n 3)) :
    asProduct n (next v) = ((asProduct n v).1, finRotate 3 (asProduct n v).2) := by
  obtain ⟨i,j⟩ := v
  let eq : (List.replicate n 3)[i] = 3 := by simp
  change (finCongr (by simp : (List.replicate n 3).length = n) i,
    finCongr eq (finRotate _ j)) = (_, finRotate 3 (finCongr eq j))
  have commute {m k : ℕ} (h : m = k) (x : Fin m) :
      finCongr h (finRotate m x) = finRotate k (finCongr h x) := by subst k; rfl
  rw [commute]
  rfl

private theorem labels_nat {n : ℕ} (lab : TriangleVertices n → ℤ)
    (hb : ∀ v, 1 ≤ lab v ∧ lab v ≤ 3*(n : ℤ)) (hl : Function.Injective lab)
    (hd : Function.Injective (difference lab))
    (avoid : ℤ → Prop) (havoid : ∀ v, ¬ avoid (difference lab v))
    (S : ℤ → Prop) (hS : ∀ a, S a → 0 < a) (hu : ∀ a, S a → uniqueMagnitude lab a) :
    ∃ f : Vert (List.replicate n 3) → ℕ, (∀ v, f v < (List.replicate n 3).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      (∀ s, avoid s → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
      ∀ a : ℕ, S (a : ℤ) → (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ (a : ℤ)) ∨
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(a : ℤ)) := by
  have normalize (v : TriangleVertices n) : (((lab v-1).toNat : ℕ) : ℤ) = lab v-1 :=
    Int.toNat_of_nonneg (by have := (hb v).1; omega)
  let f (v : Vert (List.replicate n 3)) : ℕ := (lab (asProduct n v)-1).toNat
  have fdiff (v : Vert (List.replicate n 3)) :
      (f (next v) : ℤ) - (f v : ℕ) = difference lab (asProduct n v) := by
    simp only [f, normalize, asProduct_next]
    unfold difference
    omega
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have := (hb (asProduct n v)).2
    have h2 := normalize (asProduct n v)
    simp only [List.sum_replicate, smul_eq_mul]
    simp only [f]
    omega
  · intro v w he
    apply (asProduct n).injective
    apply hl
    have hv := normalize (asProduct n v)
    have hw := normalize (asProduct n w)
    simp only [f] at he
    omega
  · intro v w he
    apply (asProduct n).injective
    apply hd
    simp only [fdiff] at he
    exact he
  · intro s hs v hv
    rw [fdiff] at hv
    exact havoid _ (hv ▸ hs)
  · intro a ha
    by_contra hcon
    simp only [not_or, not_forall, not_not] at hcon
    obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := hcon
    rw [fdiff] at hv hw
    have := hu a ha (asProduct n v) (asProduct n w) (by rw [hv]; simp) (by rw [hw]; simp)
    rw [this] at hv
    have := hS a ha
    omega

end TriWindow5

namespace TriWindow5

open OMA.S_arxiv_1908_11300

/-!
Long-circuit layers whose closing difference is any small value `±c`. The block
machinery below is adapted from the accepted reduction arxiv-1908.11300.R1.H1.R4.
-/

private theorem block_unused {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → ℤ)
    (aBelow : ∀ {j}, j < 2*m+1 → a j < ks.sum + 2*m + 1)
    (aOutside : ∀ {j}, j < 2*m+1 → a j ≤ m ∨ ks.sum + m < a j)
    (aInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → a i = a j → i = j)
    (step : ∀ {j}, j < 2*m+1 →
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j)
    (bBand : ∀ {j}, j < 2*m+1 →
      b j = -(q : ℤ) ∨ b j < -(ks.sum : ℤ) ∨ (ks.sum : ℤ) < b j)
    (bInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = b j → i = j)
    (missing : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(q : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ s : ℤ, s ≠ -(q : ℤ) → s.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ s := by
  let n := ks.sum
  let front (j : Fin (2*m+1)) : Vert ((2*m+1)::ks) := ⟨⟨0, by simp⟩, j⟩
  let lift (v : Vert ks) : Vert ((2*m+1)::ks) := ⟨v.1.succ, v.2⟩
  have vertexCases (v : Vert ((2*m+1)::ks)) :
      (∃ j, v = front j) ∨ (∃ w, v = lift w) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero => exact Or.inl ⟨j, rfl⟩
    | succ i => exact Or.inr ⟨⟨⟨i, by simpa using hi⟩, j⟩, rfl⟩
  let g : Vert ((2*m+1)::ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => a j.val
    | i+1 => f ⟨⟨i, by simpa using hi⟩, j⟩ + (m+1)
  have gFront (j : Fin (2*m+1)) : g (front j) = a j.val := rfl
  have gLift (v : Vert ks) : g (lift v) = f v + (m+1) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    rfl
  have diffFront (j : Fin (2*m+1)) :
      (g (next (front j)) : ℤ) - (g (front j) : ℕ) = b j.val := by
    have eq : next (front j) = front (finRotate (2*m+1) j) := rfl
    rw [eq, gFront, gFront, DistinctOddGDL.finRotate_val]
    exact step j.isLt
  have diffLift (v : Vert ks) :
      (g (next (lift v)) : ℤ) - (g (lift v) : ℕ) =
        (f (next v) : ℤ) - (f v : ℕ) := by
    have eq : next (lift v) = lift (next v) := by rcases v with ⟨⟨i, hi⟩, j⟩; rfl
    rw [eq, gLift, gLift]
    omega
  have oldBand (v : Vert ks) :
      -(n : ℤ) < (f (next v) : ℤ) - (f v : ℕ) ∧ (f (next v) : ℤ) - (f v : ℕ) < (n : ℤ) := by
    have hv := bf v
    have hw := bf (next v)
    omega
  have diffDisjoint (i : Fin (2*m+1)) (v : Vert ks) :
      b i.val ≠ (f (next v) : ℤ) - (f v : ℕ) := by
    intro eq
    have hOld := oldBand v
    rcases bBand i.isLt with h | h | h
    · exact missing v (eq.symm.trans h)
    · omega
    · omega
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [gFront, List.sum_cons]
      have h := aBelow i.isLt
      omega
    · rw [gLift, List.sum_cons]
      have h := bf u
      omega
  · intro v w eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [gFront, gFront] at eq
      exact congrArg front (Fin.ext (aInject i.isLt j.isLt eq))
    · rw [gFront, gLift] at eq
      have h := bf z
      rcases aOutside i.isLt with h' | h' <;> omega
    · rw [gLift, gFront] at eq
      have h := bf u
      rcases aOutside j.isLt with h' | h' <;> omega
    · rw [gLift, gLift] at eq
      exact congrArg lift (jf (by omega))
  · intro v w eq
    dsimp only at eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [diffFront, diffFront] at eq
      exact congrArg front (Fin.ext (bInject i.isLt j.isLt eq))
    · rw [diffFront, diffLift] at eq
      exact (diffDisjoint i z eq).elim
    · rw [diffLift, diffFront] at eq
      exact (diffDisjoint j u eq.symm).elim
    · rw [diffLift, diffLift] at eq
      exact congrArg lift (df eq)
  · intro s hs hsn hf v hv
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [diffFront] at hv
      rcases Int.natAbs_eq s with e | e <;> rcases bBand i.isLt with h | h | h <;> omega
    · rw [diffLift] at hv
      exact hf u hv


private theorem reflected {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ))) :
    ∃ r : Vert ks → ℕ, (∀ v, r v < ks.sum) ∧ Function.Injective r ∧
      Function.Injective (fun v => (r (next v) : ℤ) - (r v : ℕ)) ∧
      ∀ v, (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
  let r (v : Vert ks) := ks.sum - 1 - f v
  have flip (v : Vert ks) :
      (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
    have h := bf v
    have h' := bf (next v)
    dsimp only [r]
    omega
  refine ⟨r, ?_, ?_, ?_, flip⟩
  · intro v
    have h := bf v
    dsimp only [r]
    omega
  · intro u v eq
    have h := bf u
    have h' := bf v
    apply jf
    dsimp only [r] at eq
    omega
  · intro u v eq
    apply df
    dsimp only at eq ⊢
    rw [flip u, flip v] at eq
    omega

/-- A layer closing with `-c` around a labelling without the difference `-c`;
lows in the order `L`, highs `n+m+1+P t`. -/
private theorem layer_neg {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m c : ℕ) (hcn : c ≤ ks.sum) (L P : ℕ → ℕ)
    (hL0 : L 0 = 0) (hLm : L m = c) (hLle : ∀ t ≤ m, L t ≤ m)
    (hLinj : ∀ t ≤ m, ∀ t' ≤ m, L t = L t' → t = t')
    (hPlt : ∀ t < m, P t < m) (hPinj : ∀ t < m, ∀ t' < m, P t = P t' → t = t')
    (hup : ∀ t < m, ∀ t' < m, P t + L t' = P t' + L t → t = t')
    (hdn : ∀ t < m, ∀ t' < m, L (t+1) + P t' = L (t'+1) + P t → t = t')
    (missing : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(c : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ s : ℤ, s ≠ -(c : ℤ) → s.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ s := by
  let n := ks.sum
  let a (j : ℕ) : ℕ := if j % 2 = 0 then L (j / 2) else n + m + 1 + P (j / 2)
  let b (j : ℕ) : ℤ := (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ)
  have aEven {j : ℕ} (h : j % 2 = 0) : a j = L (j / 2) := if_pos h
  have aOdd {j : ℕ} (h : j % 2 = 1) : a j = n + m + 1 + P (j / 2) := if_neg (by omega)
  have form (j : ℕ) : ∃ t, j = 2*t ∨ j = 2*t+1 := ⟨j/2, by omega⟩
  have aBelow {j : ℕ} (hj : j < 2*m+1) : a j < n + 2*m + 1 := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · rw [aEven (by omega)]
      have := hLle (2*t/2) (by omega)
      omega
    · rw [aOdd (by omega)]
      have := hPlt ((2*t+1)/2) (by omega)
      omega
  have aOutside {j : ℕ} (hj : j < 2*m+1) : a j ≤ m ∨ n + m < a j := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · rw [aEven (by omega)]
      exact Or.inl (hLle _ (by omega))
    · rw [aOdd (by omega)]
      omega
  have aInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : a i = a j) : i = j := by
    obtain ⟨t, rfl | rfl⟩ := form i <;> obtain ⟨t', rfl | rfl⟩ := form j
    · rw [aEven (by omega), aEven (by omega)] at eq
      have := hLinj _ (by omega) _ (by omega) eq
      omega
    · rw [aEven (by omega), aOdd (by omega)] at eq
      have := hLle (2*t/2) (by omega)
      omega
    · rw [aOdd (by omega), aEven (by omega)] at eq
      have := hLle (2*t'/2) (by omega)
      omega
    · rw [aOdd (by omega), aOdd (by omega)] at eq
      have := hPinj ((2*t+1)/2) (by omega) ((2*t'+1)/2) (by omega) (by omega)
      omega
  have bLast : b (2*m) = -(c : ℤ) := by
    simp only [b, if_neg (show ¬ 2*m+1 < 2*m+1 by omega)]
    rw [aEven (by omega : 0 % 2 = 0), aEven (by omega : (2*m) % 2 = 0),
      show 0/2 = 0 by rfl, show 2*m/2 = m by omega, hL0, hLm]
    simp
  have bUp {t : ℕ} (ht : t < m) : b (2*t) = (n : ℤ) + m + 1 + P t - L t := by
    simp only [b, if_pos (show 2*t+1 < 2*m+1 by omega)]
    rw [aOdd (by omega : (2*t+1) % 2 = 1), aEven (by omega : (2*t) % 2 = 0),
      show (2*t+1)/2 = t by omega, show 2*t/2 = t by omega]
    omega
  have bDown {t : ℕ} (ht : t < m) : b (2*t+1) = (L (t+1) : ℤ) - (n + m + 1 + P t) := by
    simp only [b, if_pos (show 2*t+1+1 < 2*m+1 by omega)]
    rw [aEven (by omega : (2*t+1+1) % 2 = 0), aOdd (by omega : (2*t+1) % 2 = 1),
      show (2*t+1+1)/2 = t+1 by omega, show (2*t+1)/2 = t by omega]
    omega
  have bForm {j : ℕ} (hj : j < 2*m+1) :
      (j = 2*m ∧ b j = -(c : ℤ)) ∨
      (∃ t < m, j = 2*t ∧ b j = (n : ℤ) + m + 1 + P t - L t) ∨
      (∃ t < m, j = 2*t+1 ∧ b j = (L (t+1) : ℤ) - (n + m + 1 + P t)) := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · by_cases h : t = m
      · subst h; exact Or.inl ⟨rfl, bLast⟩
      · exact Or.inr (Or.inl ⟨t, by omega, rfl, bUp (by omega)⟩)
    · exact Or.inr (Or.inr ⟨t, by omega, rfl, bDown (by omega)⟩)
  have bBand {j : ℕ} (hj : j < 2*m+1) :
      b j = -(c : ℤ) ∨ b j < -(n : ℤ) ∨ (n : ℤ) < b j := by
    rcases bForm hj with ⟨_, h⟩ | ⟨t, ht, _, h⟩ | ⟨t, ht, _, h⟩
    · exact Or.inl h
    · have := hLle t (by omega)
      right; right; rw [h]; omega
    · have := hLle (t+1) (by omega)
      right; left; rw [h]; omega
  have bInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : b i = b j) : i = j := by
    have hcm : c ≤ m := hLm ▸ hLle m le_rfl
    have hcn' := hcn
    rcases bForm hi with ⟨ei, hi'⟩ | ⟨t, ht, ei, hi'⟩ | ⟨t, ht, ei, hi'⟩ <;>
      rcases bForm hj with ⟨ej, hj'⟩ | ⟨t', ht', ej, hj'⟩ | ⟨t', ht', ej, hj'⟩ <;>
      rw [hi', hj'] at eq
    · omega
    · have := hLle t' (by omega); omega
    · have := hLle (t'+1) (by omega); omega
    · have := hLle t (by omega); omega
    · have := hup t ht t' ht' (by omega); omega
    · have := hLle t (by omega); have := hLle (t'+1) (by omega); omega
    · have := hLle (t+1) (by omega); omega
    · have := hLle t' (by omega); have := hLle (t+1) (by omega); omega
    · have := hdn t ht t' ht' (by omega); omega
  exact block_unused f bf jf df m c a b aBelow aOutside aInject (fun _ => rfl) bBand bInject
    missing

/-- Orders of the low and high labels for any closing value `1 ≤ c ≤ m`. -/
private theorem order_exists (m c : ℕ) (hc : 0 < c) (hcm : c ≤ m) :
    ∃ L P : ℕ → ℕ, L 0 = 0 ∧ L m = c ∧ (∀ t ≤ m, L t ≤ m) ∧
      (∀ t ≤ m, ∀ t' ≤ m, L t = L t' → t = t') ∧
      (∀ t < m, P t < m) ∧ (∀ t < m, ∀ t' < m, P t = P t' → t = t') ∧
      (∀ t < m, ∀ t' < m, P t + L t' = P t' + L t → t = t') ∧
      (∀ t < m, ∀ t' < m, L (t+1) + P t' = L (t'+1) + P t → t = t') := by
  by_cases hp : c % 2 = m % 2
  · refine ⟨fun t => if t < c then t else if t < m then t+1 else c, fun t => m - 1 - t,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hc]
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
  by_cases h2 : 2 ≤ c
  · refine ⟨fun t => if t + 2 ≤ c then t else if t + 2 ≤ m then t + 2
      else if t + 1 = m then c - 1 else c, fun t => m - 1 - t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
  · refine ⟨fun t => if t = 0 then 0 else m + 1 - t, fun t => t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega

/-- A layer closing with the signed value `s`, `1 ≤ |s| ≤ m`, around a labelling
that does not use `s`. Every other small unused value stays unused. -/
private theorem layer_signed {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m : ℕ) (s : ℤ) (hs : 1 ≤ s.natAbs) (hsm : s.natAbs ≤ m) (hsn : s.natAbs ≤ ks.sum)
    (free : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ t : ℤ, t ≠ s → t.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ t) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ t := by
  obtain ⟨L, P, hL0, hLm, hLle, hLinj, hPlt, hPinj, hup, hdn⟩ :=
    order_exists m s.natAbs (by omega) hsm
  rcases Int.natAbs_eq s with hpos | hneg
  · -- closing `+c`: reflect, close with `-c`, reflect back
    obtain ⟨r, br, jr, dr, rflip⟩ := reflected f bf jf df
    obtain ⟨g', bg', jg', dg', keep⟩ := layer_neg r br jr dr m s.natAbs hsn L P
      hL0 hLm hLle hLinj hPlt hPinj hup hdn
      (fun v hv => free v (by rw [rflip] at hv; omega))
    obtain ⟨g, bg, jg, dg, gflip⟩ := reflected g' bg' jg' dg'
    refine ⟨g, bg, jg, dg, ?_⟩
    intro t ht htn hft v hv
    rw [gflip] at hv
    exact keep (-t) (by omega) (by simpa using htn)
      (fun u hu => hft u (by rw [rflip] at hu; omega)) v (by omega)
  · obtain ⟨g, bg, jg, dg, keep⟩ := layer_neg f bf jf df m s.natAbs hsn L P
      hL0 hLm hLle hLinj hPlt hPinj hup hdn (fun v hv => free v (by omega))
    exact ⟨g, bg, jg, dg, fun t ht htn hft => keep t (by omega) htn hft⟩

/-- Wrap long circuits around a core, each closing with its own unused value. -/
private theorem wrap_signed (ks0 : List ℕ) (f0 : Vert ks0 → ℕ)
    (b0 : ∀ v, f0 v < ks0.sum) (j0 : Function.Injective f0)
    (d0 : Function.Injective (fun v => (f0 (next v) : ℤ) - (f0 v : ℕ))) :
    ∀ entries : List (ℕ × ℤ), (entries.map Prod.snd).Nodup →
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ ks0.sum ∧
        ∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ p.2) →
      ∃ f : Vert ((entries.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0) → ℕ,
        (∀ v, f v < ((entries.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0).sum) ∧
        Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
        ∀ t : ℤ, t ∉ entries.map Prod.snd → t.natAbs ≤ ks0.sum →
          (∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ t) →
          ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ t := by
  intro entries
  induction entries with
  | nil =>
    intro _ _
    exact ⟨f0, b0, j0, d0, fun t _ _ h => h⟩
  | cons p rest ih =>
    intro hnd hp
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨f, bf, jf, df, ff⟩ := ih hnd.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    obtain ⟨h1, hm, hn, hfree⟩ := hp p List.mem_cons_self
    have hsum : ks0.sum ≤ ((rest.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0).sum := by
      rw [List.sum_append]; omega
    obtain ⟨g, bg, jg, dg, fg⟩ := layer_signed f bf jf df p.1 p.2 h1 hm (by omega)
      (ff p.2 hnd.1 hn hfree)
    refine ⟨g, bg, jg, dg, ?_⟩
    intro t hnot htn hft
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    exact fg t hnot.1 (by omega) (ff t hnot.2 htn hft)

/-! New base tables: capped GDLs of `n·C₃` (`12 ≤ n ≤ 77`) with no difference of size at most `5`. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_12 : CappedGDL 5 0 12 :=
  certified (by norm_num) (by norm_num) #[1, 16, 27, 2, 33, 21, 3, 9, 28, 4, 31, 14, 5, 17, 35, 6, 19, 26, 7, 15, 25, 8, 30, 24, 10, 34, 23, 11, 32, 18, 12, 29, 20, 13, 22, 36] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_13 : CappedGDL 5 0 13 :=
  certified (by norm_num) (by norm_num) #[1, 16, 32, 2, 10, 31, 3, 20, 26, 4, 35, 17, 5, 30, 24, 6, 36, 14, 7, 39, 22, 8, 27, 15, 9, 33, 19, 11, 25, 37, 12, 21, 28, 13, 23, 34, 18, 38, 29] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_14 : CappedGDL 5 0 14 :=
  certified (by norm_num) (by norm_num) #[1, 23, 29, 2, 36, 20, 3, 24, 12, 4, 22, 31, 5, 37, 15, 6, 34, 14, 7, 38, 21, 8, 28, 39, 9, 17, 33, 10, 25, 35, 11, 18, 41, 13, 30, 42, 16, 40, 27, 19, 32, 26] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_15 : CappedGDL 5 0 15 :=
  certified (by norm_num) (by norm_num) #[1, 41, 30, 2, 25, 39, 3, 10, 21, 4, 35, 18, 5, 40, 15, 6, 23, 42, 7, 17, 33, 8, 36, 27, 9, 29, 37, 11, 45, 32, 12, 44, 24, 13, 26, 20, 14, 38, 22, 16, 31, 43, 19, 28, 34] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_16 : CappedGDL 5 0 16 :=
  certified (by norm_num) (by norm_num) #[1, 30, 37, 2, 41, 31, 3, 14, 29, 4, 35, 10, 5, 17, 40, 6, 42, 27, 7, 32, 20, 8, 34, 47, 9, 28, 46, 11, 44, 22, 12, 21, 43, 13, 19, 33, 15, 39, 23, 16, 48, 25, 18, 26, 36, 24, 45, 38] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_17 : CappedGDL 5 0 17 :=
  certified (by norm_num) (by norm_num) #[1, 45, 7, 2, 30, 10, 3, 28, 36, 4, 14, 47, 5, 44, 29, 6, 41, 19, 8, 37, 50, 9, 23, 38, 11, 49, 21, 12, 31, 42, 13, 43, 24, 15, 33, 40, 16, 32, 25, 17, 51, 35, 18, 27, 39, 20, 26, 46, 22, 48, 34] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_18 : CappedGDL 5 0 18 :=
  certified (by norm_num) (by norm_num) #[1, 8, 48, 2, 32, 10, 3, 39, 51, 4, 26, 14, 5, 21, 49, 6, 25, 46, 7, 45, 30, 9, 43, 37, 11, 24, 42, 12, 38, 31, 13, 22, 47, 15, 54, 33, 16, 40, 29, 17, 23, 50, 18, 41, 27, 19, 52, 35, 20, 34, 44, 28, 36, 53] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_19 : CappedGDL 5 0 19 :=
  certified (by norm_num) (by norm_num) #[1, 50, 44, 2, 35, 26, 3, 30, 52, 4, 56, 29, 5, 45, 13, 6, 53, 39, 7, 48, 28, 8, 23, 49, 9, 34, 24, 10, 19, 40, 11, 54, 18, 12, 20, 43, 14, 31, 37, 15, 46, 27, 16, 36, 55, 17, 41, 57, 21, 33, 47, 22, 51, 38, 25, 32, 42] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_20 : CappedGDL 5 0 20 :=
  certified (by norm_num) (by norm_num) #[1, 35, 48, 2, 27, 50, 3, 55, 41, 4, 58, 23, 5, 45, 12, 6, 18, 37, 7, 51, 60, 8, 57, 21, 9, 44, 38, 10, 46, 25, 11, 49, 29, 13, 19, 43, 14, 36, 26, 15, 56, 39, 16, 33, 59, 17, 28, 42, 20, 40, 31, 22, 53, 30, 24, 34, 52, 32, 47, 54] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_21 : CappedGDL 5 0 21 :=
  certified (by norm_num) (by norm_num) #[1, 36, 48, 2, 24, 33, 3, 40, 25, 4, 22, 28, 5, 61, 23, 6, 54, 62, 7, 45, 15, 8, 31, 44, 9, 43, 34, 10, 53, 47, 11, 58, 46, 12, 41, 57, 13, 38, 27, 14, 21, 42, 16, 56, 39, 17, 32, 60, 18, 50, 37, 19, 55, 35, 20, 51, 30, 26, 59, 52, 29, 49, 63] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_22 : CappedGDL 5 0 22 :=
  certified (by norm_num) (by norm_num) #[1, 32, 56, 2, 43, 37, 3, 13, 66, 4, 11, 26, 5, 18, 46, 6, 15, 40, 7, 63, 30, 8, 59, 39, 9, 35, 65, 10, 44, 61, 12, 47, 31, 14, 52, 22, 16, 64, 25, 17, 49, 42, 19, 58, 48, 20, 60, 33, 21, 57, 36, 23, 41, 55, 24, 51, 62, 27, 50, 38, 28, 34, 54, 29, 45, 53] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_23 : CappedGDL 5 0 23 :=
  certified (by norm_num) (by norm_num) #[1, 64, 56, 2, 45, 52, 3, 48, 62, 4, 50, 25, 5, 23, 39, 6, 35, 26, 7, 51, 33, 8, 65, 27, 9, 30, 15, 10, 34, 49, 11, 67, 18, 12, 61, 69, 13, 47, 37, 14, 24, 59, 16, 55, 44, 17, 29, 54, 19, 46, 32, 20, 43, 63, 21, 40, 68, 22, 60, 38, 28, 41, 58, 31, 57, 66, 36, 42, 53] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_24 : CappedGDL 5 0 24 :=
  certified (by norm_num) (by norm_num) #[1, 36, 42, 2, 67, 50, 3, 16, 64, 4, 41, 28, 5, 43, 69, 6, 30, 44, 7, 46, 40, 8, 31, 39, 9, 59, 37, 10, 63, 17, 11, 20, 32, 12, 68, 56, 13, 55, 45, 14, 61, 71, 15, 58, 38, 18, 62, 26, 19, 34, 53, 21, 49, 70, 22, 29, 47, 23, 48, 65, 24, 54, 35, 25, 66, 52, 27, 72, 57, 33, 60, 51] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_25 : CappedGDL 5 0 25 :=
  certified (by norm_num) (by norm_num) #[1, 32, 66, 2, 59, 23, 3, 52, 37, 4, 13, 45, 5, 44, 12, 6, 42, 55, 7, 14, 75, 8, 29, 21, 9, 49, 71, 10, 35, 64, 11, 31, 61, 15, 62, 34, 16, 43, 67, 17, 73, 28, 18, 24, 65, 19, 33, 48, 20, 30, 58, 22, 60, 40, 25, 70, 56, 26, 72, 63, 27, 46, 54, 36, 69, 53, 38, 50, 68, 39, 74, 51, 41, 57, 47] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_26 : CappedGDL 5 0 26 :=
  certified (by norm_num) (by norm_num) #[1, 35, 67, 2, 73, 62, 3, 36, 9, 4, 70, 44, 5, 24, 55, 6, 50, 34, 7, 15, 75, 8, 57, 39, 10, 38, 45, 11, 41, 59, 12, 27, 64, 13, 65, 22, 14, 54, 71, 16, 66, 52, 17, 42, 25, 18, 63, 48, 19, 33, 72, 20, 56, 78, 21, 69, 31, 23, 47, 74, 26, 68, 46, 28, 49, 61, 29, 40, 53, 30, 77, 43, 32, 58, 51, 37, 60, 76] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_27 : CappedGDL 5 0 27 :=
  certified (by norm_num) (by norm_num) #[1, 67, 15, 2, 53, 46, 3, 49, 74, 4, 21, 78, 5, 17, 64, 6, 51, 33, 7, 63, 16, 8, 52, 71, 9, 30, 50, 10, 19, 29, 11, 45, 68, 12, 76, 66, 13, 26, 34, 14, 41, 59, 18, 25, 60, 20, 79, 43, 22, 65, 35, 23, 54, 48, 24, 56, 32, 27, 75, 58, 28, 42, 81, 31, 55, 70, 36, 62, 47, 37, 73, 57, 38, 44, 72, 39, 61, 77, 40, 69, 80] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_28 : CappedGDL 5 0 28 :=
  certified (by norm_num) (by norm_num) #[1, 80, 72, 2, 36, 48, 3, 69, 43, 4, 28, 38, 5, 37, 77, 6, 56, 18, 7, 20, 65, 8, 30, 44, 9, 61, 54, 10, 67, 74, 11, 82, 40, 12, 51, 26, 13, 42, 75, 14, 78, 55, 15, 23, 76, 16, 59, 29, 17, 32, 49, 19, 50, 71, 21, 62, 27, 22, 68, 46, 24, 47, 84, 25, 73, 34, 31, 58, 64, 33, 53, 81, 35, 79, 63, 39, 57, 66, 41, 83, 52, 45, 70, 60] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_29 : CappedGDL 5 0 29 :=
  certified (by norm_num) (by norm_num) #[1, 38, 72, 2, 43, 9, 3, 75, 26, 4, 48, 13, 5, 29, 49, 6, 71, 85, 7, 60, 15, 8, 39, 68, 10, 80, 63, 11, 59, 21, 12, 81, 87, 14, 36, 61, 16, 23, 58, 17, 27, 45, 18, 31, 83, 19, 66, 50, 20, 76, 46, 22, 77, 65, 24, 47, 56, 25, 51, 62, 28, 40, 67, 30, 69, 44, 32, 70, 52, 33, 84, 55, 34, 64, 53, 35, 54, 86, 37, 79, 73, 41, 74, 82, 42, 78, 57] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_30 : CappedGDL 5 0 30 :=
  certified (by norm_num) (by norm_num) #[1, 33, 78, 2, 49, 23, 3, 21, 57, 4, 75, 11, 5, 25, 51, 6, 60, 84, 7, 74, 86, 8, 29, 44, 9, 16, 90, 10, 72, 55, 12, 67, 47, 13, 53, 37, 14, 52, 66, 15, 50, 38, 17, 70, 56, 18, 28, 80, 19, 41, 32, 20, 61, 30, 22, 35, 81, 24, 68, 62, 26, 65, 76, 27, 87, 54, 31, 89, 59, 34, 64, 83, 36, 73, 58, 39, 48, 82, 40, 46, 69, 42, 71, 79, 43, 85, 77, 45, 88, 63] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_31 : CappedGDL 5 0 31 :=
  certified (by norm_num) (by norm_num) #[1, 8, 39, 2, 12, 44, 3, 81, 33, 4, 40, 55, 5, 29, 71, 6, 32, 70, 7, 75, 53, 9, 89, 45, 10, 67, 18, 11, 93, 78, 13, 68, 85, 14, 37, 90, 15, 73, 28, 16, 46, 79, 17, 62, 42, 19, 59, 77, 20, 31, 80, 21, 34, 86, 22, 87, 54, 23, 43, 52, 24, 83, 65, 25, 50, 72, 26, 74, 63, 27, 64, 36, 30, 84, 49, 35, 47, 61, 38, 82, 88, 41, 69, 57, 48, 56, 91, 51, 92, 58, 60, 76, 66] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_32 : CappedGDL 5 0 32 :=
  certified (by norm_num) (by norm_num) #[1, 15, 62, 2, 11, 43, 3, 86, 19, 4, 46, 17, 5, 65, 39, 6, 37, 59, 7, 20, 82, 8, 60, 94, 9, 83, 56, 10, 33, 18, 12, 70, 64, 13, 90, 45, 14, 78, 93, 16, 34, 40, 21, 47, 95, 22, 58, 91, 23, 72, 42, 24, 80, 57, 25, 49, 79, 26, 87, 38, 27, 55, 75, 28, 74, 84, 29, 88, 71, 30, 68, 89, 31, 48, 67, 32, 77, 52, 35, 76, 66, 36, 63, 54, 41, 85, 92, 44, 73, 51, 50, 61, 96, 53, 69, 81] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_33 : CappedGDL 5 0 33 :=
  certified (by norm_num) (by norm_num) #[1, 15, 62, 2, 69, 75, 3, 66, 89, 4, 16, 59, 5, 50, 43, 6, 77, 36, 7, 71, 32, 8, 67, 86, 9, 51, 76, 10, 46, 98, 11, 38, 54, 12, 49, 87, 13, 33, 90, 14, 94, 42, 17, 83, 29, 18, 64, 45, 19, 73, 27, 20, 68, 31, 21, 99, 41, 22, 95, 79, 23, 56, 47, 24, 93, 60, 25, 57, 96, 26, 84, 40, 28, 81, 63, 30, 85, 53, 34, 78, 44, 35, 97, 80, 37, 58, 88, 39, 52, 92, 48, 55, 70, 61, 72, 82, 65, 74, 91] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_34 : CappedGDL 5 0 34 :=
  certified (by norm_num) (by norm_num) #[1, 15, 62, 2, 85, 75, 3, 76, 86, 4, 68, 47, 5, 22, 79, 6, 45, 51, 7, 81, 37, 8, 38, 66, 9, 70, 32, 10, 35, 72, 11, 92, 67, 12, 25, 18, 13, 58, 82, 14, 83, 46, 16, 100, 80, 17, 48, 56, 19, 65, 87, 20, 73, 96, 21, 63, 52, 23, 90, 31, 24, 94, 77, 26, 64, 40, 27, 95, 60, 28, 57, 69, 29, 36, 71, 30, 49, 93, 33, 74, 61, 34, 55, 91, 39, 101, 54, 41, 89, 53, 42, 97, 88, 43, 99, 59, 44, 78, 98, 50, 102, 84] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_35 : CappedGDL 5 0 35 :=
  certified (by norm_num) (by norm_num) #[1, 30, 13, 2, 79, 96, 3, 92, 38, 4, 29, 105, 5, 28, 47, 6, 78, 69, 7, 16, 98, 8, 87, 19, 9, 84, 23, 10, 101, 56, 11, 25, 60, 12, 76, 37, 14, 72, 46, 15, 54, 91, 17, 73, 95, 18, 49, 83, 20, 100, 70, 21, 62, 31, 22, 35, 55, 24, 81, 58, 26, 74, 85, 27, 90, 102, 32, 86, 80, 33, 51, 57, 34, 67, 75, 36, 43, 103, 39, 77, 59, 40, 66, 93, 41, 71, 63, 42, 52, 99, 44, 89, 82, 45, 97, 61, 48, 64, 88, 50, 94, 65, 53, 68, 104] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_36 : CappedGDL 5 0 36 :=
  certified (by norm_num) (by norm_num) #[1, 30, 13, 2, 56, 96, 3, 99, 43, 4, 35, 54, 5, 88, 75, 6, 85, 51, 7, 41, 67, 8, 63, 108, 9, 21, 72, 10, 87, 105, 11, 52, 94, 12, 101, 47, 14, 98, 36, 15, 37, 57, 16, 62, 69, 17, 83, 91, 18, 61, 97, 19, 42, 100, 20, 73, 48, 22, 33, 46, 23, 86, 80, 24, 81, 106, 25, 55, 93, 26, 76, 44, 27, 71, 92, 28, 60, 95, 29, 45, 59, 31, 58, 64, 32, 79, 53, 34, 90, 49, 38, 107, 84, 39, 78, 68, 40, 104, 77, 50, 102, 66, 65, 82, 74, 70, 103, 89] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_37 : CappedGDL 5 0 37 :=
  certified (by norm_num) (by norm_num) #[1, 32, 24, 2, 81, 18, 3, 33, 58, 4, 107, 54, 5, 92, 41, 6, 94, 83, 7, 88, 71, 8, 80, 100, 9, 62, 102, 10, 20, 35, 11, 27, 97, 12, 73, 82, 13, 110, 101, 14, 52, 60, 15, 91, 67, 16, 34, 111, 17, 86, 56, 19, 108, 59, 21, 68, 36, 22, 84, 90, 23, 106, 45, 25, 70, 104, 26, 43, 85, 28, 69, 48, 29, 42, 74, 30, 96, 77, 31, 66, 37, 38, 64, 103, 39, 63, 99, 40, 95, 53, 44, 87, 75, 46, 65, 72, 47, 93, 105, 49, 109, 76, 50, 98, 57, 51, 79, 61, 55, 78, 89] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_38 : CappedGDL 5 0 38 :=
  certified (by norm_num) (by norm_num) #[1, 20, 91, 2, 24, 17, 3, 41, 84, 4, 15, 42, 5, 44, 88, 6, 67, 33, 7, 92, 50, 8, 85, 100, 9, 64, 70, 10, 18, 75, 11, 94, 36, 12, 82, 106, 13, 107, 98, 14, 27, 103, 16, 104, 83, 19, 99, 51, 21, 69, 40, 22, 39, 81, 23, 76, 110, 25, 66, 113, 26, 62, 38, 28, 74, 54, 29, 87, 105, 30, 79, 102, 31, 71, 53, 32, 57, 73, 34, 46, 78, 35, 45, 90, 37, 111, 97, 43, 72, 109, 47, 61, 55, 48, 112, 59, 49, 114, 86, 52, 80, 101, 56, 65, 95, 58, 108, 68, 60, 93, 77, 63, 89, 96] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_39 : CappedGDL 5 0 39 :=
  certified (by norm_num) (by norm_num) #[1, 30, 110, 2, 36, 75, 3, 89, 83, 4, 40, 112, 5, 111, 34, 6, 76, 50, 7, 115, 59, 8, 20, 99, 9, 35, 93, 10, 91, 114, 11, 108, 85, 12, 31, 94, 13, 68, 41, 14, 78, 23, 15, 88, 58, 16, 25, 56, 17, 113, 79, 18, 70, 38, 19, 43, 105, 21, 61, 109, 22, 69, 82, 24, 39, 60, 26, 44, 90, 27, 80, 97, 28, 55, 87, 29, 74, 104, 32, 81, 42, 33, 107, 96, 37, 62, 45, 46, 57, 117, 47, 116, 100, 48, 64, 102, 49, 106, 71, 51, 84, 92, 52, 103, 66, 53, 95, 77, 54, 98, 67, 63, 73, 101, 65, 72, 86] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_40 : CappedGDL 5 0 40 :=
  certified (by norm_num) (by norm_num) #[1, 107, 53, 2, 54, 76, 3, 97, 83, 4, 22, 35, 5, 79, 20, 6, 17, 85, 7, 21, 40, 8, 81, 33, 9, 19, 73, 10, 80, 101, 11, 104, 116, 12, 119, 47, 13, 69, 26, 14, 113, 84, 15, 74, 37, 16, 112, 105, 18, 68, 57, 23, 39, 64, 24, 111, 71, 25, 106, 44, 27, 70, 43, 28, 90, 60, 29, 108, 115, 30, 58, 48, 31, 63, 109, 32, 67, 100, 34, 65, 94, 36, 77, 92, 38, 114, 59, 41, 61, 99, 42, 86, 78, 45, 87, 95, 46, 82, 91, 49, 55, 102, 50, 117, 56, 51, 88, 118, 52, 103, 75, 62, 120, 96, 66, 93, 110, 72, 98, 89] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_41 : CappedGDL 5 0 41 :=
  certified (by norm_num) (by norm_num) #[1, 111, 59, 2, 58, 85, 3, 119, 53, 4, 80, 116, 5, 68, 81, 6, 93, 14, 7, 79, 56, 8, 16, 110, 9, 94, 103, 10, 78, 19, 11, 57, 47, 12, 52, 101, 13, 84, 100, 15, 105, 54, 17, 48, 117, 18, 35, 109, 20, 42, 90, 21, 40, 118, 22, 123, 50, 23, 106, 45, 24, 113, 66, 25, 32, 43, 26, 86, 51, 27, 91, 60, 28, 114, 39, 29, 72, 55, 30, 92, 49, 31, 65, 38, 33, 63, 107, 34, 104, 122, 36, 71, 77, 37, 87, 115, 41, 88, 108, 44, 73, 97, 46, 99, 67, 61, 112, 75, 62, 120, 96, 64, 76, 121, 69, 83, 98, 70, 102, 82, 74, 95, 89] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_42 : CappedGDL 5 0 42 :=
  certified (by norm_num) (by norm_num) #[1, 124, 86, 2, 19, 55, 3, 90, 75, 4, 46, 84, 5, 113, 32, 6, 25, 72, 7, 83, 49, 8, 80, 58, 9, 23, 96, 10, 98, 43, 11, 24, 18, 12, 87, 42, 13, 61, 22, 14, 45, 107, 15, 33, 88, 16, 76, 63, 17, 78, 101, 20, 97, 57, 21, 99, 41, 26, 111, 126, 27, 54, 106, 28, 44, 95, 29, 100, 64, 30, 74, 94, 31, 40, 79, 34, 123, 60, 35, 115, 91, 36, 77, 59, 37, 105, 53, 38, 104, 116, 39, 69, 109, 47, 71, 93, 48, 85, 119, 50, 56, 112, 51, 114, 82, 52, 62, 120, 65, 73, 108, 66, 92, 117, 67, 110, 121, 68, 118, 125, 70, 102, 81, 89, 122, 103] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_43 : CappedGDL 5 0 43 :=
  certified (by norm_num) (by norm_num) #[1, 102, 117, 2, 26, 105, 3, 103, 88, 4, 75, 104, 5, 95, 70, 6, 50, 111, 7, 69, 59, 8, 91, 122, 9, 22, 47, 10, 109, 93, 11, 121, 17, 12, 52, 58, 13, 86, 49, 14, 53, 61, 15, 84, 126, 16, 74, 35, 18, 46, 128, 19, 127, 98, 20, 100, 78, 21, 115, 83, 23, 118, 43, 24, 38, 85, 25, 44, 36, 27, 97, 67, 28, 60, 37, 29, 55, 123, 30, 48, 99, 31, 81, 108, 32, 68, 77, 33, 71, 82, 34, 79, 125, 39, 114, 51, 40, 106, 129, 41, 76, 119, 42, 90, 63, 45, 101, 87, 54, 64, 124, 56, 89, 110, 57, 94, 116, 62, 92, 112, 65, 120, 72, 66, 73, 107, 80, 96, 113] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_44 : CappedGDL 5 0 44 :=
  certified (by norm_num) (by norm_num) #[1, 53, 126, 2, 73, 13, 3, 23, 72, 4, 78, 124, 5, 71, 116, 6, 29, 94, 7, 17, 51, 8, 56, 120, 9, 20, 76, 10, 107, 115, 11, 36, 96, 12, 54, 90, 14, 108, 50, 15, 98, 52, 16, 128, 42, 18, 99, 92, 19, 35, 123, 21, 105, 87, 22, 61, 55, 24, 85, 46, 25, 63, 114, 26, 59, 102, 27, 132, 119, 28, 47, 91, 30, 80, 117, 31, 109, 88, 32, 62, 75, 33, 74, 49, 34, 127, 93, 37, 129, 101, 38, 113, 86, 39, 57, 104, 40, 66, 95, 41, 121, 79, 43, 65, 118, 44, 112, 97, 45, 100, 69, 48, 83, 110, 58, 130, 81, 60, 122, 70, 64, 131, 111, 67, 125, 84, 68, 82, 103, 77, 89, 106] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_45 : CappedGDL 5 0 45 :=
  certified (by norm_num) (by norm_num) #[1, 53, 126, 2, 51, 36, 3, 22, 55, 4, 134, 120, 5, 73, 102, 6, 77, 70, 7, 18, 80, 8, 58, 65, 9, 29, 83, 10, 88, 47, 11, 75, 50, 12, 105, 81, 13, 112, 93, 14, 31, 127, 15, 131, 68, 16, 41, 108, 17, 130, 43, 19, 56, 128, 20, 54, 124, 21, 86, 57, 23, 76, 119, 24, 79, 85, 25, 109, 91, 26, 66, 38, 27, 122, 82, 28, 64, 95, 30, 71, 92, 32, 113, 48, 33, 45, 60, 34, 116, 125, 35, 94, 46, 37, 111, 135, 39, 100, 132, 40, 103, 72, 42, 117, 59, 44, 129, 52, 49, 118, 96, 61, 107, 121, 62, 89, 133, 63, 110, 101, 67, 123, 90, 69, 99, 115, 74, 97, 87, 78, 104, 98, 84, 106, 114] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_46 : CappedGDL 5 0 46 :=
  certified (by norm_num) (by norm_num) #[1, 55, 126, 2, 82, 88, 3, 105, 25, 4, 119, 11, 5, 57, 24, 6, 29, 115, 7, 52, 127, 8, 112, 92, 9, 121, 98, 10, 30, 107, 12, 65, 38, 13, 101, 53, 14, 33, 63, 15, 128, 114, 16, 41, 104, 17, 91, 61, 18, 113, 54, 19, 100, 37, 20, 102, 71, 21, 78, 111, 22, 87, 96, 23, 67, 79, 26, 116, 58, 27, 103, 94, 28, 117, 124, 31, 122, 132, 32, 99, 44, 34, 50, 77, 35, 135, 64, 36, 49, 108, 39, 86, 76, 40, 125, 75, 42, 66, 95, 43, 83, 59, 45, 93, 51, 46, 110, 131, 47, 97, 134, 48, 56, 73, 60, 74, 129, 62, 84, 123, 68, 106, 138, 69, 137, 80, 70, 85, 136, 72, 130, 89, 81, 109, 120, 90, 133, 118] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_47 : CappedGDL 5 0 47 :=
  certified (by norm_num) (by norm_num) #[1, 93, 71, 2, 50, 80, 3, 14, 114, 4, 51, 11, 5, 68, 41, 6, 111, 81, 7, 76, 65, 8, 59, 87, 9, 84, 102, 10, 105, 137, 12, 45, 57, 13, 141, 132, 15, 97, 47, 16, 122, 104, 17, 136, 83, 18, 52, 90, 19, 113, 31, 20, 33, 121, 21, 98, 64, 22, 123, 85, 23, 44, 100, 24, 108, 91, 25, 139, 125, 26, 106, 46, 27, 49, 116, 28, 131, 118, 29, 110, 135, 30, 127, 72, 32, 55, 63, 34, 73, 82, 35, 95, 115, 36, 67, 138, 37, 107, 70, 38, 78, 54, 39, 53, 60, 40, 66, 124, 42, 92, 134, 43, 62, 89, 48, 101, 117, 56, 120, 112, 58, 126, 77, 61, 140, 96, 69, 130, 79, 74, 128, 99, 75, 119, 129, 86, 103, 109, 88, 133, 94] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_48 : CappedGDL 5 0 48 :=
  certified (by norm_num) (by norm_num) #[1, 138, 14, 2, 15, 37, 3, 49, 125, 4, 78, 139, 5, 127, 111, 6, 126, 28, 7, 19, 98, 8, 26, 123, 9, 93, 32, 10, 27, 89, 11, 103, 36, 12, 130, 29, 13, 72, 105, 16, 66, 73, 17, 108, 75, 18, 61, 80, 20, 141, 67, 21, 68, 117, 22, 59, 95, 23, 34, 92, 24, 79, 102, 25, 31, 88, 30, 46, 90, 33, 64, 84, 35, 121, 56, 38, 120, 109, 39, 99, 87, 40, 104, 60, 41, 112, 71, 42, 69, 135, 43, 94, 133, 44, 137, 100, 45, 77, 131, 47, 110, 124, 48, 101, 74, 50, 91, 82, 51, 81, 115, 52, 132, 86, 53, 62, 129, 54, 119, 134, 55, 76, 114, 57, 113, 142, 58, 106, 96, 63, 136, 144, 65, 143, 107, 70, 140, 85, 83, 118, 128, 97, 122, 116] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_49 : CappedGDL 5 0 49 :=
  certified (by norm_num) (by norm_num) #[1, 26, 71, 2, 106, 29, 3, 121, 34, 4, 110, 13, 5, 147, 89, 6, 15, 124, 7, 50, 138, 8, 139, 16, 9, 119, 108, 10, 37, 60, 11, 51, 120, 12, 24, 146, 14, 140, 35, 17, 133, 86, 18, 65, 78, 19, 99, 115, 20, 53, 79, 21, 113, 142, 22, 32, 144, 23, 126, 75, 25, 82, 101, 27, 85, 46, 28, 76, 42, 30, 41, 58, 31, 118, 77, 33, 103, 137, 36, 43, 127, 38, 117, 64, 39, 129, 62, 40, 95, 52, 44, 83, 132, 45, 123, 116, 47, 136, 72, 48, 143, 63, 49, 80, 104, 54, 68, 128, 55, 114, 97, 56, 141, 69, 57, 125, 93, 59, 94, 88, 61, 81, 122, 66, 131, 96, 67, 109, 87, 70, 91, 135, 73, 105, 111, 74, 92, 107, 84, 145, 100, 90, 98, 134, 102, 130, 112] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_50 : CappedGDL 5 0 50 :=
  certified (by norm_num) (by norm_num) #[1, 30, 111, 2, 28, 113, 3, 148, 53, 4, 138, 82, 5, 128, 144, 6, 133, 146, 7, 27, 71, 8, 129, 150, 9, 141, 134, 10, 120, 26, 11, 77, 130, 12, 84, 125, 13, 149, 109, 14, 147, 39, 15, 57, 124, 16, 116, 25, 17, 69, 91, 18, 36, 145, 19, 110, 34, 20, 58, 38, 21, 31, 102, 22, 96, 45, 23, 117, 37, 24, 107, 90, 29, 126, 74, 32, 140, 67, 33, 106, 87, 35, 63, 127, 40, 115, 105, 41, 78, 101, 42, 93, 99, 43, 100, 112, 44, 143, 88, 46, 104, 118, 47, 54, 136, 48, 132, 89, 49, 114, 83, 50, 97, 108, 51, 94, 64, 52, 85, 73, 55, 70, 79, 56, 80, 119, 59, 76, 121, 60, 139, 131, 61, 92, 122, 62, 81, 137, 65, 142, 103, 66, 98, 72, 68, 123, 95, 75, 135, 86] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_51 : CappedGDL 5 0 51 :=
  certified (by norm_num) (by norm_num) #[1, 34, 96, 2, 151, 33, 3, 141, 147, 4, 118, 146, 5, 26, 12, 6, 50, 27, 7, 21, 88, 8, 102, 45, 9, 101, 71, 10, 94, 113, 11, 74, 103, 13, 131, 64, 14, 145, 128, 15, 142, 31, 16, 24, 125, 17, 56, 108, 18, 152, 114, 19, 148, 69, 20, 111, 28, 22, 79, 119, 23, 122, 67, 25, 104, 138, 29, 39, 77, 30, 127, 63, 32, 52, 116, 35, 51, 129, 36, 140, 72, 37, 153, 82, 38, 121, 144, 40, 106, 81, 41, 149, 123, 42, 57, 48, 43, 80, 53, 44, 100, 130, 46, 132, 66, 47, 95, 107, 49, 90, 137, 54, 105, 112, 55, 136, 83, 58, 126, 135, 59, 84, 134, 60, 133, 99, 61, 87, 76, 62, 98, 86, 65, 110, 97, 68, 85, 117, 70, 139, 92, 73, 150, 91, 75, 93, 115, 78, 109, 120, 89, 143, 124] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_52 : CappedGDL 5 0 52 :=
  certified (by norm_num) (by norm_num) #[1, 34, 96, 2, 113, 33, 3, 73, 103, 4, 143, 137, 5, 154, 49, 6, 75, 90, 7, 13, 35, 8, 149, 47, 9, 84, 22, 10, 108, 32, 11, 127, 94, 12, 142, 102, 14, 128, 85, 15, 152, 24, 16, 104, 23, 17, 37, 46, 18, 82, 95, 19, 86, 40, 20, 130, 52, 21, 67, 125, 25, 57, 146, 26, 119, 68, 27, 144, 106, 28, 132, 150, 29, 43, 145, 30, 81, 97, 31, 115, 134, 36, 135, 105, 38, 111, 92, 39, 77, 98, 41, 147, 91, 42, 59, 100, 44, 129, 69, 45, 123, 131, 48, 151, 136, 50, 110, 76, 51, 122, 61, 53, 107, 117, 54, 99, 62, 55, 141, 118, 56, 153, 80, 58, 65, 155, 60, 89, 78, 63, 87, 112, 64, 116, 139, 66, 93, 121, 70, 101, 138, 71, 120, 156, 72, 140, 124, 74, 133, 88, 79, 114, 126, 83, 109, 148] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_53 : CappedGDL 5 0 53 :=
  certified (by norm_num) (by norm_num) #[1, 34, 96, 2, 132, 122, 3, 84, 127, 4, 141, 26, 5, 79, 93, 6, 145, 23, 7, 121, 133, 8, 37, 77, 9, 30, 102, 10, 100, 110, 11, 131, 115, 12, 144, 87, 13, 111, 61, 14, 22, 45, 15, 91, 40, 16, 117, 94, 17, 51, 25, 18, 156, 39, 19, 89, 105, 20, 80, 107, 21, 63, 128, 24, 55, 92, 27, 137, 67, 28, 41, 146, 29, 112, 71, 31, 124, 50, 32, 147, 44, 33, 118, 66, 35, 138, 65, 36, 109, 75, 38, 120, 152, 42, 86, 57, 43, 97, 148, 46, 123, 99, 47, 103, 90, 48, 73, 157, 49, 88, 151, 52, 101, 108, 53, 140, 134, 54, 150, 136, 56, 74, 119, 58, 153, 125, 59, 126, 106, 60, 135, 98, 62, 81, 159, 64, 114, 155, 68, 83, 113, 69, 158, 78, 70, 116, 142, 72, 129, 149, 76, 82, 130, 85, 154, 143, 95, 104, 139] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_54 : CappedGDL 5 0 54 :=
  certified (by norm_num) (by norm_num) #[1, 34, 96, 2, 45, 143, 3, 73, 130, 4, 48, 107, 5, 97, 122, 6, 85, 121, 7, 87, 61, 8, 20, 65, 9, 137, 88, 10, 144, 134, 11, 148, 82, 12, 151, 71, 13, 66, 41, 14, 46, 115, 15, 119, 42, 16, 132, 32, 17, 126, 133, 18, 100, 54, 19, 157, 110, 21, 127, 35, 22, 30, 40, 23, 70, 104, 24, 136, 93, 25, 101, 139, 26, 116, 64, 27, 53, 120, 28, 79, 102, 29, 117, 135, 31, 72, 114, 33, 141, 152, 36, 162, 145, 37, 140, 77, 38, 156, 98, 39, 154, 125, 43, 128, 50, 44, 105, 75, 47, 62, 81, 49, 112, 161, 51, 86, 113, 52, 108, 84, 55, 146, 76, 56, 142, 91, 57, 111, 99, 58, 158, 147, 59, 83, 103, 60, 159, 150, 63, 94, 124, 67, 95, 155, 68, 149, 74, 69, 90, 106, 78, 118, 131, 80, 89, 153, 92, 138, 160, 109, 123, 129] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_55 : CappedGDL 5 0 55 :=
  certified (by norm_num) (by norm_num) #[1, 106, 69, 2, 131, 42, 3, 40, 123, 4, 31, 63, 5, 23, 46, 6, 79, 88, 7, 164, 122, 8, 139, 133, 9, 115, 165, 10, 130, 91, 11, 52, 66, 12, 146, 99, 13, 67, 135, 14, 107, 32, 15, 41, 127, 16, 98, 108, 17, 60, 80, 18, 128, 78, 19, 84, 27, 20, 153, 47, 21, 34, 121, 22, 111, 145, 24, 93, 37, 25, 92, 152, 26, 116, 156, 28, 74, 44, 29, 100, 112, 30, 124, 103, 33, 64, 53, 35, 148, 105, 36, 97, 160, 38, 157, 48, 39, 143, 158, 43, 109, 55, 45, 70, 76, 49, 141, 77, 50, 95, 73, 51, 149, 87, 54, 129, 159, 56, 147, 154, 57, 96, 151, 58, 82, 110, 59, 136, 144, 61, 162, 138, 62, 114, 150, 65, 94, 113, 68, 140, 161, 71, 155, 120, 72, 142, 89, 75, 126, 101, 81, 134, 90, 83, 125, 163, 85, 132, 117, 86, 102, 119, 104, 137, 118] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_56 : CappedGDL 5 0 56 :=
  certified (by norm_num) (by norm_num) #[1, 102, 96, 2, 40, 125, 3, 53, 142, 4, 58, 51, 5, 153, 119, 6, 113, 146, 7, 90, 111, 8, 65, 162, 9, 60, 122, 10, 112, 147, 11, 39, 50, 12, 115, 63, 13, 95, 73, 14, 101, 84, 15, 28, 151, 16, 76, 168, 17, 141, 120, 18, 57, 116, 19, 160, 55, 20, 148, 70, 21, 109, 136, 22, 149, 167, 23, 131, 46, 24, 92, 79, 25, 91, 152, 26, 33, 98, 27, 145, 38, 29, 133, 62, 30, 52, 126, 31, 103, 89, 32, 47, 138, 34, 154, 135, 35, 43, 137, 36, 56, 81, 37, 121, 165, 41, 105, 78, 42, 132, 106, 44, 87, 123, 45, 161, 85, 48, 93, 68, 49, 164, 110, 54, 127, 83, 59, 129, 67, 61, 117, 71, 64, 150, 156, 66, 97, 139, 69, 118, 134, 72, 143, 166, 74, 108, 140, 75, 155, 107, 77, 158, 130, 80, 99, 157, 82, 94, 163, 86, 100, 124, 88, 114, 144, 104, 159, 128] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_57 : CappedGDL 5 0 57 :=
  certified (by norm_num) (by norm_num) #[1, 163, 33, 2, 142, 121, 3, 131, 46, 4, 93, 86, 5, 38, 151, 6, 166, 119, 7, 28, 164, 8, 108, 36, 9, 125, 80, 10, 57, 124, 11, 148, 72, 12, 34, 49, 13, 67, 128, 14, 94, 105, 15, 61, 157, 16, 75, 152, 17, 37, 63, 18, 81, 122, 19, 130, 111, 20, 76, 90, 21, 109, 69, 22, 29, 82, 23, 47, 96, 24, 40, 65, 25, 117, 64, 26, 120, 68, 27, 169, 85, 30, 103, 133, 31, 114, 132, 32, 146, 165, 35, 43, 161, 39, 91, 126, 41, 113, 168, 42, 154, 66, 44, 92, 56, 45, 143, 156, 48, 170, 62, 50, 110, 144, 51, 135, 158, 52, 84, 101, 53, 129, 79, 54, 118, 88, 55, 99, 136, 58, 162, 137, 59, 150, 139, 60, 141, 123, 70, 138, 167, 71, 116, 100, 73, 115, 95, 74, 159, 97, 77, 127, 83, 78, 106, 171, 87, 149, 155, 89, 160, 145, 98, 134, 107, 102, 153, 140, 104, 147, 112] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_58 : CappedGDL 5 0 58 :=
  certified (by norm_num) (by norm_num) #[1, 148, 7, 2, 67, 172, 3, 73, 46, 4, 135, 88, 5, 14, 91, 6, 80, 110, 8, 25, 139, 9, 132, 121, 10, 106, 68, 11, 173, 51, 12, 116, 130, 13, 174, 31, 15, 65, 131, 16, 109, 163, 17, 79, 154, 18, 99, 144, 19, 111, 56, 20, 92, 50, 21, 133, 41, 22, 77, 156, 23, 125, 37, 24, 122, 33, 26, 153, 72, 27, 95, 62, 28, 39, 164, 29, 166, 158, 30, 124, 96, 32, 123, 146, 34, 76, 97, 35, 75, 85, 36, 157, 147, 38, 66, 102, 40, 64, 47, 42, 83, 127, 43, 151, 115, 44, 108, 171, 45, 60, 118, 48, 119, 71, 49, 137, 70, 52, 170, 101, 53, 61, 128, 54, 140, 78, 55, 89, 149, 57, 141, 159, 58, 117, 129, 59, 142, 103, 63, 120, 169, 69, 100, 81, 74, 113, 87, 82, 138, 165, 84, 136, 162, 86, 168, 143, 90, 112, 155, 93, 126, 161, 94, 167, 145, 98, 104, 152, 105, 134, 150, 107, 114, 160] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_59 : CappedGDL 5 0 59 :=
  certified (by norm_num) (by norm_num) #[1, 125, 175, 2, 128, 171, 3, 163, 78, 4, 158, 85, 5, 72, 140, 6, 147, 166, 7, 61, 159, 8, 143, 40, 9, 142, 83, 10, 103, 131, 11, 52, 112, 12, 102, 18, 13, 94, 79, 14, 118, 41, 15, 154, 43, 16, 144, 29, 17, 136, 114, 19, 55, 90, 20, 164, 110, 21, 74, 151, 22, 73, 98, 23, 37, 148, 24, 104, 120, 25, 35, 153, 26, 141, 150, 27, 130, 106, 28, 129, 81, 30, 62, 168, 31, 39, 113, 32, 145, 84, 33, 115, 89, 34, 51, 165, 36, 121, 91, 38, 87, 133, 42, 162, 82, 44, 127, 111, 45, 69, 96, 46, 117, 155, 47, 86, 92, 48, 109, 65, 49, 170, 156, 50, 149, 100, 53, 93, 116, 54, 123, 160, 56, 101, 173, 57, 132, 161, 58, 88, 177, 59, 135, 124, 60, 71, 176, 63, 126, 157, 64, 122, 169, 66, 139, 97, 67, 80, 167, 68, 146, 137, 70, 134, 77, 75, 108, 174, 76, 172, 138, 95, 152, 105, 99, 119, 107] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_60 : CappedGDL 5 0 60 :=
  certified (by norm_num) (by norm_num) #[1, 66, 102, 2, 79, 169, 3, 145, 21, 4, 140, 15, 5, 36, 152, 6, 173, 128, 7, 109, 59, 8, 46, 64, 9, 62, 25, 10, 134, 68, 11, 107, 28, 12, 127, 166, 13, 85, 91, 14, 133, 105, 16, 72, 113, 17, 52, 32, 18, 35, 67, 19, 141, 99, 20, 48, 56, 22, 155, 167, 23, 93, 150, 24, 103, 97, 26, 115, 179, 27, 61, 111, 29, 174, 135, 30, 121, 147, 31, 177, 84, 33, 180, 159, 34, 129, 94, 37, 57, 142, 38, 165, 146, 39, 120, 160, 40, 95, 86, 41, 54, 106, 42, 154, 131, 43, 116, 137, 44, 138, 163, 45, 143, 53, 47, 178, 119, 49, 148, 164, 50, 69, 117, 51, 78, 92, 55, 156, 112, 58, 87, 96, 60, 171, 73, 63, 100, 90, 65, 88, 176, 70, 130, 118, 71, 149, 125, 74, 161, 136, 75, 82, 162, 76, 139, 108, 77, 124, 110, 80, 126, 168, 81, 114, 157, 83, 158, 151, 89, 175, 153, 98, 122, 132, 101, 123, 172, 104, 170, 144] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_61 : CappedGDL 5 0 61 :=
  certified (by norm_num) (by norm_num) #[1, 66, 181, 2, 79, 168, 3, 98, 21, 4, 34, 113, 5, 49, 175, 6, 128, 117, 7, 136, 163, 8, 153, 87, 9, 176, 141, 10, 172, 156, 11, 108, 144, 12, 131, 56, 13, 94, 20, 14, 170, 50, 15, 90, 132, 16, 123, 171, 17, 167, 180, 18, 40, 114, 19, 135, 84, 22, 146, 183, 23, 35, 80, 24, 126, 155, 25, 77, 37, 26, 137, 112, 27, 103, 64, 28, 81, 165, 29, 147, 105, 30, 110, 142, 31, 85, 157, 32, 48, 115, 33, 74, 46, 36, 177, 53, 38, 166, 60, 39, 179, 111, 41, 100, 55, 42, 152, 129, 43, 148, 51, 44, 61, 173, 45, 133, 101, 47, 96, 116, 52, 125, 151, 54, 63, 149, 57, 127, 138, 58, 161, 106, 59, 69, 169, 62, 122, 140, 65, 164, 118, 67, 86, 119, 68, 139, 78, 70, 120, 143, 71, 102, 109, 72, 178, 154, 73, 88, 82, 75, 121, 145, 76, 158, 95, 83, 174, 124, 89, 97, 182, 91, 134, 162, 92, 150, 107, 93, 99, 160, 104, 159, 130] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_62 : CappedGDL 5 0 62 :=
  certified (by norm_num) (by norm_num) #[1, 143, 137, 2, 102, 89, 3, 104, 41, 4, 167, 45, 5, 15, 96, 6, 134, 123, 7, 51, 21, 8, 145, 52, 9, 18, 49, 10, 74, 22, 11, 50, 77, 12, 32, 177, 13, 153, 80, 14, 121, 33, 16, 90, 125, 17, 132, 85, 19, 113, 165, 20, 48, 84, 23, 98, 156, 24, 65, 158, 25, 154, 173, 26, 106, 34, 27, 174, 82, 28, 116, 185, 29, 155, 161, 30, 178, 58, 31, 117, 135, 35, 75, 172, 36, 86, 119, 37, 128, 68, 38, 182, 83, 39, 73, 140, 40, 142, 126, 42, 55, 63, 43, 111, 164, 44, 129, 159, 46, 91, 186, 47, 69, 141, 53, 136, 150, 54, 146, 157, 56, 160, 138, 57, 94, 115, 59, 149, 79, 60, 120, 166, 61, 109, 163, 62, 183, 87, 64, 76, 118, 66, 162, 144, 67, 93, 175, 70, 148, 112, 71, 133, 124, 72, 127, 152, 78, 151, 101, 81, 88, 105, 92, 107, 168, 95, 184, 122, 97, 181, 130, 99, 176, 147, 100, 171, 139, 103, 179, 110, 108, 131, 169, 114, 180, 170] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_63 : CappedGDL 5 0 63 :=
  certified (by norm_num) (by norm_num) #[1, 52, 82, 2, 13, 50, 3, 139, 148, 4, 63, 172, 5, 87, 77, 6, 60, 135, 7, 102, 178, 8, 160, 90, 9, 99, 85, 10, 159, 176, 11, 173, 187, 12, 162, 109, 14, 38, 142, 15, 88, 48, 16, 47, 132, 17, 152, 115, 18, 97, 174, 19, 91, 141, 20, 53, 175, 21, 78, 32, 22, 57, 140, 23, 189, 144, 24, 113, 86, 25, 154, 43, 26, 96, 54, 27, 167, 101, 28, 93, 181, 29, 95, 131, 30, 184, 130, 31, 138, 164, 33, 40, 150, 34, 89, 121, 35, 74, 145, 36, 122, 62, 37, 158, 180, 39, 182, 123, 41, 59, 133, 42, 69, 147, 44, 106, 51, 45, 177, 68, 46, 161, 76, 49, 129, 120, 55, 108, 72, 56, 84, 94, 58, 73, 137, 61, 179, 83, 64, 169, 79, 65, 110, 166, 66, 186, 117, 67, 170, 75, 70, 151, 185, 71, 168, 100, 80, 103, 119, 81, 124, 105, 92, 111, 136, 98, 156, 104, 107, 127, 171, 112, 125, 146, 114, 143, 155, 116, 157, 163, 118, 165, 149, 126, 134, 183, 128, 188, 153] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_64 : CappedGDL 5 0 64 :=
  certified (by norm_num) (by norm_num) #[1, 132, 53, 2, 147, 102, 3, 160, 189, 4, 50, 123, 5, 116, 46, 6, 145, 61, 7, 43, 111, 8, 122, 57, 9, 185, 168, 10, 96, 174, 11, 95, 33, 12, 179, 121, 13, 72, 106, 14, 114, 127, 15, 63, 171, 16, 175, 58, 17, 135, 89, 18, 112, 142, 19, 99, 80, 20, 190, 93, 21, 59, 191, 22, 139, 128, 23, 31, 71, 24, 65, 119, 25, 151, 75, 26, 45, 82, 27, 136, 56, 28, 39, 158, 29, 51, 120, 30, 101, 74, 32, 49, 115, 34, 125, 88, 35, 157, 124, 36, 173, 126, 37, 104, 180, 38, 47, 182, 40, 161, 97, 41, 103, 159, 42, 84, 78, 44, 105, 186, 48, 60, 162, 52, 134, 183, 54, 107, 79, 55, 144, 118, 62, 172, 85, 64, 163, 169, 66, 156, 140, 67, 83, 133, 68, 153, 167, 69, 92, 150, 70, 77, 110, 73, 94, 181, 76, 86, 192, 81, 188, 149, 87, 113, 164, 90, 129, 184, 91, 148, 176, 98, 141, 165, 100, 177, 108, 109, 154, 130, 117, 137, 155, 131, 166, 146, 138, 170, 152, 143, 187, 178] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_65 : CappedGDL 5 0 65 :=
  certified (by norm_num) (by norm_num) #[1, 171, 93, 2, 102, 194, 3, 107, 12, 4, 169, 71, 5, 83, 118, 6, 95, 38, 7, 160, 35, 8, 101, 47, 9, 121, 49, 10, 55, 192, 11, 182, 135, 13, 108, 154, 14, 176, 67, 15, 57, 74, 16, 184, 84, 17, 45, 177, 18, 105, 170, 19, 52, 104, 20, 151, 188, 21, 130, 142, 22, 81, 167, 23, 98, 179, 24, 163, 82, 25, 116, 42, 26, 152, 145, 27, 161, 106, 28, 41, 146, 29, 103, 79, 30, 112, 156, 31, 78, 64, 32, 126, 62, 33, 51, 122, 34, 113, 133, 36, 50, 174, 37, 173, 72, 39, 58, 65, 40, 120, 59, 43, 115, 175, 44, 185, 119, 46, 100, 88, 48, 91, 75, 53, 168, 189, 54, 138, 193, 56, 124, 162, 60, 123, 164, 61, 110, 97, 63, 92, 128, 66, 183, 89, 68, 165, 155, 69, 136, 125, 70, 131, 140, 73, 139, 117, 76, 159, 186, 77, 187, 85, 80, 191, 166, 86, 94, 134, 87, 190, 147, 90, 148, 172, 96, 127, 137, 99, 150, 144, 109, 178, 129, 111, 141, 157, 114, 153, 132, 143, 149, 181, 158, 180, 195] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_66 : CappedGDL 5 0 66 :=
  certified (by norm_num) (by norm_num) #[1, 174, 93, 2, 129, 102, 3, 116, 63, 4, 155, 90, 5, 48, 186, 6, 33, 91, 7, 178, 94, 8, 151, 79, 9, 188, 47, 10, 109, 143, 11, 146, 162, 12, 31, 149, 13, 53, 156, 14, 114, 168, 15, 89, 133, 16, 76, 128, 17, 157, 64, 18, 132, 24, 19, 184, 161, 20, 40, 115, 21, 182, 103, 22, 104, 96, 23, 72, 163, 25, 35, 82, 26, 119, 195, 27, 173, 95, 28, 176, 46, 29, 183, 152, 30, 160, 136, 32, 97, 145, 34, 55, 153, 36, 131, 92, 37, 196, 49, 38, 180, 118, 39, 108, 197, 41, 125, 137, 42, 112, 169, 43, 67, 171, 44, 110, 193, 45, 98, 78, 50, 85, 99, 51, 66, 172, 52, 142, 198, 54, 164, 73, 56, 74, 106, 57, 179, 127, 58, 87, 71, 59, 192, 158, 60, 111, 70, 61, 123, 130, 62, 167, 69, 65, 177, 140, 68, 77, 113, 75, 154, 139, 80, 105, 185, 81, 175, 147, 83, 194, 100, 84, 126, 181, 86, 187, 141, 88, 134, 120, 101, 124, 191, 107, 148, 170, 117, 190, 165, 121, 159, 150, 122, 135, 166, 138, 144, 189] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_67 : CappedGDL 5 0 67 :=
  certified (by norm_num) (by norm_num) #[1, 194, 147, 2, 150, 28, 3, 190, 95, 4, 116, 153, 5, 164, 101, 6, 14, 75, 7, 128, 142, 8, 24, 17, 9, 155, 200, 10, 108, 179, 11, 21, 149, 12, 54, 20, 13, 93, 41, 15, 152, 163, 16, 72, 146, 18, 81, 102, 19, 103, 110, 22, 52, 64, 23, 183, 55, 25, 167, 195, 26, 118, 178, 27, 36, 117, 29, 176, 83, 30, 126, 40, 31, 180, 62, 32, 148, 131, 33, 87, 134, 34, 98, 121, 35, 111, 50, 37, 171, 67, 38, 107, 49, 39, 165, 136, 42, 71, 201, 43, 154, 86, 44, 143, 106, 45, 169, 91, 46, 114, 160, 47, 133, 166, 48, 186, 70, 51, 82, 99, 53, 59, 129, 56, 181, 158, 57, 144, 184, 58, 120, 156, 60, 168, 96, 61, 196, 161, 63, 76, 189, 65, 192, 125, 66, 175, 119, 68, 172, 84, 69, 159, 140, 73, 173, 124, 74, 157, 92, 77, 135, 187, 78, 104, 90, 79, 94, 182, 80, 137, 188, 85, 138, 170, 88, 127, 162, 89, 139, 198, 97, 122, 141, 100, 197, 177, 105, 132, 199, 109, 174, 115, 112, 130, 185, 113, 191, 151, 123, 145, 193] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_68 : CappedGDL 5 0 68 :=
  certified (by norm_num) (by norm_num) #[1, 26, 7, 2, 176, 144, 3, 16, 158, 4, 15, 53, 5, 91, 201, 6, 39, 170, 8, 67, 125, 9, 37, 86, 10, 77, 43, 11, 181, 114, 12, 101, 196, 13, 76, 194, 14, 140, 83, 17, 197, 153, 18, 63, 97, 19, 35, 119, 20, 175, 122, 21, 141, 168, 22, 73, 172, 23, 121, 130, 24, 173, 123, 25, 94, 169, 27, 146, 190, 28, 107, 133, 29, 129, 199, 30, 193, 59, 31, 70, 163, 32, 178, 100, 33, 147, 71, 34, 112, 165, 36, 166, 48, 38, 161, 152, 40, 120, 191, 41, 98, 162, 42, 157, 135, 44, 109, 150, 45, 82, 58, 46, 184, 64, 47, 113, 160, 49, 84, 56, 50, 68, 159, 51, 106, 200, 52, 185, 75, 54, 167, 136, 55, 74, 117, 57, 198, 87, 60, 116, 145, 61, 134, 155, 62, 143, 151, 65, 85, 192, 66, 118, 81, 69, 186, 132, 72, 183, 99, 78, 88, 142, 79, 139, 131, 80, 126, 105, 89, 177, 103, 90, 187, 148, 92, 164, 179, 93, 124, 174, 95, 137, 154, 96, 202, 182, 102, 204, 149, 104, 110, 195, 108, 156, 180, 111, 188, 171, 115, 127, 203, 128, 189, 138] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_69 : CappedGDL 5 0 69 :=
  certified (by norm_num) (by norm_num) #[1, 99, 198, 2, 113, 78, 3, 153, 86, 4, 202, 118, 5, 131, 200, 6, 172, 132, 7, 167, 125, 8, 185, 45, 9, 144, 187, 10, 195, 85, 11, 139, 41, 12, 152, 46, 13, 156, 76, 14, 54, 64, 15, 207, 126, 16, 191, 33, 17, 151, 42, 18, 112, 204, 19, 197, 141, 20, 142, 88, 21, 96, 69, 22, 73, 110, 23, 65, 127, 24, 87, 36, 25, 34, 91, 26, 143, 160, 27, 61, 174, 28, 102, 205, 29, 108, 164, 30, 48, 77, 31, 201, 188, 32, 183, 50, 35, 135, 80, 37, 192, 47, 38, 121, 159, 39, 134, 82, 40, 169, 130, 43, 93, 203, 44, 72, 190, 49, 180, 193, 51, 148, 179, 52, 140, 165, 53, 107, 122, 55, 157, 184, 56, 92, 168, 57, 147, 98, 58, 149, 90, 59, 114, 81, 60, 101, 162, 62, 206, 136, 63, 170, 124, 66, 189, 166, 67, 75, 105, 68, 116, 97, 70, 154, 94, 71, 120, 178, 74, 186, 89, 79, 161, 150, 83, 163, 155, 84, 129, 175, 95, 109, 196, 100, 173, 194, 103, 123, 176, 104, 111, 181, 106, 138, 171, 115, 182, 146, 117, 133, 145, 119, 158, 177, 128, 199, 137] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_70 : CappedGDL 5 0 70 :=
  certified (by norm_num) (by norm_num) #[1, 180, 106, 2, 21, 94, 3, 192, 53, 4, 73, 100, 5, 167, 174, 6, 31, 74, 7, 128, 152, 8, 117, 197, 9, 145, 168, 10, 56, 201, 11, 166, 176, 12, 34, 24, 13, 99, 195, 14, 140, 87, 15, 121, 95, 16, 33, 200, 17, 69, 49, 18, 76, 82, 19, 89, 129, 20, 135, 36, 22, 130, 111, 23, 161, 136, 25, 209, 203, 26, 139, 175, 27, 47, 79, 28, 208, 143, 29, 71, 206, 30, 64, 112, 32, 137, 103, 35, 132, 123, 37, 52, 184, 38, 177, 146, 39, 190, 163, 40, 108, 116, 41, 122, 77, 42, 149, 165, 43, 107, 186, 44, 115, 170, 45, 98, 60, 46, 202, 158, 48, 97, 169, 50, 142, 204, 51, 182, 92, 54, 91, 138, 55, 171, 88, 57, 156, 126, 58, 119, 164, 59, 109, 120, 61, 210, 148, 62, 147, 125, 63, 72, 172, 65, 205, 181, 66, 104, 160, 67, 93, 144, 68, 159, 124, 70, 101, 84, 75, 185, 118, 78, 189, 178, 80, 183, 155, 81, 102, 162, 83, 173, 131, 85, 207, 199, 86, 127, 193, 90, 157, 187, 96, 153, 114, 105, 194, 134, 110, 188, 133, 113, 196, 150, 141, 154, 198, 151, 179, 191] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_71 : CappedGDL 5 0 71 :=
  certified (by norm_num) (by norm_num) #[1, 164, 176, 2, 113, 32, 3, 106, 123, 4, 181, 205, 5, 134, 175, 6, 31, 189, 7, 166, 73, 8, 157, 72, 9, 53, 36, 10, 59, 115, 11, 86, 153, 12, 149, 40, 13, 98, 156, 14, 42, 199, 15, 209, 76, 16, 103, 48, 17, 159, 63, 18, 88, 162, 19, 204, 185, 20, 33, 114, 21, 119, 213, 22, 126, 202, 23, 168, 90, 24, 211, 81, 25, 118, 148, 26, 178, 91, 27, 34, 161, 28, 37, 163, 29, 165, 54, 30, 170, 125, 35, 70, 132, 38, 177, 187, 39, 47, 160, 41, 151, 145, 43, 111, 200, 44, 95, 82, 45, 105, 56, 46, 167, 186, 49, 128, 102, 50, 133, 85, 51, 147, 131, 52, 154, 180, 55, 121, 69, 57, 171, 80, 58, 201, 87, 60, 192, 75, 61, 195, 68, 62, 206, 93, 64, 183, 203, 65, 212, 74, 66, 173, 122, 67, 96, 144, 71, 191, 112, 77, 108, 135, 78, 92, 184, 79, 136, 179, 83, 138, 116, 84, 174, 104, 89, 150, 197, 94, 109, 210, 97, 188, 141, 99, 196, 142, 100, 169, 207, 101, 155, 137, 107, 146, 182, 110, 143, 208, 117, 139, 129, 120, 152, 194, 124, 140, 158, 127, 198, 190, 130, 193, 172] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_72 : CappedGDL 5 0 72 :=
  certified (by norm_num) (by norm_num) #[1, 111, 132, 2, 197, 95, 3, 35, 176, 4, 43, 182, 5, 147, 127, 6, 164, 48, 7, 119, 172, 8, 130, 85, 9, 163, 196, 10, 171, 81, 11, 175, 121, 12, 107, 194, 13, 104, 26, 14, 88, 154, 15, 158, 83, 16, 53, 142, 17, 198, 183, 18, 153, 113, 19, 94, 144, 20, 138, 117, 21, 76, 216, 22, 41, 71, 23, 116, 202, 24, 112, 54, 25, 151, 178, 27, 50, 63, 28, 110, 146, 29, 73, 152, 30, 77, 97, 31, 155, 166, 32, 70, 59, 33, 68, 181, 34, 60, 188, 36, 67, 89, 37, 184, 118, 38, 96, 167, 39, 102, 200, 40, 191, 103, 42, 208, 148, 44, 206, 56, 45, 149, 62, 46, 75, 165, 47, 101, 186, 49, 150, 156, 51, 207, 106, 52, 108, 100, 55, 98, 213, 57, 195, 90, 58, 126, 209, 61, 133, 185, 64, 145, 99, 65, 215, 72, 66, 84, 157, 69, 168, 79, 74, 204, 93, 78, 203, 177, 80, 160, 137, 82, 205, 180, 86, 143, 115, 87, 189, 173, 91, 211, 187, 92, 120, 161, 105, 139, 179, 109, 214, 192, 114, 124, 170, 122, 134, 159, 123, 190, 199, 125, 141, 210, 128, 136, 212, 129, 174, 135, 131, 201, 140, 162, 169, 193] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_73 : CappedGDL 5 0 73 :=
  certified (by norm_num) (by norm_num) #[1, 50, 147, 2, 118, 32, 3, 27, 219, 4, 139, 205, 5, 172, 33, 6, 98, 111, 7, 177, 100, 8, 157, 178, 9, 145, 82, 10, 38, 112, 11, 175, 126, 12, 158, 141, 13, 47, 104, 14, 45, 169, 15, 180, 197, 16, 70, 207, 17, 144, 74, 18, 108, 40, 19, 163, 199, 20, 55, 212, 21, 71, 156, 22, 60, 170, 23, 202, 57, 24, 204, 119, 25, 76, 138, 26, 94, 213, 28, 91, 41, 29, 72, 206, 30, 69, 171, 31, 37, 210, 34, 189, 78, 35, 188, 67, 36, 214, 52, 39, 61, 155, 42, 146, 120, 43, 116, 176, 44, 187, 166, 46, 132, 65, 48, 58, 142, 49, 113, 86, 51, 211, 135, 53, 151, 181, 54, 167, 194, 56, 133, 174, 59, 131, 183, 62, 218, 101, 63, 109, 121, 64, 185, 217, 66, 75, 90, 68, 193, 129, 73, 154, 165, 77, 203, 191, 79, 137, 160, 80, 198, 192, 81, 140, 122, 83, 182, 123, 84, 102, 209, 85, 125, 110, 87, 103, 186, 88, 149, 168, 89, 134, 96, 92, 162, 148, 93, 201, 153, 95, 173, 128, 97, 130, 107, 99, 216, 161, 105, 200, 208, 106, 159, 215, 114, 179, 150, 115, 195, 124, 117, 184, 164, 127, 152, 196, 136, 143, 190] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_74 : CappedGDL 5 0 74 :=
  certified (by norm_num) (by norm_num) #[1, 135, 147, 2, 101, 24, 3, 67, 217, 4, 197, 109, 5, 174, 185, 6, 152, 173, 7, 70, 215, 8, 220, 44, 9, 106, 129, 10, 172, 97, 11, 175, 76, 12, 144, 104, 13, 136, 19, 14, 157, 30, 15, 29, 194, 16, 60, 201, 17, 153, 58, 18, 107, 46, 20, 36, 150, 21, 192, 158, 22, 103, 82, 23, 110, 61, 25, 212, 118, 26, 119, 164, 27, 100, 161, 28, 196, 130, 31, 151, 206, 32, 81, 94, 33, 93, 159, 34, 145, 78, 35, 214, 177, 37, 105, 200, 38, 112, 189, 39, 155, 184, 40, 92, 57, 41, 123, 114, 42, 69, 87, 43, 73, 208, 45, 99, 91, 47, 64, 72, 48, 165, 117, 49, 77, 162, 50, 84, 199, 51, 90, 195, 52, 122, 83, 53, 124, 222, 54, 221, 211, 55, 134, 171, 56, 140, 218, 59, 169, 202, 62, 188, 116, 63, 193, 170, 65, 178, 154, 66, 125, 95, 68, 160, 207, 71, 198, 141, 74, 216, 126, 75, 85, 210, 79, 137, 143, 80, 131, 98, 86, 180, 168, 88, 163, 213, 89, 121, 186, 96, 138, 179, 102, 209, 182, 108, 139, 187, 111, 133, 219, 113, 156, 176, 115, 203, 183, 120, 127, 146, 128, 166, 181, 132, 167, 191, 142, 204, 149, 148, 205, 190] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_75 : CappedGDL 5 0 75 :=
  certified (by norm_num) (by norm_num) #[1, 135, 147, 2, 101, 24, 3, 205, 86, 4, 204, 22, 5, 225, 185, 6, 152, 99, 7, 171, 103, 8, 165, 31, 9, 100, 175, 10, 177, 213, 11, 160, 148, 12, 125, 118, 13, 145, 190, 14, 207, 92, 15, 150, 80, 16, 138, 161, 17, 112, 159, 18, 124, 212, 19, 133, 25, 20, 172, 144, 21, 142, 38, 23, 90, 49, 26, 155, 193, 27, 35, 217, 28, 218, 87, 29, 129, 71, 30, 132, 139, 32, 59, 221, 33, 97, 60, 34, 178, 167, 36, 67, 209, 37, 154, 110, 39, 116, 220, 40, 223, 102, 41, 98, 84, 42, 151, 181, 43, 113, 192, 44, 210, 119, 45, 126, 200, 46, 202, 215, 47, 58, 211, 48, 128, 162, 50, 85, 107, 51, 194, 76, 52, 170, 140, 53, 168, 105, 54, 106, 164, 55, 69, 208, 56, 72, 123, 57, 77, 121, 61, 173, 199, 62, 189, 157, 63, 187, 111, 64, 70, 180, 65, 94, 134, 66, 158, 127, 68, 216, 203, 73, 184, 81, 74, 143, 153, 75, 137, 176, 78, 156, 222, 79, 198, 117, 82, 130, 179, 83, 108, 169, 88, 120, 188, 89, 182, 149, 91, 214, 115, 93, 136, 195, 95, 166, 131, 96, 201, 219, 104, 191, 224, 109, 174, 183, 114, 197, 163, 122, 146, 206, 141, 196, 186] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_76 : CappedGDL 5 0 76 :=
  certified (by norm_num) (by norm_num) #[1, 213, 147, 2, 13, 109, 3, 180, 32, 4, 214, 17, 5, 123, 193, 6, 225, 49, 7, 146, 98, 8, 194, 141, 9, 132, 159, 10, 56, 142, 11, 174, 22, 12, 35, 151, 14, 82, 88, 15, 75, 227, 16, 197, 139, 18, 148, 204, 19, 106, 39, 20, 92, 120, 21, 43, 175, 23, 168, 215, 24, 37, 30, 25, 68, 161, 26, 90, 228, 27, 133, 145, 28, 69, 124, 29, 117, 38, 31, 46, 111, 33, 205, 182, 34, 85, 206, 36, 190, 66, 40, 84, 203, 41, 138, 81, 42, 176, 78, 44, 86, 100, 45, 187, 118, 47, 167, 122, 48, 188, 89, 50, 150, 113, 51, 108, 140, 52, 130, 76, 53, 189, 97, 54, 220, 126, 55, 62, 170, 57, 115, 217, 58, 216, 195, 59, 223, 152, 60, 158, 143, 61, 80, 192, 63, 185, 224, 64, 104, 199, 65, 156, 222, 67, 121, 196, 70, 160, 105, 71, 202, 211, 72, 221, 99, 73, 83, 198, 74, 177, 212, 77, 186, 91, 79, 171, 112, 87, 164, 200, 93, 219, 209, 94, 179, 154, 95, 169, 157, 96, 144, 207, 101, 184, 166, 102, 191, 163, 103, 183, 119, 107, 137, 153, 110, 181, 218, 114, 173, 131, 116, 165, 226, 125, 149, 201, 127, 135, 208, 128, 162, 136, 129, 210, 178, 134, 155, 172] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_c_77 : CappedGDL 5 0 77 :=
  certified (by norm_num) (by norm_num) #[1, 22, 223, 2, 29, 142, 3, 74, 130, 4, 176, 21, 5, 13, 98, 6, 163, 198, 7, 122, 64, 8, 188, 90, 9, 100, 194, 10, 141, 227, 11, 204, 80, 12, 108, 134, 14, 97, 53, 15, 200, 213, 16, 58, 51, 17, 185, 43, 18, 159, 63, 19, 225, 93, 20, 189, 228, 23, 171, 220, 24, 207, 95, 25, 149, 186, 26, 118, 208, 27, 157, 94, 28, 139, 214, 30, 104, 202, 31, 45, 114, 32, 172, 41, 33, 209, 154, 34, 231, 88, 35, 173, 121, 36, 84, 203, 37, 77, 49, 38, 160, 215, 39, 181, 89, 40, 205, 178, 42, 73, 226, 44, 158, 67, 46, 217, 187, 47, 211, 78, 48, 91, 135, 50, 150, 230, 52, 179, 132, 54, 138, 153, 55, 61, 168, 56, 155, 165, 57, 218, 113, 59, 164, 69, 60, 76, 126, 62, 174, 192, 65, 152, 193, 66, 195, 136, 68, 177, 143, 70, 191, 151, 71, 103, 182, 72, 145, 109, 75, 222, 169, 79, 156, 224, 81, 170, 129, 82, 115, 196, 83, 216, 201, 85, 180, 210, 86, 105, 128, 87, 112, 166, 92, 162, 116, 96, 212, 219, 99, 123, 117, 101, 110, 144, 102, 148, 199, 106, 167, 184, 107, 183, 175, 111, 147, 127, 119, 229, 140, 120, 131, 197, 124, 206, 146, 125, 137, 190, 133, 161, 221] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem base_cases_5 (n : ℕ) (hn : 12 ≤ n) (hm : n ≤ 7*12 - 7) : CappedGDL 5 0 n := by
  interval_cases n
  · exact certified_c_12
  · exact certified_c_13
  · exact certified_c_14
  · exact certified_c_15
  · exact certified_c_16
  · exact certified_c_17
  · exact certified_c_18
  · exact certified_c_19
  · exact certified_c_20
  · exact certified_c_21
  · exact certified_c_22
  · exact certified_c_23
  · exact certified_c_24
  · exact certified_c_25
  · exact certified_c_26
  · exact certified_c_27
  · exact certified_c_28
  · exact certified_c_29
  · exact certified_c_30
  · exact certified_c_31
  · exact certified_c_32
  · exact certified_c_33
  · exact certified_c_34
  · exact certified_c_35
  · exact certified_c_36
  · exact certified_c_37
  · exact certified_c_38
  · exact certified_c_39
  · exact certified_c_40
  · exact certified_c_41
  · exact certified_c_42
  · exact certified_c_43
  · exact certified_c_44
  · exact certified_c_45
  · exact certified_c_46
  · exact certified_c_47
  · exact certified_c_48
  · exact certified_c_49
  · exact certified_c_50
  · exact certified_c_51
  · exact certified_c_52
  · exact certified_c_53
  · exact certified_c_54
  · exact certified_c_55
  · exact certified_c_56
  · exact certified_c_57
  · exact certified_c_58
  · exact certified_c_59
  · exact certified_c_60
  · exact certified_c_61
  · exact certified_c_62
  · exact certified_c_63
  · exact certified_c_64
  · exact certified_c_65
  · exact certified_c_66
  · exact certified_c_67
  · exact certified_c_68
  · exact certified_c_69
  · exact certified_c_70
  · exact certified_c_71
  · exact certified_c_72
  · exact certified_c_73
  · exact certified_c_74
  · exact certified_c_75
  · exact certified_c_76
  · exact certified_c_77

/-- Cores of at least twelve triangles with `±1, …, ±5` unused. -/
private theorem core_unused5 (k : ℕ) (hk : 12 ≤ k) :
    ∃ f : Vert (List.replicate k 3) → ℕ, (∀ v, f v < (List.replicate k 3).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 5 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s := by
  obtain ⟨lab, h⟩ := all_capped_from 5 0 12 (by norm_num) (by norm_num) (by norm_num) base_cases_5 k hk
  obtain ⟨f, bf, jf, df, ff, _⟩ := labels_nat lab h.bounds h.label_inj h.diff_inj
    (fun s => 1 ≤ s.natAbs ∧ s.natAbs ≤ 5)
    (fun v hv => by
      have h1 := h.small_unused v
      rw [Int.abs_eq_natAbs] at h1
      omega)
    (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
  exact ⟨f, bf, jf, df, fun s h1 h2 => ff s ⟨h1, h2⟩⟩

/-- At least twelve triangles, and further odd circuits closing with distinct signed values
of size at most `5`. -/
private theorem family5_hasGDL (ks : List ℕ)
    (h : ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      12 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 5) :
    HasGDL ks := by
  obtain ⟨k, entries, hperm, hnd, hsize, hk, hsmall⟩ := h
  have hsum : (List.replicate k 3).sum = 3 * k := by simp [Nat.mul_comm]
  obtain ⟨f0, b0, j0, d0, u0⟩ := core_unused5 k hk
  obtain ⟨f, bf, jf, df, _⟩ := wrap_signed _ f0 b0 j0 d0 entries hnd (fun p hp => by
    obtain ⟨h1, h2⟩ := hsize p hp
    have h3 := hsmall p hp
    exact ⟨h1, h2, by omega, u0 p.2 h1 h3⟩)
  exact DistinctOddGDL.hasGDL_perm hperm.symm (DistinctOddGDL.hasGDL_of_nat f bf jf df)

end TriWindow5

namespace OMA.R_arxiv_1908_11300_R1_H1_R4_H1_R1_H1_R1

open OMA.S_arxiv_1908_11300

/-!
New cores: `k ≥ 12` triangles with no difference of size at most `5` (base tables for
`12 ≤ k ≤ 77`, then the triangle induction of arxiv-1908.11300.R1.H1.R1.H1, whose
layers only add differences of size at least `9`). Around such a core, odd circuits
`C_{2m+1}` are wrapped one at a time, each closing with its own signed value `s`,
`1 ≤ |s| ≤ min(m, 5)`, so up to ten further circuits of length at least five
(lengths may repeat, at most two of each length `≥ 11`, …) are covered.
The parent's own families are excluded by its hypothesis, so this splits its step
into four to eleven triangles (`H1`) and twelve or more triangles outside the new
family (`H2`).
-/

/-- Four to eleven triangles, outside the parent's families. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    4 ≤ ks.count 3 → ks.count 3 < 12 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    (¬ ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      ((6 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
       ((∀ p ∈ entries, ∀ q ∈ entries, p.2.natAbs = q.2.natAbs → p.2 = q.2) ∧
        (∀ p ∈ entries, p.2.natAbs ≤ 4) ∧
        (4 ≤ k ∨ (k = 3 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
          (k = 2 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs = 2))))) →
    HasGDL ks

/-- At least twelve triangles, outside the parent's families and the new one. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    12 ≤ ks.count 3 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    (¬ ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      ((6 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
       ((∀ p ∈ entries, ∀ q ∈ entries, p.2.natAbs = q.2.natAbs → p.2 = q.2) ∧
        (∀ p ∈ entries, p.2.natAbs ≤ 4) ∧
        (4 ≤ k ∨ (k = 3 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
          (k = 2 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs = 2))))) →
    (¬ ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      12 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 5) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R4_H1_R1.H1 := by
  intro h1 h2 ks hlen hodd htri hlay hfam
  by_cases fam : ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      12 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 5
  · exact TriWindow5.family5_hasGDL ks fam
  · by_cases few : ks.count 3 < 12
    · exact h1 ks hlen hodd htri few hlay hfam
    · exact h2 ks hlen hodd (by omega) hlay hfam fam

end OMA.R_arxiv_1908_11300_R1_H1_R4_H1_R1_H1_R1
