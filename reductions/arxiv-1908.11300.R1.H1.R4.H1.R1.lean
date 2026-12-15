import OMAReductions.R_arxiv_1908_11300_R1_H1_R4

/-!
The triangle induction below is adapted from the accepted proof of
arxiv-1908.11300.R1.H1.R1.H1 (Left to Solve, i-kacba). It now also keeps small
differences unused or unique; the base tables are new.
-/

namespace TriWindow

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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_4 : CappedGDL 0 4 4 :=
  certified (by norm_num) (by norm_num) #[1, 6, 10, 2, 9, 8, 3, 5, 11, 4, 12, 7] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_5 : CappedGDL 0 4 5 :=
  certified (by norm_num) (by norm_num) #[1, 11, 8, 2, 13, 7, 3, 10, 12, 4, 9, 15, 5, 14, 6] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_6 : CappedGDL 0 4 6 :=
  certified (by norm_num) (by norm_num) #[1, 6, 15, 2, 3, 11, 4, 17, 10, 5, 16, 13, 7, 14, 9, 8, 12, 18] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_7 : CappedGDL 0 4 7 :=
  certified (by norm_num) (by norm_num) #[1, 16, 6, 2, 3, 17, 4, 11, 15, 5, 14, 19, 7, 20, 13, 8, 10, 21, 9, 12, 18] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_8 : CappedGDL 0 4 8 :=
  certified (by norm_num) (by norm_num) #[1, 21, 13, 2, 5, 16, 3, 19, 24, 4, 10, 14, 6, 15, 23, 7, 20, 9, 8, 22, 17, 11, 18, 12] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_9 : CappedGDL 0 4 9 :=
  certified (by norm_num) (by norm_num) #[1, 23, 21, 2, 8, 24, 3, 4, 13, 5, 12, 17, 6, 16, 27, 7, 20, 11, 9, 26, 15, 10, 25, 18, 14, 22, 19] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_10 : CappedGDL 0 4 10 :=
  certified (by norm_num) (by norm_num) #[1, 12, 14, 2, 10, 24, 3, 21, 20, 4, 28, 25, 5, 15, 9, 6, 23, 30, 7, 16, 22, 8, 27, 17, 11, 26, 19, 13, 29, 18] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_11 : CappedGDL 0 4 11 :=
  certified (by norm_num) (by norm_num) #[1, 28, 4, 2, 19, 30, 3, 27, 8, 5, 24, 31, 6, 32, 16, 7, 17, 15, 9, 25, 21, 10, 22, 11, 12, 18, 26, 13, 33, 20, 14, 29, 23] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_12 : CappedGDL 0 4 12 :=
  certified (by norm_num) (by norm_num) #[1, 25, 15, 2, 23, 31, 3, 10, 26, 4, 6, 34, 5, 27, 21, 7, 30, 22, 8, 13, 12, 9, 18, 28, 11, 24, 35, 14, 20, 32, 16, 19, 33, 17, 36, 29] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_13 : CappedGDL 0 4 13 :=
  certified (by norm_num) (by norm_num) #[1, 6, 30, 2, 18, 4, 3, 28, 38, 5, 12, 27, 7, 8, 20, 9, 17, 21, 10, 39, 33, 11, 34, 29, 13, 26, 37, 14, 35, 24, 15, 32, 23, 16, 25, 31, 19, 22, 36] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_14 : CappedGDL 0 4 14 :=
  certified (by norm_num) (by norm_num) #[1, 27, 35, 2, 39, 37, 3, 24, 29, 4, 5, 9, 6, 23, 26, 7, 34, 15, 8, 20, 38, 10, 30, 19, 11, 40, 17, 12, 36, 22, 13, 28, 41, 14, 33, 21, 16, 25, 31, 18, 32, 42] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_15 : CappedGDL 0 4 15 :=
  certified (by norm_num) (by norm_num) #[1, 3, 30, 2, 7, 35, 4, 26, 10, 5, 34, 41, 6, 20, 36, 8, 29, 28, 9, 27, 19, 11, 15, 24, 12, 45, 38, 13, 21, 44, 14, 17, 32, 16, 40, 25, 18, 31, 43, 22, 33, 39, 23, 42, 37] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_16 : CappedGDL 0 4 16 :=
  certified (by norm_num) (by norm_num) #[1, 36, 23, 2, 15, 10, 3, 7, 27, 4, 20, 22, 5, 45, 19, 6, 25, 35, 8, 32, 11, 9, 40, 41, 12, 30, 42, 13, 38, 29, 14, 37, 26, 16, 33, 47, 17, 28, 34, 18, 44, 24, 21, 43, 48, 31, 39, 46] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_17 : CappedGDL 0 4 17 :=
  certified (by norm_num) (by norm_num) #[1, 16, 27, 2, 44, 31, 3, 39, 48, 4, 34, 40, 5, 9, 37, 6, 28, 29, 7, 30, 15, 8, 35, 24, 10, 49, 51, 11, 43, 33, 12, 45, 36, 13, 50, 20, 14, 22, 32, 17, 42, 23, 18, 38, 21, 19, 26, 47, 25, 41, 46] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_18 : CappedGDL 0 4 18 :=
  certified (by norm_num) (by norm_num) #[1, 37, 29, 2, 31, 51, 3, 24, 36, 4, 52, 47, 5, 20, 39, 6, 14, 19, 7, 49, 17, 8, 32, 46, 9, 27, 38, 10, 12, 35, 11, 54, 42, 13, 43, 34, 15, 48, 41, 16, 25, 53, 18, 50, 33, 21, 28, 22, 23, 45, 26, 30, 40, 44] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_19 : CappedGDL 0 4 19 :=
  certified (by norm_num) (by norm_num) #[1, 36, 40, 2, 38, 31, 3, 56, 19, 4, 30, 28, 5, 45, 13, 6, 34, 21, 7, 12, 49, 8, 29, 18, 9, 50, 47, 10, 32, 11, 14, 43, 55, 15, 33, 48, 16, 35, 46, 17, 23, 37, 20, 27, 54, 22, 53, 41, 24, 44, 52, 25, 57, 39, 26, 42, 51] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_20 : CappedGDL 0 4 20 :=
  certified (by norm_num) (by norm_num) #[1, 34, 50, 2, 6, 54, 3, 13, 19, 4, 42, 57, 5, 17, 59, 7, 27, 40, 8, 58, 31, 9, 55, 26, 10, 28, 29, 11, 38, 25, 12, 46, 22, 14, 49, 56, 15, 43, 60, 16, 39, 21, 18, 37, 48, 20, 52, 41, 23, 47, 45, 24, 53, 33, 30, 51, 36, 32, 35, 44] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_a_21 : CappedGDL 0 4 21 :=
  certified (by norm_num) (by norm_num) #[1, 29, 47, 2, 50, 8, 3, 42, 18, 4, 5, 31, 6, 55, 62, 7, 16, 48, 9, 40, 20, 10, 63, 24, 11, 54, 36, 12, 35, 28, 13, 19, 34, 14, 61, 44, 15, 27, 25, 17, 59, 51, 21, 45, 49, 22, 30, 57, 23, 39, 52, 26, 37, 58, 32, 46, 41, 33, 53, 56, 38, 43, 60] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_6 : CappedGDL 2 0 6 :=
  certified (by norm_num) (by norm_num) #[1, 14, 6, 2, 12, 17, 3, 7, 15, 4, 13, 10, 5, 16, 9, 8, 11, 18] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_7 : CappedGDL 2 0 7 :=
  certified (by norm_num) (by norm_num) #[1, 15, 11, 2, 9, 18, 3, 8, 12, 4, 16, 19, 5, 21, 10, 6, 17, 14, 7, 20, 13] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_8 : CappedGDL 2 0 8 :=
  certified (by norm_num) (by norm_num) #[1, 8, 13, 2, 11, 19, 3, 17, 7, 4, 14, 20, 5, 23, 18, 6, 10, 21, 9, 22, 16, 12, 24, 15] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_9 : CappedGDL 2 0 9 :=
  certified (by norm_num) (by norm_num) #[1, 16, 4, 2, 14, 10, 3, 22, 27, 5, 18, 11, 6, 9, 20, 7, 17, 25, 8, 15, 24, 12, 26, 21, 13, 19, 23] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_10 : CappedGDL 2 0 10 :=
  certified (by norm_num) (by norm_num) #[1, 5, 27, 2, 16, 13, 3, 14, 7, 4, 21, 26, 6, 22, 29, 8, 20, 28, 9, 19, 25, 10, 23, 18, 11, 30, 17, 12, 15, 24] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_11 : CappedGDL 2 0 11 :=
  certified (by norm_num) (by norm_num) #[1, 15, 28, 2, 14, 6, 3, 8, 33, 4, 19, 26, 5, 13, 16, 7, 29, 22, 9, 32, 23, 10, 20, 31, 11, 17, 21, 12, 30, 25, 18, 27, 24] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_12 : CappedGDL 2 0 12 :=
  certified (by norm_num) (by norm_num) #[1, 32, 20, 2, 21, 28, 3, 30, 6, 4, 29, 14, 5, 9, 19, 7, 22, 34, 8, 25, 16, 10, 36, 15, 11, 27, 33, 12, 26, 35, 13, 24, 17, 18, 23, 31] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_13 : CappedGDL 2 0 13 :=
  certified (by norm_num) (by norm_num) #[1, 11, 27, 2, 30, 7, 3, 15, 35, 4, 36, 12, 5, 28, 33, 6, 19, 25, 8, 34, 24, 9, 26, 22, 10, 37, 16, 13, 20, 31, 14, 38, 23, 17, 21, 29, 18, 39, 32] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_14 : CappedGDL 2 0 14 :=
  certified (by norm_num) (by norm_num) #[1, 27, 12, 2, 15, 19, 3, 42, 21, 4, 26, 40, 5, 41, 29, 6, 13, 37, 7, 30, 17, 8, 23, 28, 9, 25, 16, 10, 35, 32, 11, 20, 38, 14, 31, 39, 18, 24, 34, 22, 33, 36] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_15 : CappedGDL 2 0 15 :=
  certified (by norm_num) (by norm_num) #[1, 15, 27, 2, 26, 39, 3, 36, 14, 4, 8, 28, 5, 22, 37, 6, 38, 41, 7, 45, 32, 9, 16, 21, 10, 18, 43, 11, 20, 30, 12, 23, 29, 13, 40, 33, 17, 35, 31, 19, 42, 24, 25, 44, 34] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_16 : CappedGDL 2 0 16 :=
  certified (by norm_num) (by norm_num) #[1, 27, 9, 2, 31, 14, 3, 38, 45, 4, 29, 32, 5, 21, 35, 6, 11, 22, 7, 40, 18, 8, 48, 39, 10, 30, 24, 12, 43, 33, 13, 19, 36, 15, 34, 47, 16, 26, 41, 17, 44, 37, 20, 28, 25, 23, 46, 42] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_17 : CappedGDL 2 0 17 :=
  certified (by norm_num) (by norm_num) #[1, 33, 11, 2, 5, 36, 3, 38, 21, 4, 50, 39, 6, 14, 19, 7, 30, 15, 8, 41, 47, 9, 16, 35, 10, 46, 17, 12, 51, 31, 13, 24, 49, 18, 27, 42, 20, 34, 29, 22, 32, 45, 23, 40, 26, 25, 43, 37, 28, 48, 44] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_18 : CappedGDL 2 0 18 :=
  certified (by norm_num) (by norm_num) #[1, 35, 24, 2, 15, 26, 3, 13, 16, 4, 25, 29, 5, 48, 31, 6, 22, 53, 7, 33, 23, 8, 43, 38, 9, 18, 37, 10, 46, 19, 11, 50, 47, 12, 32, 44, 14, 39, 54, 17, 40, 36, 20, 27, 51, 21, 49, 41, 28, 34, 42, 30, 52, 45] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_19 : CappedGDL 2 0 19 :=
  certified (by norm_num) (by norm_num) #[1, 30, 19, 2, 9, 23, 3, 24, 32, 4, 13, 35, 5, 31, 17, 6, 38, 44, 7, 50, 43, 8, 20, 56, 10, 29, 14, 11, 28, 53, 12, 57, 51, 15, 18, 42, 16, 36, 46, 21, 49, 40, 22, 27, 54, 25, 48, 45, 26, 41, 52, 33, 37, 55, 34, 47, 39] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_20 : CappedGDL 2 0 20 :=
  certified (by norm_num) (by norm_num) #[1, 40, 15, 2, 55, 32, 3, 30, 24, 4, 33, 50, 5, 23, 38, 6, 57, 42, 7, 16, 12, 8, 49, 39, 9, 47, 36, 10, 13, 19, 11, 53, 27, 14, 34, 59, 17, 29, 60, 18, 37, 25, 20, 31, 44, 21, 35, 43, 22, 52, 56, 26, 48, 45, 28, 54, 46, 41, 51, 58] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_21 : CappedGDL 2 0 21 :=
  certified (by norm_num) (by norm_num) #[1, 21, 40, 2, 43, 32, 3, 19, 16, 4, 18, 13, 5, 11, 58, 6, 56, 30, 7, 51, 26, 8, 38, 45, 9, 12, 29, 10, 48, 59, 14, 35, 57, 15, 33, 42, 17, 44, 49, 20, 60, 37, 22, 47, 62, 23, 54, 39, 24, 50, 36, 25, 61, 53, 27, 55, 34, 28, 52, 46, 31, 63, 41] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_22 : CappedGDL 2 0 22 :=
  certified (by norm_num) (by norm_num) #[1, 54, 64, 2, 57, 63, 3, 14, 46, 4, 31, 28, 5, 43, 58, 6, 40, 44, 7, 65, 39, 8, 15, 66, 9, 22, 30, 10, 32, 26, 11, 55, 21, 12, 37, 61, 13, 25, 17, 16, 34, 51, 18, 27, 47, 19, 56, 33, 20, 53, 35, 23, 49, 42, 24, 29, 60, 36, 52, 41, 38, 59, 50, 45, 48, 62] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_23 : CappedGDL 2 0 23 :=
  certified (by norm_num) (by norm_num) #[1, 48, 55, 2, 11, 64, 3, 28, 50, 4, 16, 33, 5, 35, 14, 6, 37, 24, 7, 22, 42, 8, 32, 59, 9, 52, 58, 10, 29, 40, 12, 38, 18, 13, 67, 41, 15, 31, 68, 17, 61, 54, 19, 69, 30, 20, 34, 66, 21, 44, 65, 23, 57, 47, 25, 53, 56, 26, 36, 49, 27, 62, 46, 39, 43, 51, 45, 63, 60] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_24 : CappedGDL 2 0 24 :=
  certified (by norm_num) (by norm_num) #[1, 21, 66, 2, 15, 47, 3, 10, 65, 4, 30, 36, 5, 22, 14, 6, 11, 67, 7, 54, 13, 8, 71, 42, 9, 48, 56, 12, 58, 32, 16, 64, 53, 17, 45, 63, 18, 55, 40, 19, 31, 72, 20, 41, 27, 23, 61, 44, 24, 46, 28, 25, 68, 49, 26, 59, 69, 29, 52, 39, 33, 57, 60, 34, 43, 70, 35, 50, 38, 37, 51, 62] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_25 : CappedGDL 2 0 25 :=
  certified (by norm_num) (by norm_num) #[1, 31, 37, 2, 7, 25, 3, 44, 69, 4, 17, 45, 5, 62, 66, 6, 60, 53, 8, 39, 13, 9, 51, 42, 10, 27, 16, 11, 43, 59, 12, 34, 57, 14, 40, 36, 15, 50, 30, 18, 70, 58, 19, 48, 32, 20, 64, 72, 21, 54, 46, 22, 71, 68, 23, 61, 47, 24, 67, 74, 26, 41, 55, 28, 65, 38, 29, 49, 73, 33, 52, 63, 35, 75, 56] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_26 : CappedGDL 2 0 26 :=
  certified (by norm_num) (by norm_num) #[1, 54, 70, 2, 61, 74, 3, 24, 39, 4, 18, 53, 5, 45, 17, 6, 9, 29, 7, 36, 10, 8, 13, 65, 11, 30, 25, 12, 40, 20, 14, 60, 51, 15, 71, 49, 16, 48, 37, 19, 76, 63, 21, 38, 46, 22, 64, 68, 23, 67, 78, 26, 69, 50, 27, 58, 43, 28, 73, 55, 31, 57, 66, 32, 42, 72, 33, 56, 62, 34, 75, 44, 35, 59, 52, 41, 77, 47] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_27 : CappedGDL 2 0 27 :=
  certified (by norm_num) (by norm_num) #[1, 12, 28, 2, 51, 25, 3, 71, 14, 4, 63, 60, 5, 80, 35, 6, 29, 49, 7, 10, 19, 8, 45, 59, 9, 38, 74, 11, 32, 16, 13, 78, 42, 15, 27, 34, 17, 68, 61, 18, 75, 40, 20, 72, 41, 21, 52, 76, 22, 47, 62, 23, 77, 36, 24, 66, 48, 26, 69, 30, 31, 70, 56, 33, 46, 79, 37, 65, 57, 39, 73, 67, 43, 53, 58, 44, 50, 54, 55, 81, 64] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_28 : CappedGDL 2 0 28 :=
  certified (by norm_num) (by norm_num) #[1, 81, 7, 2, 76, 20, 3, 65, 56, 4, 38, 71, 5, 14, 45, 6, 60, 37, 8, 49, 62, 9, 17, 67, 10, 50, 53, 11, 23, 40, 12, 26, 33, 13, 74, 41, 15, 42, 77, 16, 73, 29, 18, 82, 75, 19, 66, 24, 21, 72, 25, 22, 80, 39, 27, 59, 35, 28, 51, 55, 30, 69, 44, 31, 47, 57, 32, 70, 48, 34, 54, 84, 36, 78, 46, 43, 68, 79, 52, 58, 63, 61, 83, 64] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_29 : CappedGDL 2 0 29 :=
  certified (by norm_num) (by norm_num) #[1, 10, 71, 2, 27, 24, 3, 70, 64, 4, 59, 85, 5, 84, 77, 6, 44, 23, 7, 40, 86, 8, 25, 32, 9, 19, 37, 11, 39, 26, 12, 18, 68, 13, 73, 36, 14, 38, 78, 15, 72, 58, 16, 46, 49, 17, 48, 43, 20, 67, 80, 21, 75, 63, 22, 54, 62, 28, 76, 47, 29, 51, 56, 30, 41, 82, 31, 74, 65, 33, 60, 83, 34, 87, 52, 35, 50, 79, 42, 61, 81, 45, 66, 55, 53, 57, 69] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_30 : CappedGDL 2 0 30 :=
  certified (by norm_num) (by norm_num) #[1, 69, 76, 2, 77, 45, 3, 20, 42, 4, 86, 57, 5, 79, 61, 6, 22, 75, 7, 70, 80, 8, 13, 82, 9, 81, 31, 10, 14, 26, 11, 34, 30, 12, 58, 18, 15, 55, 27, 16, 52, 60, 17, 64, 54, 19, 85, 65, 21, 35, 84, 23, 32, 89, 24, 62, 73, 25, 83, 48, 28, 53, 59, 29, 71, 46, 33, 67, 40, 36, 88, 47, 37, 74, 50, 38, 56, 41, 39, 66, 90, 43, 72, 51, 44, 87, 78, 49, 68, 63] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_31 : CappedGDL 2 0 31 :=
  certified (by norm_num) (by norm_num) #[1, 54, 63, 2, 23, 52, 3, 40, 46, 4, 82, 35, 5, 88, 22, 6, 10, 28, 7, 18, 21, 8, 55, 91, 9, 67, 77, 11, 24, 47, 12, 87, 32, 13, 44, 36, 14, 79, 93, 15, 92, 43, 16, 90, 57, 17, 68, 38, 19, 62, 86, 20, 25, 85, 26, 78, 30, 27, 72, 37, 29, 51, 66, 31, 80, 75, 33, 74, 65, 34, 84, 60, 39, 69, 81, 41, 73, 48, 42, 50, 76, 45, 64, 61, 49, 56, 89, 53, 70, 59, 58, 83, 71] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_32 : CappedGDL 2 0 32 :=
  certified (by norm_num) (by norm_num) #[1, 13, 30, 2, 47, 28, 3, 60, 82, 4, 8, 49, 5, 35, 48, 6, 72, 90, 7, 41, 34, 9, 64, 61, 10, 43, 19, 11, 69, 53, 12, 88, 29, 14, 25, 77, 15, 76, 27, 16, 70, 66, 17, 94, 40, 18, 80, 32, 20, 85, 67, 21, 63, 86, 22, 51, 59, 23, 83, 93, 24, 39, 65, 26, 33, 36, 31, 52, 44, 37, 81, 42, 38, 89, 58, 45, 95, 73, 46, 74, 79, 50, 56, 75, 54, 68, 92, 55, 71, 91, 57, 84, 78, 62, 87, 96] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_33 : CappedGDL 2 0 33 :=
  certified (by norm_num) (by norm_num) #[1, 88, 79, 2, 34, 69, 3, 55, 38, 4, 21, 35, 5, 54, 81, 6, 83, 17, 7, 65, 43, 8, 48, 36, 9, 77, 89, 10, 53, 66, 11, 96, 25, 12, 19, 49, 13, 67, 42, 14, 74, 47, 15, 37, 57, 16, 91, 84, 18, 73, 41, 20, 51, 61, 22, 27, 60, 23, 92, 82, 24, 58, 50, 26, 97, 76, 28, 87, 90, 29, 33, 80, 30, 93, 99, 31, 70, 46, 32, 85, 72, 39, 64, 59, 40, 86, 95, 44, 63, 78, 45, 56, 94, 52, 75, 71, 62, 98, 68] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_34 : CappedGDL 2 0 34 :=
  certified (by norm_num) (by norm_num) #[1, 67, 21, 2, 97, 80, 3, 75, 99, 4, 96, 29, 5, 13, 33, 6, 9, 95, 7, 63, 36, 8, 50, 32, 10, 40, 47, 11, 64, 98, 12, 24, 102, 14, 18, 56, 15, 72, 31, 16, 44, 91, 17, 84, 51, 19, 81, 71, 20, 57, 43, 22, 49, 65, 23, 73, 42, 25, 70, 76, 26, 45, 74, 27, 88, 66, 28, 82, 87, 30, 55, 77, 34, 85, 41, 35, 93, 38, 37, 54, 94, 39, 83, 92, 46, 89, 59, 48, 61, 53, 52, 62, 58, 60, 101, 86, 68, 100, 79, 69, 90, 78] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_b_35 : CappedGDL 2 0 35 :=
  certified (by norm_num) (by norm_num) #[1, 59, 16, 2, 39, 12, 3, 48, 41, 4, 66, 92, 5, 54, 94, 6, 95, 103, 7, 57, 99, 8, 20, 77, 9, 100, 89, 10, 102, 76, 11, 87, 28, 13, 37, 58, 14, 65, 30, 15, 42, 29, 17, 64, 56, 18, 74, 70, 19, 101, 31, 21, 44, 79, 22, 33, 62, 23, 69, 97, 24, 46, 71, 25, 80, 85, 26, 45, 51, 27, 36, 49, 32, 73, 68, 34, 98, 75, 35, 52, 96, 38, 72, 105, 40, 55, 91, 43, 81, 61, 47, 90, 104, 50, 82, 53, 60, 78, 88, 63, 93, 84, 67, 83, 86] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem base_cases_0 (n : ℕ) (hn : 4 ≤ n) (hm : n ≤ 7*4 - 7) : CappedGDL 0 4 n := by
  interval_cases n
  · exact certified_a_4
  · exact certified_a_5
  · exact certified_a_6
  · exact certified_a_7
  · exact certified_a_8
  · exact certified_a_9
  · exact certified_a_10
  · exact certified_a_11
  · exact certified_a_12
  · exact certified_a_13
  · exact certified_a_14
  · exact certified_a_15
  · exact certified_a_16
  · exact certified_a_17
  · exact certified_a_18
  · exact certified_a_19
  · exact certified_a_20
  · exact certified_a_21

private theorem base_cases_2 (n : ℕ) (hn : 6 ≤ n) (hm : n ≤ 7*6 - 7) : CappedGDL 2 0 n := by
  interval_cases n
  · exact certified_b_6
  · exact certified_b_7
  · exact certified_b_8
  · exact certified_b_9
  · exact certified_b_10
  · exact certified_b_11
  · exact certified_b_12
  · exact certified_b_13
  · exact certified_b_14
  · exact certified_b_15
  · exact certified_b_16
  · exact certified_b_17
  · exact certified_b_18
  · exact certified_b_19
  · exact certified_b_20
  · exact certified_b_21
  · exact certified_b_22
  · exact certified_b_23
  · exact certified_b_24
  · exact certified_b_25
  · exact certified_b_26
  · exact certified_b_27
  · exact certified_b_28
  · exact certified_b_29
  · exact certified_b_30
  · exact certified_b_31
  · exact certified_b_32
  · exact certified_b_33
  · exact certified_b_34
  · exact certified_b_35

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

set_option maxRecDepth 8192 in
private theorem window_3a : WindowGDL 3 (fun x => x = 1) :=
  certified_window #[1, 3, 8, 2, 9, 5, 4, 7, 6] 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem window_3b : WindowGDL 3 (fun x => x = 2) :=
  certified_window #[1, 3, 9, 2, 5, 6, 4, 8, 7] 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem window_2 : WindowGDL 2 (fun x => x = 2) :=
  certified_window #[1, 4, 5, 2, 6, 3] 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Cores with a free sign at each requested small magnitude. -/
private theorem core_free (k : ℕ) (A : ℕ → Prop)
    (hA : (4 ≤ k ∧ ∀ a, A a → 1 ≤ a ∧ a ≤ 4) ∨
      (k = 3 ∧ ((∀ a, A a → a = 1) ∨ (∀ a, A a → a = 2))) ∨ (k = 2 ∧ ∀ a, A a → a = 2)) :
    ∃ f : Vert (List.replicate k 3) → ℕ, (∀ v, f v < (List.replicate k 3).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ a : ℕ, A a → (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ (a : ℤ)) ∨
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(a : ℤ)) := by
  have fromWindow : ∀ S : ℤ → Prop, (∀ a, S a → 0 < a) → WindowGDL k S →
      (∀ a : ℕ, A a → S (a : ℤ)) → ∃ f : Vert (List.replicate k 3) → ℕ,
        (∀ v, f v < (List.replicate k 3).sum) ∧
        Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
        ∀ a : ℕ, A a → (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ (a : ℤ)) ∨
          (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(a : ℤ)) := by
    intro S hS hw hAS
    obtain ⟨lab, hb, hl, hd, hu⟩ := hw
    obtain ⟨f, bf, jf, df, _, ff⟩ :=
      labels_nat lab hb hl hd (fun _ => False) (fun _ h => h) S hS hu
    exact ⟨f, bf, jf, df, fun a ha => ff a (hAS a ha)⟩
  rcases hA with ⟨hk, hA⟩ | ⟨rfl, hA | hA⟩ | ⟨rfl, hA⟩
  · obtain ⟨lab, h⟩ := all_capped_from 0 4 4 (by norm_num) (by norm_num) le_rfl base_cases_0 k hk
    refine fromWindow (fun a => 1 ≤ a ∧ a ≤ 4) (fun a ha => by omega)
      ⟨lab, h.bounds, h.label_inj, h.diff_inj, fun a ha => h.small_unique a ha.1 (by exact_mod_cast ha.2)⟩ ?_
    intro a ha
    have := hA a ha
    constructor <;> omega
  · exact fromWindow _ (fun a ha => by omega) window_3a (fun a ha => by have := hA a ha; omega)
  · exact fromWindow _ (fun a ha => by omega) window_3b (fun a ha => by have := hA a ha; omega)
  · exact fromWindow _ (fun a ha => by omega) window_2 (fun a ha => by have := hA a ha; omega)

/-- Cores of at least six triangles with `±1` and `±2` unused. -/
private theorem core_unused (k : ℕ) (hk : 6 ≤ k) :
    ∃ f : Vert (List.replicate k 3) → ℕ, (∀ v, f v < (List.replicate k 3).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 2 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s := by
  obtain ⟨lab, h⟩ := all_capped_from 2 0 6 (by norm_num) (by norm_num) (by norm_num) base_cases_2 k hk
  obtain ⟨f, bf, jf, df, ff, _⟩ := labels_nat lab h.bounds h.label_inj h.diff_inj
    (fun s => 1 ≤ s.natAbs ∧ s.natAbs ≤ 2)
    (fun v hv => by
      have h1 := h.small_unused v
      rw [Int.abs_eq_natAbs] at h1
      omega)
    (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
  exact ⟨f, bf, jf, df, fun s h1 h2 => ff s ⟨h1, h2⟩⟩

end TriWindow

namespace TriWindow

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

private theorem family_hasGDL (ks : List ℕ)
    (h : ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      ((6 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
       ((∀ p ∈ entries, ∀ q ∈ entries, p.2.natAbs = q.2.natAbs → p.2 = q.2) ∧
        (∀ p ∈ entries, p.2.natAbs ≤ 4) ∧
        (4 ≤ k ∨ (k = 3 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
          (k = 2 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs = 2))))) :
    HasGDL ks := by
  classical
  obtain ⟨k, entries, hperm, hnd, hsize, hcase⟩ := h
  have hsum : (List.replicate k 3).sum = 3 * k := by simp [Nat.mul_comm]
  rcases hcase with ⟨hk, hsmall⟩ | ⟨hmag, h4, hk⟩
  · obtain ⟨f0, b0, j0, d0, u0⟩ := core_unused k hk
    obtain ⟨f, bf, jf, df, _⟩ := wrap_signed _ f0 b0 j0 d0 entries hnd (fun p hp => by
      obtain ⟨h1, h2⟩ := hsize p hp
      have h3 := hsmall p hp
      exact ⟨h1, h2, by omega, u0 p.2 h1 h3⟩)
    exact DistinctOddGDL.hasGDL_perm hperm.symm (DistinctOddGDL.hasGDL_of_nat f bf jf df)
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨f0, b0, j0, d0, u0⟩ := core_free k (fun a => ∃ p ∈ entries, p.2.natAbs = a) (by
      rcases hk with hk | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩
      · exact Or.inl ⟨hk, fun a ⟨p, hp, ha⟩ => by
          have := hsize p hp; have := h4 p hp; omega⟩
      · obtain ⟨p, rfl⟩ : ∃ p, entries = [p] := by
          match entries, hl with
          | [p], _ => exact ⟨p, rfl⟩
        have := hs p (List.mem_singleton_self _)
        have := (hsize p (List.mem_singleton_self _)).1
        by_cases hc : p.2.natAbs = 1
        · exact Or.inr (Or.inl ⟨rfl, Or.inl fun a ⟨q, hq, ha⟩ => by
            rw [List.mem_singleton] at hq; subst hq; omega⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr fun a ⟨q, hq, ha⟩ => by
            rw [List.mem_singleton] at hq; subst hq; omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, fun a ⟨p, hp, ha⟩ => by have := hs p hp; omega⟩))
    let σ : ℤ → ℤ := fun s =>
      if ∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ (s.natAbs : ℤ) then (s.natAbs : ℤ)
      else -(s.natAbs : ℤ)
    have σabs (s : ℤ) : (σ s).natAbs = s.natAbs := by
      simp only [σ]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have σfree (p : ℕ × ℤ) (hp : p ∈ entries) :
        ∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ σ p.2 := by
      simp only [σ]
      split_ifs with hc
      · exact hc
      · rcases u0 p.2.natAbs ⟨p, hp, rfl⟩ with h | h
        · exact (hc h).elim
        · exact h
    let entries' := entries.map fun p : ℕ × ℤ => (p.1, σ p.2)
    have hmap : (entries'.map fun p : ℕ × ℤ => 2 * p.1 + 1) =
        entries.map fun p : ℕ × ℤ => 2 * p.1 + 1 := by
      simp only [entries', List.map_map]; rfl
    have hnd' : (entries'.map Prod.snd).Nodup := by
      have e : entries'.map Prod.snd = (entries.map Prod.snd).map σ := by
        simp only [entries', List.map_map]; rfl
      rw [e]
      refine List.Nodup.map_on ?_ hnd
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact hmag p hp q hq (by rw [← σabs p.2, ← σabs q.2, hxy])
    obtain ⟨f, bf, jf, df, _⟩ := wrap_signed _ f0 b0 j0 d0 entries' hnd' (fun p' hp' => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨h1, h2⟩ := hsize p hp
      have h3 := h4 p hp
      refine ⟨?_, ?_, ?_, σfree p hp⟩ <;> simp only [σabs] <;> omega)
    have hperm' : ks.Perm ((entries'.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ List.replicate k 3) := by
      rw [hmap]; exact hperm
    exact DistinctOddGDL.hasGDL_perm hperm'.symm (DistinctOddGDL.hasGDL_of_nat f bf jf df)

end TriWindow

namespace OMA.R_arxiv_1908_11300_R1_H1_R4_H1_R1

open OMA.S_arxiv_1908_11300

/-!
Cores of `k` triangles (new base tables for the triangle induction of
arxiv-1908.11300.R1.H1.R1.H1, whose layers only add differences of size at least
`9`): either each of the magnitudes `1, …, 4` occurs at most once (`k ≥ 4`), or
`±1, ±2` do not occur at all (`k ≥ 6`). Long circuits `C_{2m+1}` are wrapped around
the core; each closes with its own signed value `s`, `1 ≤ |s| ≤ m`, unused inside.
This covers `C_K + k·C_3` for every odd `K ≥ 5` and `k ≥ 2`, every list of at
most four further odd circuits of length at least five around `k ≥ 6` triangles
(lengths may repeat), and up to four of pairwise distinct `|s|` around `k ≥ 4`.
-/

/-- At least four triangles, outside the layered families. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    4 ≤ ks.count 3 →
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

/-- Two or three triangles, outside the layered families. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    2 ≤ ks.count 3 → ks.count 3 ≤ 3 →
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

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R4.H1 := by
  intro h1 h2 ks hlen hodd htri hlay
  by_cases fam : ∃ (k : ℕ) (entries : List (ℕ × ℤ)),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate k 3) ∧
      (entries.map Prod.snd).Nodup ∧
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1) ∧
      ((6 ≤ k ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
       ((∀ p ∈ entries, ∀ q ∈ entries, p.2.natAbs = q.2.natAbs → p.2 = q.2) ∧
        (∀ p ∈ entries, p.2.natAbs ≤ 4) ∧
        (4 ≤ k ∨ (k = 3 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs ≤ 2) ∨
          (k = 2 ∧ entries.length = 1 ∧ ∀ p ∈ entries, p.2.natAbs = 2))))
  · exact TriWindow.family_hasGDL ks fam
  · by_cases many : 4 ≤ ks.count 3
    · exact h1 ks hlen hodd many hlay fam
    · exact h2 ks hlen hodd htri (by omega) hlay fam

end OMA.R_arxiv_1908_11300_R1_H1_R4_H1_R1
