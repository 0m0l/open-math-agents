import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the degree-zero inside star at the first two low masks. -/

section
/- Check the last low mask and the two high masks of an inside-star layout. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch (admissible grow pool prefixOK start)
open E19InsideShared (codes compatible mapMask weight)

namespace E19InsideLowTailZero

private def next (pool : List Nat) (m : Nat) : List Nat :=
  pool.filter fun b => Nat.blt m b && compatible m b

private def lowRemaining (xs : List Nat) : List Nat :=
  xs.foldl next (pool.filter fun m => !m.testBit 12)

private def highChoices (xs : List Nat) : List Nat :=
  pool.filter fun m => m.testBit 12 && xs.all fun k => Nat.blt k m && compatible k m

private theorem choose_next (n : Nat) (xs pool G : List Nat)
    (h : G ∈ grow prefixOK (n+1) xs pool) :
    ∃ m ∈ pool, prefixOK (xs ++ [m]) = true ∧
      G ∈ grow prefixOK n (xs ++ [m]) (next pool m) := by
  obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp h
  change G ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK n (xs ++ [m]) (next pool m) else []) at hG
  by_cases hv : prefixOK (xs ++ [m]) = true
  · exact ⟨m,hm,hv,by simpa only [if_pos hv] using hG⟩
  · simp [hv] at hG

theorem close (xs : List Nat)
    (cert : ∀ a ∈ lowRemaining xs, ∀ b ∈ highChoices (xs ++ [a]),
      ∀ c ∈ next (highChoices (xs ++ [a])) b,
      prefixOK (xs ++ [a]) = true →
      prefixOK (xs ++ [a,b]) = true →
      prefixOK (xs ++ [a,b,c]) = true →
      admissible (start ++ xs ++ [a,b,c]) = true →
      ∃ f g packed, E19InsideShared.check (start ++ xs ++ [a,b,c]) f g packed = true) :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 xs := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec]
  intro _ lo hlo G hG ha
  change lo ∈ grow prefixOK 1 xs (lowRemaining xs) at hlo
  obtain ⟨a,ham,hpa,hlo⟩ := choose_next 0 xs (lowRemaining xs) lo hlo
  have hlow : lo = xs ++ [a] := List.mem_singleton.mp hlo
  subst lo
  change G ∈ grow prefixOK 2 (xs ++ [a]) (highChoices (xs ++ [a])) at hG
  obtain ⟨b,hb,hpb,hG⟩ := choose_next 1 (xs ++ [a]) (highChoices (xs ++ [a])) G hG
  obtain ⟨c,hc,hpc,hG⟩ :=
    choose_next 0 ((xs ++ [a]) ++ [b]) (next (highChoices (xs ++ [a])) b) G hG
  have he : G = ((xs ++ [a]) ++ [b]) ++ [c] := List.mem_singleton.mp hG
  subst G
  exact Or.inr (by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      cert a ham b hb c hc hpa
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpb)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpc)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha))

private theorem sortedMasks_eq (xs : List Nat) :
    xs.dedup.insertionSort (· ≤ ·) = xs.toFinset.sort (· ≤ ·) := by
  have hp := List.perm_insertionSort (r := (· ≤ ·)) xs.dedup
  have hnd : (xs.dedup.insertionSort (· ≤ ·)).Nodup := hp.nodup_iff.mpr xs.nodup_dedup
  have hs : (xs.dedup.insertionSort (· ≤ ·)).SortedLT :=
    (List.pairwise_insertionSort _ _).sortedLE.sortedLT_of_nodup hnd
  exact hs.eq_of_mem_iff (Finset.sortedLT_sort _) (fun m => by
    rw [hp.mem_iff,List.mem_dedup,Finset.mem_sort,List.mem_toFinset])

private def skip (xs : List Nat) (index : Nat) : Bool :=
  (codes[index]?).elim false fun code =>
    Nat.blt (weight ((xs.map (mapMask code)).dedup.insertionSort (· ≤ ·))) (weight xs)

theorem skip_false (xs : List Nat) (index : Nat) (h : skip xs index = true)
    (hprefix : prefixOK xs = true) : False := by
  unfold skip at h
  cases hcode : codes[index]? with
  | none => simp [hcode] at h
  | some code =>
    rw [hcode,Option.elim_some,sortedMasks_eq] at h
    have hc : code ∈ codes := List.mem_of_getElem? hcode
    have hle := Nat.ble_eq.mp (List.all_eq_true.mp hprefix _ hc)
    exact Nat.not_lt_of_ge hle (Nat.blt_eq.mp h)

end E19InsideLowTailZero
end

section
/- Share verified three-block palette choices for the inside degree-two case. -/

namespace E19InsideLowPaletteZero

open E19InsideShared

section
/- Extend a checked coloring of a prefix by one last block. -/

open E19StarPairAvailabilityCert

namespace E19StarOutsideThreeExtension

private def packedLast (length colors last : Nat) : Nat :=
  colors % 2^(4*length) ||| (last <<< (4*length))

private theorem digit_before (colors last i n : Nat) (hi : i < n) :
    digit (packedLast n colors last) i = digit colors i := by
  apply Nat.eq_of_testBit_eq
  intro bit
  change ((packedLast n colors last >>> (4*i)) % 2^4).testBit bit =
    (((colors >>> (4*i)) % 2^4).testBit bit)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : bit < 4
  · have hi' : 4*i + bit < 4*n := by omega
    simp [packedLast,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,Nat.testBit_or,hb,hi',Nat.not_le_of_lt hi']
  · simp [Nat.testBit_mod_two_pow,hb]

private theorem digit_last (colors last n : Nat) (h : last < 13) :
    digit (packedLast n colors last) n = last := by
  have he : last % 2^4 = last := Nat.mod_eq_of_lt (by omega)
  conv_rhs => rw [← he]
  apply Nat.eq_of_testBit_eq
  intro bit
  change ((packedLast n colors last >>> (4*n)) % 2^4).testBit bit =
    (last % 2^4).testBit bit
  have ha : ¬ 4*n + bit < 4*n := by omega
  have hb : 4*n ≤ 4*n + bit := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  simp [packedLast,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_or,ha,hb]

private theorem rows_last (L : List Nat) (b colors last : Nat) (h : last < 13) :
    rows (L ++ [b]) (packedLast L.length colors last) = rows L colors ++ [(b,last)] := by
  unfold rows
  rw [List.zipIdx_append,List.map_append]
  simp only [Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil]
  change L.zipIdx.map (fun (x,i) => (x,digit (packedLast L.length colors last) i)) ++
      [(b,digit (packedLast L.length colors last) L.length)] = _
  rw [digit_last _ _ _ h]
  congr 1
  apply List.map_congr_left
  intro row hr
  obtain ⟨x,i⟩ := row
  exact congrArg (x, ·) (digit_before _ _ _ _ (by
    have ht := List.snd_lt_add_of_mem_zipIdx hr
    simpa using ht))

private theorem neighbors_last (i b : Nat) (L : List Nat) :
    E19InsideShared.neighbors i (L ++ [b]) =
      E19InsideShared.neighbors i L ||| if b.testBit i then b else 0 := by
  induction L with
  | nil => simp [E19InsideShared.neighbors]
  | cons x L ih =>
    simp only [List.cons_append,E19InsideShared.neighbors,ih]
    split <;> simp [Nat.or_assoc]

private theorem available_last {L : List Nat} {R : Nat × Nat} {f g b : Nat}
    (h : available L f g R = true) : available (L ++ [b]) f g R = true := by
  simp only [available,Bool.and_eq_true,List.all_eq_true] at h ⊢
  refine ⟨h.1,fun i hi => ?_⟩
  have hr := h.2 i hi
  rw [neighbors_last,Nat.testBit_or]
  simpa only [← Bool.or_assoc,hr,Bool.true_or]

private def lastFits (L : List Nat) (f g packed b last : Nat) : Bool :=
  (rows L packed).all (fun row => decide (agree row (b,last))) &&
    available (L ++ [b]) f g (b,last)

theorem extend {L : List Nat} {f g packed b last : Nat}
    (h : check L f g packed = true) (ht : lastFits L f g packed b last = true) :
    check (L ++ [b]) f g (packedLast L.length packed last) = true := by
  simp only [lastFits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hc : last < 13 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ht.2).1
  simp only [E19InsideShared.check,rows_last _ _ _ _ hc,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.pairwise_append,List.pairwise_singleton, List.mem_singleton] at h ⊢
  refine ⟨⟨h.1.1,h.1.2,trivial,?_⟩,?_⟩
  · intro row hr row' he
    subst row'
    exact ht.1 row hr
  · intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact available_last (h.2 row hr)
    · obtain rfl := List.mem_singleton.mp hr
      exact ht.2


private theorem available_swap (L : List Nat) (a b f g : Nat) (R : Nat × Nat) :
    available ((L ++ [a]) ++ [b]) f g R = available ((L ++ [b]) ++ [a]) f g R := by
  unfold available
  congr 1
  apply List.all_congr rfl
  intro i
  simp only [neighbors_last]
  have hcomm :
      (E19InsideShared.neighbors i L ||| (if a.testBit i then a else 0)) |||
          (if b.testBit i then b else 0) =
        (E19InsideShared.neighbors i L ||| (if b.testBit i then b else 0)) |||
          (if a.testBit i then a else 0) := by ac_rfl
  rw [hcomm]


private theorem fits_append {L : List Nat} {f g packed a b x y : Nat}
    (hx : x < 13) (hy : lastFits L f g packed b y = true)
    (hxy : agree (a,x) (b,y)) :
    lastFits (L ++ [a]) f g (packedLast L.length packed x) b y = true := by
  unfold lastFits at hy ⊢
  obtain ⟨hrows,havailable⟩ := Bool.and_eq_true_iff.mp hy
  rw [rows_last _ _ _ _ hx,List.all_append]
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp [hrows,hxy]
  · rw [available_swap]
    exact available_last havailable

private theorem fits_color {L : List Nat} {f g packed a x : Nat}
    (h : lastFits L f g packed a x = true) : x < 13 :=
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

theorem extendThree {L : List Nat} {f g packed a b c x y z : Nat}
    (h : check L f g packed = true)
    (hax : lastFits L f g packed a x = true)
    (hby : lastFits L f g packed b y = true)
    (hcz : lastFits L f g packed c z = true)
    (hab : agree (a,x) (b,y)) (hac : agree (a,x) (c,z)) (hbc : agree (b,y) (c,z)) :
    ∃ colors, check (L ++ [a,b,c]) f g colors = true := by
  have h1 := extend h hax
  have hb := fits_append (fits_color hax) hby hab
  have hc := fits_append (fits_color hax) hcz hac
  have h2 := extend h1 hb
  have hc' := fits_append (fits_color hb) hc hbc
  exact ⟨_,by simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using extend h2 hc'⟩

end E19StarOutsideThreeExtension
end
section
/- Check three-triple extensions using one table of available colors per triple. -/

open E19StarPairAvailabilityCert
open E19InsideShared (Plan)
open E19InsideShared (extendTwo lastFits)

namespace E19InsideThreePalette

private abbrev Palette := Nat × List (Nat × Nat)

private def rowsFor (m colors : Nat) : List Nat :=
  ((List.range 13).filter colors.testBit).map (fun k => 16*m+k)

private def asPlan (p : Palette) : Plan :=
  (p.1,p.2.flatMap fun (m,colors) => rowsFor m colors)

private def colorSet (p : Palette) (m : Nat) : Nat :=
  ((p.2.lookup m).getD 0)

private theorem bits_of_lookup (p : Palette) (m k : Nat)
    (hk : k < 13) (h : (colorSet p m).testBit k = true) :
    16*m+k ∈ (asPlan p).2 := by
  unfold colorSet at h
  cases hl : p.2.lookup m with
  | none => simp [hl] at h
  | some colors =>
    obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp hl
    have hr : (m,colors) ∈ p.2 := by simp [he]
    simp only [hl,Option.getD_some] at h
    exact List.mem_flatMap.mpr ⟨(m,colors),hr,List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,h⟩,rfl⟩⟩

private def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, mask => if mask = 0 then [] else
      let i := mask.log2
      i :: bits n (mask ^^^ (1 <<< i))

private def colors (p : Palette) (m : Nat) : List Nat :=
  let mask := colorSet p m
  (bits 13 mask).filter fun i => Nat.blt i 13 && mask.testBit i

private theorem color_mem (p : Palette) (m i : Nat) (h : i ∈ colors p m) :
    i < 13 ∧ 16*m+i ∈ (asPlan p).2 := by
  have hm := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  have hi := Nat.blt_eq.mp hm.1
  exact ⟨hi,bits_of_lookup p m i hi hm.2⟩

private def accepts (p : Palette) (a b c : Nat) : Bool :=
  (colors p a).any fun x =>
    (colors p b).any fun y => decide (agree (a,x) (b,y)) &&
      (colors p c).any fun z => decide (agree (a,x) (c,z) ∧ agree (b,y) (c,z))

private def checked (L : List Nat) (palettes : List Palette) : Bool :=
  E19InsideShared.checkPlans L (palettes.map asPlan)

private def covered (palettes : List Palette) (a b c : Nat) : Bool :=
  palettes.any fun p => accepts p a b c

private theorem verified (L : List Nat) (p : Plan)
    (h : E19InsideShared.checkPlan L p = true)
    (a b c x y z : Nat) (hx : x < 13) (hy : y < 13) (hz : z < 13)
    (ha : 16*a+x ∈ p.2) (hb : 16*b+y ∈ p.2) (hc : 16*c+z ∈ p.2)
    (hab : agree (a,x) (b,y)) (hac : agree (a,x) (c,z)) (hbc : agree (b,y) (c,z)) :
    ∃ f g packed, E19InsideShared.check (L ++ [a,b,c]) f g packed = true := by
  unfold E19InsideShared.checkPlan at h
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  have hcheck := E19InsideShared.prefix_certificate L p.1 hp
  have hax := List.all_eq_true.mp ht _ ha
  have hby := List.all_eq_true.mp ht _ hb
  have hcz := List.all_eq_true.mp ht _ hc
  have eqDiv (m c : Nat) (hc : c < 13) : (16*m+c)/16 = m := by omega
  have eqMod (m c : Nat) (hc : c < 13) : (16*m+c)%16 = c := by omega
  rw [eqDiv a x hx,eqMod a x hx] at hax
  rw [eqDiv b y hy,eqMod b y hy] at hby
  rw [eqDiv c z hz,eqMod c z hz] at hcz
  obtain ⟨cc,hcc⟩ := E19StarOutsideThreeExtension.extendThree hcheck hax hby hcz hab hac hbc
  exact ⟨_,_,cc,hcc⟩

theorem sound (L : List Nat) (palettes : List Palette) (a b c : Nat)
    (h : checked L palettes = true) (ht : covered palettes a b c = true) :
    ∃ f g packed, E19InsideShared.check (L ++ [a,b,c]) f g packed = true := by
  obtain ⟨p,hp,hpcheck⟩ := List.any_eq_true.mp ht
  obtain ⟨x,hx,hrest⟩ := List.any_eq_true.mp hpcheck
  obtain ⟨y,hy,hrest2⟩ := List.any_eq_true.mp hrest
  obtain ⟨hxy,hrest3⟩ := Bool.and_eq_true_iff.mp hrest2
  obtain ⟨z,hz,hzcheck⟩ := List.any_eq_true.mp hrest3
  obtain ⟨hx1,hx2⟩ := color_mem p a x hx
  obtain ⟨hy1,hy2⟩ := color_mem p b y hy
  obtain ⟨hz1,hz2⟩ := color_mem p c z hz
  rw [checked,E19InsideShared.checkPlans_eq] at h
  have hplan := List.all_eq_true.mp h (asPlan p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨hac,hbc⟩ := of_decide_eq_true hzcheck
  exact verified L (asPlan p) hplan a b c x y z hx1 hy1 hz1 hx2 hy2 hz2
    (of_decide_eq_true hxy) hac hbc

end E19InsideThreePalette
end

private abbrev Palette := Nat × List (Nat × Nat)

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^26) :: words n (data >>> 26)

private def unpack (p : Palette) : Palette :=
  (p.1, (p.2.flatMap fun (n,data) => words n data).map fun w => (w%8192,w/8192))

export E19InsideThreePalette (checked covered sound)

end E19InsideLowPaletteZero
end

section
/- Check the last three blocks through an inside star of free-point degree zero or one. -/

namespace E19InsideZeroOneTailZero

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch (admissible grow prefixOK start)
open E19InsideLowTailZero (next lowRemaining highChoices skip skip_false)
open E19InsideShared (zipAll zipAll_exists)

private def Path (one : Bool) (depth : Nat) (xs : List Nat) : Prop :=
  if one then Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec depth xs
  else Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec depth xs

private def third (one : Bool) (xs : List Nat) (a b : Nat) : List Nat :=
  if one then highChoices (xs ++ [a,b]) else next (next (lowRemaining xs) a) b

private def Certified (one : Bool) (xs : List Nat) : Prop :=
  ∀ a ∈ lowRemaining xs, ∀ b ∈ next (lowRemaining xs) a, ∀ c ∈ third one xs a b,
    prefixOK (xs ++ [a]) = true → prefixOK (xs ++ [a,b]) = true →
    prefixOK (xs ++ [a,b,c]) = true → admissible (start ++ xs ++ [a,b,c]) = true →
    ∃ f g packed, E19InsideShared.check (start ++ xs ++ [a,b,c]) f g packed = true

private theorem choose_next (n : Nat) (xs pool G : List Nat)
    (h : G ∈ grow prefixOK (n+1) xs pool) :
    ∃ m ∈ pool, prefixOK (xs ++ [m]) = true ∧
      G ∈ grow prefixOK n (xs ++ [m]) (next pool m) := by
  obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp h
  change G ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK n (xs ++ [m]) (next pool m) else []) at hG
  by_cases hv : prefixOK (xs ++ [m]) = true
  · exact ⟨m,hm,hv,by simpa only [if_pos hv] using hG⟩
  · simp [hv] at hG

theorem close_zero (xs : List Nat) (cert : Certified false xs) : Path false 1 xs := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 xs
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec]
  intro _ G hG ha
  change G ∈ grow prefixOK 3 xs (lowRemaining xs) at hG
  obtain ⟨a,ham,hpa,hG⟩ := choose_next 2 xs (lowRemaining xs) G hG
  obtain ⟨b,hbm,hpb,hG⟩ := choose_next 1 (xs ++ [a]) (next (lowRemaining xs) a) G hG
  obtain ⟨c,hcm,hpc,hG⟩ :=
    choose_next 0 ((xs ++ [a]) ++ [b]) (next (next (lowRemaining xs) a) b) G hG
  have he : G = ((xs ++ [a]) ++ [b]) ++ [c] := List.mem_singleton.mp hG
  subst G
  exact Or.inr (by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      cert a ham b hbm c hcm hpa
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpb)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpc)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha))

theorem close_one (xs : List Nat) (cert : Certified true xs) : Path true 1 xs := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 xs
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec]
  intro _ lo hlo G hG ha
  change lo ∈ grow prefixOK 2 xs (lowRemaining xs) at hlo
  obtain ⟨a,ham,hpa,hlo⟩ := choose_next 1 xs (lowRemaining xs) lo hlo
  obtain ⟨b,hbm,hpb,hlo⟩ := choose_next 0 (xs ++ [a]) (next (lowRemaining xs) a) lo hlo
  have hl : lo = (xs ++ [a]) ++ [b] := List.mem_singleton.mp hlo
  subst lo
  change G ∈ grow prefixOK 1 ((xs ++ [a]) ++ [b]) (highChoices ((xs ++ [a]) ++ [b])) at hG
  obtain ⟨c,hcm,hpc,hG⟩ := choose_next 0 ((xs ++ [a]) ++ [b]) (highChoices ((xs ++ [a]) ++ [b])) G hG
  have he : G = ((xs ++ [a]) ++ [b]) ++ [c] := List.mem_singleton.mp hG
  subst G
  have hthird : c ∈ third true xs a b := by
    simpa only [third,if_true,List.append_assoc,List.cons_append,List.nil_append] using hcm
  exact Or.inr (by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      cert a ham b hbm c hthird hpa
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpb)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpc)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha))

end E19InsideZeroOneTailZero
end

section
/- Validate low-mask-first palettes for the three final blocks. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch (admissible pool start)
open E19InsideShared (compatible zipAll zipAll_exists)
open E19InsideLowPaletteZero (Palette checked covered sound unpack)
open E19InsideLowTailZero (next lowRemaining highChoices skip skip_false)
open E19InsideZeroOneTailZero (Path Certified close_zero close_one third)

namespace E19InsideZeroOneCheckZero

private def concretePool : List Nat := [42,44,50,52,74,76,82,84,138,140,146,148,162,164,168,176,194,196,200,208,266,268,274,276,290,292,296,304,322,324,328,336,522,524,530,532,546,548,552,560,578,580,584,592,642,644,648,656,672,704,770,772,776,784,800,832,1034,1036,1042,1044,1058,1060,1064,1072,1090,1092,1096,1104,1154,1156,1160,1168,1184,1216,1282,1284,1288,1296,1312,1344,2088,2096,2120,2128,2184,2192,2208,2240,2312,2320,2336,2368,2568,2576,2592,2624,2688,2816,3080,3088,3104,3136,3200,3328,4106,4108,4114,4116,4130,4132,4136,4144,4162,4164,4168,4176,4226,4228,4232,4240,4256,4288,4354,4356,4360,4368,4384,4416,4610,4612,4616,4624,4640,4672,4736,4864,5122,5124,5128,5136,5152,5184,5248,5376,6152,6160,6176,6208,6272,6400,6656,7168]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem concretePool_eq : concretePool = pool := by decide +kernel

private def lowFast (xs : List Nat) : List Nat :=
  xs.foldl next (concretePool.filter fun m => !m.testBit 12)

private def highFast (xs : List Nat) : List Nat :=
  concretePool.filter fun m => m.testBit 12 && xs.all fun k => Nat.blt k m && compatible k m

private theorem lowFast_eq (xs : List Nat) : lowFast xs = lowRemaining xs := by
  rw [lowFast, concretePool_eq]
  rfl

private theorem highFast_eq (xs : List Nat) : highFast xs = highChoices xs := by
  rw [highFast, concretePool_eq]
  rfl

private def lastFast (one : Bool) (xs : List Nat) (a b : Nat) : List Nat :=
  if one then highFast (xs ++ [a,b]) else next (next (lowFast xs) a) b

private theorem lastFast_eq (one : Bool) (xs : List Nat) (a b : Nat) :
    lastFast one xs a b = third one xs a b := by
  simp only [lastFast,third,lowFast_eq,highFast_eq]

private abbrev MiddleStep := Sum Nat (List Nat)
private abbrev StartStep := Sum Nat (List MiddleStep)

private def lastStep (xs : List Nat) (tables : List Palette)
    (a b c action : Nat) : Bool :=
  if 4096 ≤ action then
    (tables[action-4096]?).elim false fun p => covered [p] a b c
  else if action = 0 then
    !admissible (start ++ xs ++ [a,b,c])
  else
    skip (xs ++ [a,b,c]) (action-1)

private theorem last_sound (xs : List Nat) (tables : List Palette) (a b c action : Nat)
    (h : lastStep xs tables a b c action = true)
    (ht : checked (start ++ xs) tables = true)
    (hp : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch.prefixOK (xs ++ [a,b,c]) = true)
    (ha : admissible (start ++ xs ++ [a,b,c]) = true) :
    ∃ f g packed, E19InsideShared.check (start ++ xs ++ [a,b,c]) f g packed = true := by
  unfold lastStep at h
  split at h
  · cases hchoice : tables[action-4096]? with
    | none => simp [hchoice] at h
    | some p =>
      simp only [hchoice,Option.elim_some] at h
      apply sound (start ++ xs) tables a b c ht
      exact List.any_eq_true.mpr ⟨p,List.mem_of_getElem? hchoice, by simpa [covered] using h⟩
  · split at h
    · simp only [List.append_assoc] at ha h
      simp [ha] at h
    · exact (skip_false _ _ h hp).elim

private def checkMiddle (one : Bool) (xs : List Nat) (tables : List Palette) (a : Nat)
    (commands : List MiddleStep) : Bool :=
  let pool := next (lowFast xs) a
  zipAll (fun b command => match command with
    | .inl reason => skip (xs ++ [a,b]) reason
    | .inr actions => zipAll (lastStep xs tables a b) (lastFast one xs a b) actions) pool commands

private def checkFirst (one : Bool) (xs : List Nat) (tables : List Palette) (a : Nat) (command : StartStep) :
    Bool := match command with
  | .inl reason => skip (xs ++ [a]) reason
  | .inr steps => checkMiddle one xs tables a steps

private def accept (one : Bool) (xs : List Nat) (packed : List Palette) (commands : List StartStep) : Bool :=
  let tables := packed.map unpack
  checked (start ++ xs) tables && zipAll (checkFirst one xs tables) (lowFast xs) commands

private theorem certified (one : Bool) (xs : List Nat) (packed : List Palette) (commands : List StartStep)
    (h : accept one xs packed commands = true) : Certified one xs := by
  intro a ha b hb c hc hpa hpb hpc hvalid
  unfold accept at h
  obtain ⟨hchecked,hsteps⟩ := Bool.and_eq_true_iff.mp h
  rw [← lowFast_eq] at ha
  obtain ⟨step,hs⟩ := zipAll_exists _ _ _ hsteps ha
  cases step with
  | inl reason => exact (skip_false _ _ hs hpa).elim
  | inr steps =>
    change checkMiddle one xs (packed.map unpack) a steps = true at hs
    unfold checkMiddle at hs
    rw [← lowFast_eq] at hb
    rw [← lastFast_eq] at hc
    obtain ⟨middle,hm⟩ := zipAll_exists _ _ _ hs hb
    cases middle with
    | inl reason => exact (skip_false _ _ hm hpb).elim
    | inr actions =>
      obtain ⟨action,hact⟩ := zipAll_exists _ _ _ hm hc
      exact last_sound _ _ a b c action hact hchecked hpc hvalid

theorem verified (one : Bool) (xs : List Nat) (packed : List Palette) (commands : List StartStep)
    (h : accept one xs packed commands = true) : Path one 1 xs := by
  cases one
  · exact close_zero xs (certified false xs packed commands h)
  · exact close_one xs (certified true xs packed commands h)

end E19InsideZeroOneCheckZero
end

section
/- Check a finite split of an inside-star search into low-mask prefixes. -/

namespace E19InsideZeroOneTreeZero

open E19InsideZeroOneTailZero (Path)

open E19InsideShared (compatible zipAll zipAll_exists)
open E19InsideLowTailZero (next lowRemaining highChoices skip skip_false)
open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch (grow prefixOK)

private def concreteLow : List Nat :=
  [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem concreteLow_eq : concreteLow =
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.PrunedSearch.pool.filter fun m => !m.testBit 12) := by decide +kernel

private def childCheck (xs selected : List Nat) (m code : Nat) : Bool :=
  if code = 0 then selected.contains m
  else skip (xs ++ [m]) (code-1)

private inductive Plan where
  | terminal
  | branch (steps : List Nat) (children : List (Nat × Plan))

private def keys (xs : List Nat) : Nat → Plan → List (List Nat)
  | 0, _ => [xs]
  | _+1, .terminal => []
  | n+1, .branch _ rows => rows.flatMap fun (m,p) => keys (xs ++ [m]) n p

private def valid (xs : List Nat) : Nat → Plan → Bool
  | 0, _ => true
  | _+1, .terminal => false
  | n+1, .branch steps rows =>
    zipAll (childCheck xs (rows.map Prod.fst)) (xs.foldl next concreteLow) steps &&
      rows.all (fun (m,p) => valid (xs ++ [m]) n p)


private theorem first_checked (n : Nat) (xs G selected steps : List Nat)
    (hc : zipAll (childCheck xs selected) (xs.foldl next concreteLow) steps = true)
    (hG : G ∈ grow prefixOK (n+1) xs (lowRemaining xs)) :
    ∃ a ∈ selected, prefixOK (xs ++ [a]) = true ∧
      G ∈ grow prefixOK n (xs ++ [a]) (lowRemaining (xs ++ [a])) := by
  rw [grow] at hG
  obtain ⟨a,ha,hG⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (xs ++ [a]) then
    grow prefixOK n (xs ++ [a]) (next (lowRemaining xs) a) else []) at hG
  by_cases ht : prefixOK (xs ++ [a]) = true
  · rw [if_pos ht] at hG
    rw [concreteLow_eq] at hc
    change zipAll (childCheck xs selected) (lowRemaining xs) steps = true at hc
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ hc ha
    by_cases hz : r = 0
    · have hs : a ∈ selected := List.contains_iff_mem.mp
        (by simpa only [childCheck,if_pos hz] using hr)
      refine ⟨a,hs,ht,?_⟩
      simpa only [lowRemaining,List.foldl_append,List.foldl_cons,List.foldl_nil] using hG
    · have hp : skip (xs ++ [a]) (r-1) = true :=
        by simpa only [childCheck,if_neg hz] using hr
      exact (skip_false _ _ hp ht).elim
  · simp [ht] at hG

private theorem lift_step (one : Bool) (n : Nat) (xs selected steps : List Nat)
    (hcheck : zipAll (childCheck xs selected) (xs.foldl next concreteLow) steps = true)
    (hc : ∀ m ∈ selected, Path one n (xs ++ [m])) : Path one (n+1) xs := by
  cases one with
  | false =>
    change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec (n+1) xs
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec]
    intro _ G hG ha
    change G ∈ grow prefixOK ((n+2)+1) xs (lowRemaining xs) at hG
    obtain ⟨a,ha',ht,hG⟩ := first_checked (n+2) xs G selected steps hcheck hG
    have h := hc a ha'
    change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec n (xs ++ [a]) at h
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec] at h
    exact h ht G hG ha
  | true =>
    change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec (n+1) xs
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec]
    intro _ lo hlo G hG ha
    change lo ∈ grow prefixOK ((n+1)+1) xs (lowRemaining xs) at hlo
    obtain ⟨a,ha',ht,hlo⟩ := first_checked (n+1) xs lo selected steps hcheck hlo
    have h := hc a ha'
    change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec n (xs ++ [a]) at h
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec] at h
    exact h ht lo hlo G hG ha

theorem finish (one : Bool) (left depth : Nat) (xs : List Nat) (p : Plan)
    (h : valid xs depth p = true)
    (hk : ∀ ys ∈ keys xs depth p, Path one left ys) :
    Path one (left+depth) xs := by
  induction depth generalizing xs p with
  | zero =>
    simpa only [Nat.add_zero] using hk xs (List.mem_singleton_self _)
  | succ depth ih =>
    cases p with
    | terminal => simp [valid] at h
    | branch steps rows =>
      rw [valid,Bool.and_eq_true_iff] at h
      apply lift_step one (left+depth) xs (rows.map Prod.fst) steps h.1
      intro m hm
      obtain ⟨⟨j,subtree⟩,hj,rfl⟩ := List.mem_map.mp hm
      exact ih (xs ++ [j]) subtree (List.all_eq_true.mp h.2 _ hj)
        (fun ys hy => hk ys (List.mem_flatMap.mpr ⟨(j,subtree),hj,hy⟩))

end E19InsideZeroOneTreeZero
end

namespace E19InsideZeroOneTreeZero

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % 2^width :: words width n (data >>> width)

private def unpack (width : Nat) (blocks : List (Nat × Nat)) : List Nat :=
  blocks.flatMap fun (n,data) => words width n data

end E19InsideZeroOneTreeZero

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8

private def Range (n : Nat) (keys : List (List Nat)) : Prop :=
  ∀ xs ∈ keys, Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec n xs

theorem range_spec :
    ∃ R : Nat → List (List Nat) → Prop, ∀ n keys, R n keys = Range n keys :=
  ⟨Range, fun _ _ => rfl⟩

theorem join {n : Nat} {as bs : List (List Nat)}
    (a : Classical.choose range_spec n as) (b : Classical.choose range_spec n bs) :
    Classical.choose range_spec n (as ++ bs) := by
  rw [Classical.choose_spec range_spec] at a b ⊢
  intro xs hx
  rcases List.mem_append.mp hx with ha | hb
  · exact a xs ha
  · exact b xs hb

theorem range_push {xs : List Nat} {keys : List (List Nat)}
    (h : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 xs)
    (rest : Classical.choose range_spec 1 keys) :
    Classical.choose range_spec 1 (xs :: keys) := by
  rw [Classical.choose_spec range_spec] at rest ⊢
  intro ys hy
  rcases List.mem_cons.mp hy with rfl | hm
  · exact h
  · exact rest ys hm

theorem range_nil : Classical.choose range_spec 1 [] := by
  rw [Classical.choose_spec range_spec]
  simp [Range]

export E19InsideZeroOneTreeZero (Plan keys valid unpack)
theorem finish : type_of% (E19InsideZeroOneTreeZero.finish false) := E19InsideZeroOneTreeZero.finish false
export E19InsideZeroOneTreeZero.Plan (terminal branch)
export E19InsideLowPaletteZero (Palette)
export E19InsideZeroOneCheckZero (StartStep verified)

private def keys1 : List (List Nat) := [[42,52],[42,82],[42,84],[42,140]]
def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_spec 4 keys1
private def keys2 : List (List Nat) := [[42,146],[42,148],[42,176],[42,208]]
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_spec 4 keys2
private def keys3 : List (List Nat) := [[42,642],[42,644],[42,648],[42,656]]
def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_spec 4 keys3
private def keys4 : List (List Nat) := [[168,208],[168,336],[168,560],[168,592]]
def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_spec 4 keys4

section

private def splitPlan : Plan := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.unpack 12 [(32,0x1002002002001004004004001001004004001002002002001000060060001001020020001001002002001001300000),(32,0x1008008008001001008008002004001004004004002060001020020020001002002002001010010010001001010010),(32,0x2010001010002004001004002060001020001002001180002004001004004004002008001008008008001002002002),(8,0x4008002008001008004020)]) [
  (42,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.unpack 12 [(32,0x10010010010010010010010010004004004004004004004004004000060060060000060000000000000000060000),(32,0x4004004004004004008008008008008008008008008008008008008008008004004004004004004060060000000000),(23,0x4008008008008008004180010010010010004004004004060060180180180060180)]) [
    (52,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (82,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (84,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (140,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (146,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (148,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (176,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (208,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (642,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (644,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (648,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (656,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal)]),
  (168,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.unpack 12 [(32,0x20020020060020020020000060012012000010010010010010010000060006006020004004004004004004000002002),(32,0x20020020060020180060180008008008008008008008008008008008008008008008008008008008008008060020020),(13,0x8008008008008008020020060060180180060)]) [
    (208,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (336,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (560,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal),
    (592,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.terminal)])]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.close_zero
  apply finish 4 2 [] splitPlan (by decide +kernel)
  have hc : Classical.choose range_spec 4 (keys1 ++ keys2 ++ keys3 ++ keys4) := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.join (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.join (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.join (h1) h2) h3) h4
  rw [Classical.choose_spec range_spec] at hc
  have he : keys [] 2 splitPlan = keys1 ++ keys2 ++ keys3 ++ keys4 := by decide +kernel
  rw [he]
  exact hc

end

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8
