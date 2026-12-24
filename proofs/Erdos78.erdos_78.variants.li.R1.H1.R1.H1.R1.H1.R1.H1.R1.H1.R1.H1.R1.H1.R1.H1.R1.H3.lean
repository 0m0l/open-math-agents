import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open List

private def opH (n c o d a b : ℕ) (r : List ℕ) (m : List Bool) : List ℕ × List Bool :=
  let x := r.getD (a%n) 0
  let y := r.getD (b%n) 0
  let w v := (r.set (d%n) (min v c), m)
  match o with
  | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
  | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
  | _ => (r, m.set (r.getD (d%n) 0) (x≠0))

private def stepRAM (c : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)) (s : ℕ × List ℕ × List Bool) : ℕ × List ℕ × List Bool :=
  match p[s.1]? with
  | none => s
  | some (o, d, a, b) =>
    if o < 9 then let z := opH 8 c o d a b s.2.1 s.2.2; (s.1+1, z.1, z.2)
    else (if s.2.1.getD (a%8) 0 = 0 then min b p.length else s.1+1, s.2.1, s.2.2)

private def reloc (off : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  p.map fun (o, d, a, b) => if o < 9 then (o, d, a, b) else (o, d, a, b + off)

private def RelocOk (p : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ p, ¬ x.1 < 9 → x.2.2.2 ≤ p.length

private def AtOffset (base : ℕ) (p P : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  base + p.length ≤ P.length ∧ ∀ i < p.length, P[base + i]? = (reloc base p)[i]?

private lemma reloc_length (off : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)) : (reloc off p).length = p.length := by
  simp [reloc]

private lemma reloc_zero (p : List (ℕ × ℕ × ℕ × ℕ)) : reloc 0 p = p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨o, d, a, b⟩
    dsimp only [reloc]
    rw [List.map_cons]
    by_cases h : o < 9
    · simp only [h, ↓reduceIte]; exact congrArg (List.cons _) ih
    · simp only [h, ↓reduceIte, Nat.add_zero]; exact congrArg (List.cons _) ih

private lemma reloc_append (off : ℕ) (p1 p2 : List (ℕ × ℕ × ℕ × ℕ)) :
    reloc off (p1 ++ p2) = reloc off p1 ++ reloc off p2 := by
  simp [reloc]

private lemma reloc_reloc (o1 o2 : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)) :
    reloc o1 (reloc o2 p) = reloc (o1 + o2) p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨o, d, a, b⟩
    dsimp only [reloc]
    rw [List.map_cons, List.map_cons, List.map_cons]
    by_cases h : o < 9
    · simp only [h, ↓reduceIte]; exact congrArg (List.cons _) ih
    · simp only [h, ↓reduceIte, Nat.add_assoc, Nat.add_comm o2 o1]; exact congrArg (List.cons _) ih

private lemma relocOk_reloc (off : ℕ) {p : List (ℕ × ℕ × ℕ × ℕ)} (h : RelocOk p) :
    ∀ x ∈ reloc off p, ¬ x.1 < 9 → x.2.2.2 ≤ p.length + off := by
  intro x hx h9
  simp only [reloc, List.mem_map] at hx
  rcases hx with ⟨⟨o, d, a, b⟩, hmem, rfl⟩
  by_cases ho : o < 9
  · simp [ho] at h9
  · simp [ho]
    have := h (o, d, a, b) hmem ho
    dsimp only at this
    omega

private lemma atOffset_self (p : List (ℕ × ℕ × ℕ × ℕ)) : AtOffset 0 p p := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp [reloc_zero]

private lemma atOffset_append_left {base : ℕ} {p1 p2 P : List (ℕ × ℕ × ℕ × ℕ)}
    (h : AtOffset base (p1 ++ p2) P) : AtOffset base p1 P := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by simp at hlen; omega, fun i hi => ?_⟩
  have hi' : i < (p1 ++ p2).length := by simp; omega
  have hg := hget i hi'
  rw [reloc_append] at hg
  have hi1 : i < (reloc base p1).length := by simpa [reloc_length] using hi
  simpa [List.getElem?_append_left hi1] using hg

private lemma atOffset_append_right {base : ℕ} {p1 p2 P : List (ℕ × ℕ × ℕ × ℕ)}
    (h : AtOffset base (p1 ++ reloc p1.length p2) P) : AtOffset (base + p1.length) p2 P := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by simp [reloc_length] at hlen; omega, fun i hi => ?_⟩
  have hi' : p1.length + i < (p1 ++ reloc p1.length p2).length := by simp [reloc_length]; omega
  have hg := hget (p1.length + i) hi'
  rw [reloc_append, reloc_reloc] at hg
  have hlen1 : (reloc base p1).length = p1.length := reloc_length _ _
  have hge : (reloc base p1).length ≤ p1.length + i := by omega
  rw [List.getElem?_append_right hge, hlen1, Nat.add_sub_cancel_left] at hg
  rw [Nat.add_assoc, hg, Nat.add_comm base p1.length]

private lemma atOffset_get {base k : ℕ} {p P : List (ℕ × ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ × ℕ}
    (h : AtOffset base p P) (hk : p[k]? = some x) :
    P[base + k]? = some (if x.1 < 9 then x else (x.1, x.2.1, x.2.2.1, x.2.2.2 + base)) := by
  have hlt : k < p.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
  have hg := h.2 k hlt
  have hget : p[k] = x := by
    simpa [List.getElem?_eq_getElem hlt] using hk
  rw [hg, reloc, List.getElem?_eq_getElem (by simp [hlt]), List.getElem_map, hget]

private lemma foldl_range_eq_iterate {α : Type*} (f : α → α) (n : ℕ) (s0 : α) :
    (List.range n).foldl (fun s _ => f s) s0 = Nat.iterate f n s0 := by
  induction n generalizing s0 with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Function.iterate_succ_apply']

private lemma opH_seven_eight (c o d a b : ℕ) (rs : List ℕ) (m : List Bool) (ho : o < 9) :
    opH 8 c o (d % 7) (if o = 0 then a else a % 7) (b % 7) rs m = opH 7 c o d a b rs m := by
  have hd : (d % 7) % 8 = d % 7 := Nat.mod_eq_of_lt (by omega)
  have ha : (a % 7) % 8 = a % 7 := Nat.mod_eq_of_lt (by omega)
  have hb : (b % 7) % 8 = b % 7 := Nat.mod_eq_of_lt (by omega)
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · simp [opH, hd]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha, hb]
  · simp [opH, hd, ha]
  · simp [opH, hd, ha]
  · omega

private lemma opH_preserves (c o d a b : ℕ) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = 8) (h7 : rs.getD 7 0 = 0) :
    (opH 7 c o d a b rs m).1.length = 8 ∧
    (opH 7 c o d a b rs m).1.getD 7 0 = 0 := by
  have hlt : d % 7 < 7 := Nat.mod_lt _ (by omega)
  have hset : ∀ v, (rs.set (d % 7) v).length = 8 ∧ (rs.set (d % 7) v).getD 7 0 = 0 := by
    intro v
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.getD]
    rw [List.getElem?_set_ne (by omega)]
    simpa [List.getD] using h7
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · exact hset _
  · exact hset _
  · exact hset _
  · exact hset _
  · exact hset _
  · exact hset _
  · exact hset _
  · exact hset _
  · exact ⟨hlen, h7⟩
  · exact ⟨hlen, h7⟩

private lemma foldl_const_eq {α : Type*} (f : α → ℕ → α) (a : α) (hf : ∀ n, f a n = a) (m : ℕ) :
    (List.range m).foldl f a = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hf]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  open List OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 in
  intro K
  dsimp only
  let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let p0 : M := fun _ f _ r m => some (f, r, m)
  let pA (o d a b : ℕ) : M := fun c f _ r m => match f with | 0 => none | k+1 => let z := opH 7 c o d a b r m; some (k, z.1, z.2)
  let pS (g1 g2 : M) : M := fun c f i r m => (g1 c f i r m).bind fun (k, r1, m1) => g2 c k i r1 m1
  let pI (q : ℕ) (g1 g2 : M) : M := fun c f i r m =>
    match f with
    | 0 => none
    | k+1 =>
      if r.getD (q%7) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1, r2, m2) => some (k', r2, m2) | _ => none
  let pW (q : ℕ) (gb : M) : M := fun c f i r m =>
    ((List.range (f+1)).foldl (fun st _ => match st with
      | some (false, k+1, r, m) => if r.getD (q%7) 0 = 0 then some (true, k, r, m)
        else match gb c k i r m with | some (k'+1, r', m') => some (false, k', r', m') | _ => none
      | _ => st) (some (false, f, r, m))).bind fun (dn, k, r, m) => if dn then some (k, r, m) else none
  let Compiles (G : M) : Prop :=
    ∃ p : List (ℕ × ℕ × ℕ × ℕ), RelocOk p ∧
      ∀ c f inp rs m rem rs' m', G c f inp rs m = some (rem, rs', m') →
        rem ≤ f ∧
        (rs.length = 8 → rs.getD 7 0 = 0 →
          rs'.length = 8 ∧ rs'.getD 7 0 = 0 ∧
          ∀ base P, AtOffset base p P →
            Nat.iterate (stepRAM c P) (f - rem) (base, rs, m) = (base + p.length, rs', m'))
  intro G hG
  have hcomp : Compiles G := by
    refine hG Compiles ?_ ?_ ?_ ?_ ?_
    · refine ⟨[], fun x hx => by simp at hx, ?_⟩
      intro c f inp rs m rem rs' m' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨le_rfl, fun hlen h7 => ⟨hlen, h7, fun base P _ => by simp⟩⟩
    · intro o d a b ho
      refine ⟨[(o, d % 7, if o = 0 then a else a % 7, b % 7)], ?_, ?_⟩
      · intro x hx h9
        simp only [List.mem_singleton] at hx
        subst hx
        exact absurd ho h9
      · intro c f inp rs m rem rs' m' h
        cases f with
        | zero => simp at h
        | succ k =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.le_succ _, fun hlen h7 => ?_⟩
          have hp := opH_preserves c o d a b rs m hlen h7
          refine ⟨hp.1, hp.2, fun base P hAt => ?_⟩
          have hhd := atOffset_get hAt (k := 0) rfl
          simp only [ho, ↓reduceIte, Nat.add_zero] at hhd
          rw [show k + 1 - k = 1 by omega]
          simp only [Function.iterate_one, stepRAM, hhd, ho, ↓reduceIte, opH_seven_eight _ _ _ _ _ _ _ ho]
          rfl
    · intro g1 g2 ⟨p1, hok1, h1⟩ ⟨p2, hok2, h2⟩
      refine ⟨p1 ++ reloc p1.length p2, ?_, ?_⟩
      · intro x hx h9
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · have := hok1 x hx h9; simp; omega
        · have := relocOk_reloc p1.length hok2 x hx h9; simp [reloc_length]; omega
      · intro c f inp rs m rem rs' m' h
        simp only [Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨k1, r1, m1⟩, hg1, hg2⟩
        obtain ⟨hk1, h1b⟩ := h1 c f inp rs m k1 r1 m1 hg1
        obtain ⟨hk2, h2b⟩ := h2 c k1 inp r1 m1 rem rs' m' hg2
        refine ⟨hk2.trans hk1, fun hlen h7 => ?_⟩
        obtain ⟨hlen1, h71, hrun1⟩ := h1b hlen h7
        obtain ⟨hlen2, h72, hrun2⟩ := h2b hlen1 h71
        refine ⟨hlen2, h72, fun base P hAt => ?_⟩
        have hAt1 := atOffset_append_left hAt
        have hAt2 := atOffset_append_right hAt
        rw [show f - rem = (k1 - rem) + (f - k1) by omega, Function.iterate_add_apply]
        rw [hrun1 base P hAt1, hrun2 (base + p1.length) P hAt2]
        simp [reloc_length, Nat.add_assoc]
    · intro q g1 g2 ⟨p1, hok1, h1⟩ ⟨p2, hok2, h2⟩
      let off1 := 1 + p2.length + 1
      let p := [(9, 0, q % 7, off1)] ++ reloc 1 p2 ++ [(9, 0, 7, off1 + p1.length)] ++ reloc off1 p1
      refine ⟨p, ?_, ?_⟩
      · intro x hx h9
        have hplen : p.length = off1 + p1.length := by
          simp [p, off1, reloc_length]; omega
        rw [hplen]
        simp only [p, List.mem_append, List.mem_singleton] at hx
        rcases hx with ((rfl | hx) | rfl) | hx
        · dsimp only; omega
        · have := relocOk_reloc 1 hok2 x hx h9; dsimp only [off1]; omega
        · dsimp only; omega
        · have := relocOk_reloc off1 hok1 x hx h9; omega
      · intro c f inp rs m rem rs' m' h
        cases f with
        | zero => simp at h
        | succ k =>
          dsimp only [pI] at h
          split_ifs at h with hq
          · obtain ⟨hk1, h1b⟩ := h1 c k inp rs m rem rs' m' h
            refine ⟨Nat.le_trans hk1 (Nat.le_succ _), fun hlen h7 => ?_⟩
            obtain ⟨hlen1, h71, hrun1⟩ := h1b hlen h7
            refine ⟨hlen1, h71, fun base P hAt => ?_⟩
            have hplen : p.length = off1 + p1.length := by simp [p, off1, reloc_length]; omega
            have hAt1 : AtOffset (base + off1) p1 P := by
              have h' : AtOffset base (([(9, 0, q % 7, off1)] ++ reloc 1 p2 ++ [(9, 0, 7, off1 + p1.length)]) ++ reloc off1 p1) P := hAt
              have hlen_prefix : ([(9, 0, q % 7, off1)] ++ reloc 1 p2 ++ [(9, 0, 7, off1 + p1.length)]).length = off1 := by
                simp [off1, reloc_length]; omega
              have h'' : AtOffset base (([(9, 0, q % 7, off1)] ++ reloc 1 p2 ++ [(9, 0, 7, off1 + p1.length)]) ++
                  reloc ([(9, 0, q % 7, off1)] ++ reloc 1 p2 ++ [(9, 0, 7, off1 + p1.length)]).length p1) P := by
                rw [hlen_prefix]; exact h'
              have hres := atOffset_append_right h''
              rw [hlen_prefix] at hres
              exact hres
            have hhd := atOffset_get hAt (k := 0) rfl
            simp only [Nat.add_zero, show ¬ (9 < 9) from by omega, ↓reduceIte] at hhd
            have hq8 : (q % 7) % 8 = q % 7 := Nat.mod_eq_of_lt (by omega)
            have hmin : min (off1 + base) P.length = off1 + base := by
              have := hAt.1; rw [hplen] at this; omega
            rw [show k + 1 - rem = (k - rem) + 1 by omega, Function.iterate_add_apply, Function.iterate_one]
            simp only [stepRAM, hhd, show ¬ (9 < 9) from by omega, ↓reduceIte, hq8, hq, hmin]
            rw [Nat.add_comm off1 base, hrun1 (base + off1) P hAt1, hplen, Nat.add_assoc]
          · cases hg2 : g2 c k inp rs m with
            | none => simp [hg2] at h
            | some v =>
              rcases v with ⟨k2, r2, m2⟩
              cases k2 with
              | zero => simp [hg2] at h
              | succ k2' =>
                simp only [hg2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hk2, h2b⟩ := h2 c k inp rs m (k2' + 1) r2 m2 hg2
                refine ⟨by omega, fun hlen h7 => ?_⟩
                obtain ⟨hlen2, h72, hrun2⟩ := h2b hlen h7
                refine ⟨hlen2, h72, fun base P hAt => ?_⟩
                have hplen : p.length = off1 + p1.length := by simp [p, off1, reloc_length]; omega
                have hAt2 : AtOffset (base + 1) p2 P := by
                  have h123 : AtOffset base (([(9, 0, q % 7, off1)] ++ reloc 1 p2) ++ ([(9, 0, 7, off1 + p1.length)] ++ reloc off1 p1)) P := by
                    simpa [p, List.append_assoc] using hAt
                  have h12 : AtOffset base ([(9, 0, q % 7, off1)] ++ reloc [(9, 0, q % 7, off1)].length p2) P :=
                    atOffset_append_left h123
                  simpa using atOffset_append_right h12
                have hhd := atOffset_get hAt (k := 0) rfl
                simp only [Nat.add_zero, show ¬ (9 < 9) from by omega, ↓reduceIte] at hhd
                have hjmp : P[base + (1 + p2.length)]? = some (9, 0, 7, (off1 + p1.length) + base) := by
                  have hlen12 : ([(9, 0, q % 7, off1)] ++ reloc 1 p2).length = 1 + p2.length := by
                    simp [reloc_length]; omega
                  have h123 : p[1 + p2.length]? = some (9, 0, 7, off1 + p1.length) := by
                    have hp_eq : p = ([(9, 0, q % 7, off1)] ++ reloc 1 p2) ++ ((9, 0, 7, off1 + p1.length) :: reloc off1 p1) := by
                      simp [p, List.append_assoc]
                    rw [hp_eq, List.getElem?_append_right (by rw [hlen12]), hlen12, Nat.sub_self]
                    rfl
                  simpa using atOffset_get hAt h123
                have hq8 : (q % 7) % 8 = q % 7 := Nat.mod_eq_of_lt (by omega)
                have h78 : 7 % 8 = 7 := by omega
                have hmin : min ((off1 + p1.length) + base) P.length = (off1 + p1.length) + base := by
                  have := hAt.1; rw [hplen] at this; omega
                rw [show k + 1 - k2' = 1 + ((k - (k2' + 1)) + 1) by omega]
                rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
                simp only [stepRAM, hhd, show ¬ (9 < 9) from by omega, ↓reduceIte, hq8, hq]
                rw [hrun2 (base + 1) P hAt2, show base + 1 + p2.length = base + (1 + p2.length) by omega]
                simp only [hjmp, show ¬ (9 < 9) from by omega, ↓reduceIte, h78, h72, hmin]
                rw [hplen, Nat.add_comm (off1 + p1.length) base]
    · intro q gb ⟨pb, hokb, hb⟩
      let p := [(9, 0, q % 7, 1 + pb.length + 1)] ++ reloc 1 pb ++ [(9, 0, 7, 0)]
      refine ⟨p, ?_, ?_⟩
      · intro x hx h9
        have hplen : p.length = 1 + pb.length + 1 := by simp [p, reloc_length]; omega
        rw [hplen]
        simp only [p, List.mem_append, List.mem_singleton] at hx
        rcases hx with (rfl | hx) | rfl
        · dsimp only; omega
        · have := relocOk_reloc 1 hokb x hx h9; omega
        · dsimp only; omega
      · intro c f inp rs m rem rs' m' h
        have hplen : p.length = 1 + pb.length + 1 := by simp [p, reloc_length]; omega
        simp only [Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨dn, rem0, rs0, m0⟩, hfold, hdn⟩
        cases dn with
        | false => simp at hdn
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdn
          rcases hdn with ⟨rfl, rfl, rfl⟩
          have hloop : ∀ (n : ℕ) (k : ℕ) (rk : List ℕ) (mk : List Bool),
              (List.range n).foldl (fun st _ => match st with
                | some (false, k+1, r, m) => if r.getD (q%7) 0 = 0 then some (true, k, r, m)
                  else match gb c k inp r m with | some (k'+1, r', m') => some (false, k', r', m') | _ => none
                | _ => st) (some (false, k, rk, mk)) = some (true, rem0, rs0, m0) →
              rem0 ≤ k ∧
              (rk.length = 8 → rk.getD 7 0 = 0 →
                rs0.length = 8 ∧ rs0.getD 7 0 = 0 ∧
                ∀ base P, AtOffset base p P →
                  Nat.iterate (stepRAM c P) (k - rem0) (base, rk, mk) = (base + p.length, rs0, m0)) := by
            intro n
            induction n with
            | zero =>
              intro k rk mk h0
              simp at h0
            | succ n ih =>
              intro k rk mk hn
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map] at hn
              cases k with
              | zero =>
                dsimp only at hn
                rw [foldl_const_eq _ _ (fun _ => rfl)] at hn
                simp at hn
              | succ k' =>
                dsimp only at hn
                split_ifs at hn with hq
                · rw [foldl_const_eq _ _ (fun _ => rfl)] at hn
                  simp only [Option.some.injEq, Prod.mk.injEq] at hn
                  rcases hn with ⟨_, rfl, rfl, rfl⟩
                  refine ⟨Nat.le_succ _, fun hlen h7 => ⟨hlen, h7, fun base P hAt => ?_⟩⟩
                  have hhd := atOffset_get hAt (k := 0) rfl
                  simp only [Nat.add_zero, show ¬ (9 < 9) from by omega, ↓reduceIte] at hhd
                  have hq8 : (q % 7) % 8 = q % 7 := Nat.mod_eq_of_lt (by omega)
                  have hmin : min ((1 + pb.length + 1) + base) P.length = (1 + pb.length + 1) + base := by
                    have := hAt.1; rw [hplen] at this; omega
                  rw [show k' + 1 - k' = 1 by omega]
                  simp only [Function.iterate_one, stepRAM, hhd, show ¬ (9 < 9) from by omega, ↓reduceIte, hq8, hq, hmin]
                  rw [hplen, Nat.add_comm (1 + pb.length + 1) base]
                · cases hgb : gb c k' inp rk mk with
                  | none =>
                    rw [hgb] at hn
                    dsimp at hn
                    rw [foldl_const_eq _ _ (fun _ => rfl)] at hn
                    simp at hn
                  | some v =>
                    rcases v with ⟨kb, rb, mb⟩
                    cases kb with
                    | zero =>
                      rw [hgb] at hn
                      dsimp at hn
                      rw [foldl_const_eq _ _ (fun _ => rfl)] at hn
                      simp at hn
                    | succ kb' =>
                      rw [hgb] at hn
                      obtain ⟨hkb, hbb⟩ := hb c k' inp rk mk (kb' + 1) rb mb hgb
                      obtain ⟨hrem_rec, hrec⟩ := ih kb' rb mb hn
                      refine ⟨by omega, fun hlen h7 => ?_⟩
                      obtain ⟨hlenb, h7b, hrunb⟩ := hbb hlen h7
                      obtain ⟨hlen_end, h7_end, hrun_end⟩ := hrec hlenb h7b
                      refine ⟨hlen_end, h7_end, fun base P hAt => ?_⟩
                      have hAtb : AtOffset (base + 1) pb P := by
                        have h12 : AtOffset base ([(9, 0, q % 7, 1 + pb.length + 1)] ++ reloc [(9, 0, q % 7, 1 + pb.length + 1)].length pb) P :=
                          atOffset_append_left hAt
                        simpa using atOffset_append_right h12
                      have hhd := atOffset_get hAt (k := 0) rfl
                      simp only [Nat.add_zero, show ¬ (9 < 9) from by omega, ↓reduceIte] at hhd
                      have hjmp : P[base + (1 + pb.length)]? = some (9, 0, 7, 0 + base) := by
                        have hlen12 : ([(9, 0, q % 7, 1 + pb.length + 1)] ++ reloc 1 pb).length = 1 + pb.length := by
                          simp [reloc_length]; omega
                        have h123 : p[1 + pb.length]? = some (9, 0, 7, 0) := by
                          dsimp only [p]
                          rw [List.getElem?_append_right (by rw [hlen12]), hlen12, Nat.sub_self]
                          rfl
                        simpa using atOffset_get hAt h123
                      have hq8 : (q % 7) % 8 = q % 7 := Nat.mod_eq_of_lt (by omega)
                      have h78 : 7 % 8 = 7 := by omega
                      have hmin : min (0 + base) P.length = base := by
                        have := hAt.1; omega
                      have hstep1 : stepRAM c P (base, rk, mk) = (base + 1, rk, mk) := by
                        simp only [stepRAM, hhd, show ¬ (9 < 9) from by omega, ↓reduceIte, hq8]
                        rw [if_neg hq]
                      have hstep2 : stepRAM c P (base + (1 + pb.length), rb, mb) = (base, rb, mb) := by
                        simp only [stepRAM, hjmp, show ¬ (9 < 9) from by omega, ↓reduceIte, h78, h7b, hmin]
                      rw [show k' + 1 - rem0 = (kb' - rem0) + (1 + ((k' - (kb' + 1)) + 1)) by omega]
                      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
                      rw [Function.iterate_one, hstep1]
                      rw [hrunb (base + 1) P hAtb, show base + 1 + pb.length = base + (1 + pb.length) by omega, hstep2]
                      exact hrun_end base P hAt
          exact hloop (f + 1) f rs m hfold
  obtain ⟨p, _, hp⟩ := hcomp
  refine ⟨p, fun w i remS rS mS hG => ?_⟩
  have h1 := hp (w^K+w) (w^K+w) [] (w :: replicate 7 0) (i ++ replicate (w^K+w) false) remS rS mS hG
  obtain ⟨hrem, h2⟩ := h1
  obtain ⟨_, _, hrun⟩ := h2 (by simp) (by simp [List.getD])
  have hrun0 := hrun 0 p (atOffset_self p)
  rw [foldl_range_eq_iterate]
  have hsplit : w^K+w = remS + ((w^K+w) - remS) := by omega
  have hstut : ∀ n, Nat.iterate (stepRAM (w^K+w) p) n (p.length, rS, mS) = (p.length, rS, mS) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [stepRAM]
  have hiter0 : Nat.iterate (stepRAM (w^K+w) p) (remS + ((w^K+w) - remS))
      (0, w :: replicate 7 0, i ++ replicate (w^K+w) false) = (p.length, rS, mS) := by
    rw [Function.iterate_add_apply, hrun0, zero_add]
    exact hstut remS
  have hiter : Nat.iterate (stepRAM (w^K+w) p) (w^K+w) (0, w :: replicate 7 0, i ++ replicate (w^K+w) false) =
      (p.length, rS, mS) := by
    rwa [← hsplit] at hiter0
  change (Nat.iterate (stepRAM (w^K+w) p) (w^K+w) (0, w :: replicate 7 0, i ++ replicate (w^K+w) false)).2.2.headD false = mS.headD false
  rw [hiter]
