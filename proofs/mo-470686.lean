import OMAStatements.S_mo_470686
import Mathlib

-- Problem: mo-470686
-- Upstream: https://mathoverflow.net/questions/470686
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_470686
namespace OMA.Aux_mo_470686

variable {A B C : AbGrp}

lemma ident (G : AbGrp) : IsAbIso (abId G) :=
  ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

lemma comp {f : AbHom A B} {g : AbHom B C} (hg : IsAbIso g) (hf : IsAbIso f) :
    IsAbIso (abComp g f) := by
  refine ⟨fun x y h => hf.1 x y (hg.1 _ _ h), ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := hg.2 z
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨x, rfl⟩

lemma inject {f : AbHom A B} {g : AbHom B C} (h : IsExactAt f g)
    (hz : IsAbZero A) : IsAbInj g := by
  intro x y he
  obtain ⟨a, ha⟩ := (h (B.add x (B.neg y))).mp (by
    rw [g.map_add, g.map_neg, he, C.add_neg])
  rw [hz a, f.map_zero] at ha
  have t := congrArg (fun z => B.add z y) ha
  rw [B.zero_add, B.add_assoc, B.add_comm (B.neg y), B.add_neg,
    B.add_comm x, B.zero_add] at t
  exact t.symm

variable {S : FirstQuadSS} {N : Nat}

lemma iter (h : HasZeroStrip S N) (q r : Nat) (hr : r + 1 ≤ N) (hq : r ≤ q) :
    IsAbIso (col0Iter S q r) := by
  induction r with
  | zero => exact ident _
  | succ r ih =>
    rw [col0Iter]
    apply comp _ (ih (by omega) (by omega))
    refine ⟨?_, S.pageStep_surj _ _⟩
    obtain ⟨m, hm⟩ : ∃ m, q = r + 1 + m := ⟨q - (r+1), by omega⟩
    rw [hm]
    exact inject (S.pageStep_exact r m)
      (S.zero_persists _ _ _ (h _ _ (by omega) (by omega)))

def tailMap (S : FirstQuadSS) (q : Nat) :=
  abComp (S.edgeToA q) (S.stabilize_col0 q)

lemma tailIso (h : HasZeroStrip S N) (q : Nat) (hq : q ≤ N) :
    IsAbIso (tailMap S q) :=
  comp (S.edgeToA_iso_of_strip_zero q fun p hp hd =>
    S.zero_persists_inf _ _ (h p _ hp (hd.trans hq))) (S.stabilize_col0_iso q)

lemma edge (h : HasZeroStrip S N) (q : Nat) (hq : q + 1 ≤ N) :
    IsAbIso (edgeHom S q) :=
  comp (g := tailMap S q) (f := col0Iter S q q) (tailIso h q (by omega)) (iter h q q hq le_rfl)

def lastMap (S : FirstQuadSS) (m : Nat) :=
  abComp (tailMap S (m+1)) (S.pageStep m (m+1))

lemma lastExact {m : Nat} (h : HasZeroStrip S (m+1)) :
    IsExactAt (S.d m 0 0) (lastMap S m) := by
  intro b
  rw [← S.pageStep_exact m 0 b]
  let g := tailMap S (m+1)
  change g.toFun _ = _ ↔ _
  rw [← g.map_zero]
  exact ⟨fun e => (tailIso h _ le_rfl).1 _ _ e, congrArg g.toFun⟩

lemma nonzero (h : HasZeroStrip S 8) (u : AbIso (S.E 7 9 0) Z2Grp)
    (v : AbIso (S.E 0 0 8) (abSum Z2Grp Z2Grp)) : ¬ IsAbZero (S.A 8) := by
  rintro hz
  obtain ⟨f, hf⟩ := u
  obtain ⟨g, hg⟩ := v
  have reach (b : Bool × Bool) : ∃ a x, (S.d 7 0 0).toFun a =
      (col0Iter S 8 7).toFun x ∧ g.toFun x = b := by
    obtain ⟨x, hx⟩ := hg.2 b
    obtain ⟨a, ha⟩ := (lastExact (m := 7) h ((col0Iter S 8 7).toFun x)).mp (hz _)
    exact ⟨a, x, ha, hx⟩
  obtain ⟨a,x,ha,hx⟩ := reach (true,false)
  obtain ⟨b,y,hb,hy⟩ := reach (false,true)
  obtain ⟨c,z,hc,hz'⟩ := reach (true,true)
  have eq {i j : (S.E 7 9 0).Carrier} {s t : (S.E 0 0 8).Carrier}
      (hi : (S.d 7 0 0).toFun i = (col0Iter S 8 7).toFun s)
      (hj : (S.d 7 0 0).toFun j = (col0Iter S 8 7).toFun t)
      (e : f.toFun i = f.toFun j) : g.toFun s = g.toFun t := by
    rw [hf.1 _ _ e] at hi
    exact congrArg g.toFun ((iter h 8 7 (by decide) (by decide)).1 _ _ (hi.symm.trans hj))
  have tri (i j k : Bool) : i = j ∨ i = k ∨ j = k := by decide +revert
  rcases tri (f.toFun a) (f.toFun b) (f.toFun c) with e|e|e
  · have := eq ha hb e
    rw [hx, hy] at this
    cases this
  · have := eq ha hc e
    rw [hx, hz'] at this
    cases this
  · have := eq hb hc e
    rw [hy, hz'] at this
    cases this

def nullHom (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add _).symm
  map_neg _ := (H.add_neg H.zero).symm.trans (H.zero_add _)

structure Row where
  K : AbGrp
  X : AbGrp
  Y : AbGrp
  i : AbHom K X
  f : AbHom X Y
  onto : IsAbSurj f
  ker : IsExactAt i f

lemma trivialExact (G H : AbGrp) : IsExactAt (nullHom G H) (abId H) := by
  intro b
  exact ⟨fun h => ⟨G.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

def same (G : AbGrp) : Row :=
  ⟨ZeroGrp, G, G, nullHom _ _, abId _, (ident _).2, trivialExact _ _⟩

def kill (G : AbGrp) : Row :=
  ⟨G, G, ZeroGrp, abId _, nullHom _ _, fun _ => ⟨G.zero, rfl⟩,
    fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩

def pairRow : Row where
  K := Z2Grp
  X := abSum Z2Grp Z2Grp
  Y := Z2Grp
  i := ⟨fun x => (x,false), rfl, fun _ _ => rfl, fun _ => rfl⟩
  f := ⟨fun x => x.2, rfl, fun _ _ => rfl, fun _ => rfl⟩
  onto := fun x => ⟨(false,x), rfl⟩
  ker := by
    rintro ⟨x,y⟩
    change y = false ↔ ∃ z : Bool, (z,false) = (x,y)
    exact ⟨fun h => ⟨x, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩

variable (R : Nat → Row)

def col (r q : Nat) := if r < q then (R q).X else (R q).Y

structure Step (G H J : AbGrp) (P : Prop) where
  d : AbHom G H
  f : AbHom H J
  onto : IsAbSurj f
  ker : IsExactAt d f
  high : P → IsAbIso f

def unchanged (G H : AbGrp) (P : Prop) : Step G H H P :=
  ⟨nullHom _ _, abId _, (ident _).2, trivialExact _ _, fun _ => ident _⟩

def step (r q : Nat) :
    Step (R (r+1)).K (col R r q) (col R (r+1) q) (q < r+1) := by
  unfold col
  by_cases e : q = r+1
  · subst q
    rw [if_pos (by omega), if_neg (by omega)]
    exact ⟨(R _).i, (R _).f, (R _).onto, (R _).ker, fun h => False.elim (by omega)⟩
  · by_cases h : r < q
    · rw [if_pos h, if_pos (by omega)]
      exact unchanged _ _ _
    · rw [if_neg h, if_neg (by omega)]
      exact unchanged _ _ _

def page (r p q : Nat) : AbGrp :=
  match p with
  | 0 => col R r q
  | n+1 => (R n).K

lemma persist (r p q : Nat) (h : IsAbZero (page R 0 p q)) :
    IsAbZero (page R r p q) := by
  cases p with
  | succ => exact h
  | zero =>
    induction r with
    | zero => exact h
    | succ r ih =>
      intro y
      obtain ⟨x, rfl⟩ := (step R r q).onto y
      rw [ih x]
      exact (step R r q).f.map_zero

def model : FirstQuadSS where
  E := page R
  d r p q := by
    cases p with
    | zero => exact (step R r (r+1+q)).d
    | succ => exact nullHom _ _
  pageStep r q := (step R r q).f
  pageStep_surj r q := (step R r q).onto
  pageStep_exact r m := (step R r (r+1+m)).ker
  pageStep_iso_high r q := (step R r q).high
  zero_persists := persist R
  EInf p q := page R q p q
  stabilize_col0 _ := abId _
  stabilize_col0_iso _ := ident _
  zero_persists_inf p q := persist R q p q
  A q := page R q 0 q
  edgeToA _ := abId _
  edgeToA_iso_of_strip_zero _ _ := ident _

def cyc := ZModGrp 240 (by decide)

def stringRow (q : Nat) := if q = 7 then kill cyc else same ZeroGrp
def fiveRow (q : Nat) := if q = 8 then pairRow else same cyc

lemma stripString : HasZeroStrip (model stringRow) 7 := by
  rintro (_|p) q hp hd
  · omega
  change IsAbZero (stringRow p).K
  rw [stringRow, if_neg (by omega)]
  exact fun _ => rfl

lemma stripFive : HasZeroStrip (model fiveRow) 8 := by
  rintro (_|p) q hp hd
  · omega
  change IsAbZero (fiveRow p).K
  rw [fiveRow, if_neg (by omega)]
  exact fun _ => rfl

end OMA.Aux_mo_470686

open OMA.Aux_mo_470686

theorem OMA.solution : type_of% @OMA.S_mo_470686.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    rw [whiteheadPiBO, if_pos (by omega)]
    exact fun _ => rfl
  · intro h
    exact (by decide : (1 : Int) ≠ 0) (h (1 : Int))
  · intro k hk
    rw [whiteheadPiBO, if_pos (by omega)]
    exact fun _ => rfl
  · intro h
    exact (by decide : true ≠ false) (h true)
  · intro S N h
    refine ⟨edge h, ?_⟩
    rintro m rfl
    refine ⟨col0Iter S (m+1) m, lastMap S m, iter h _ _ le_rfl (by omega),
      ?_, lastExact h, fun _ => rfl⟩
    intro y
    obtain ⟨z, rfl⟩ := (tailIso h _ le_rfl).2 y
    obtain ⟨x, rfl⟩ := S.pageStep_surj m (m+1) z
    exact ⟨x, rfl⟩
  · intro S h
    exact ⟨fun d hd => edge h d (by omega), nonzero h⟩
  · intro S h d hd
    exact edge h d (by omega)
  · exact ⟨model stringRow, stripString, ⟨abId cyc, ident cyc⟩, fun _ => rfl⟩
  · exact ⟨model fiveRow, stripFive, ⟨abId cyc, ident cyc⟩,
      ⟨abId (abSum Z2Grp Z2Grp), ident _⟩, ⟨abId Z2Grp, ident _⟩,
      ⟨abId cyc, ident cyc⟩, ⟨abId Z2Grp, ident _⟩⟩
