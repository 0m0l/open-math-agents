import OMAStatements.S_mo_415486

/-!
# Proof of mo-415486 (D147, own work)

Parts 1 and 2 are immediate from the definitions. For strictness we use an explicit finite
lattice L0 with 20 elements (found by computer search, given by its join and meet tables packed
into one natural number). L0 is semidistributive, its three atoms join to the top, so no join
irreducible lies above the socle (the intermediate property holds vacuously), while the join
irreducibles 4 and 5 generate the same congruence (explicit chains of perspectivities in both
directions), so L0 is not congruence uniform. Adjoining a new bottom to L0 gives L1 with 21
elements: still semidistributive, its socle is the old bottom, every old join irreducible lies
above it, and the same pair (now 5 and 6) violates the intermediate property.
All table facts are checked by small Boolean programs evaluated by the kernel.
-/

namespace OMA.mo_415486_proof

def allN (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun i acc => acc && p i) n

theorem allN_sound (p : Nat → Bool) : ∀ n, allN n p = true → ∀ i, i < n → p i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro h i hi
    have h' : (allN m p && p m) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | he
    · exact ih h'.1 i hl
    · rw [he]; exact h'.2

def F (n t a b : Nat) : Nat := (t >>> (5 * (a * n + b))) % 32 % n
def G (n t a b : Nat) : Nat := (t >>> (5 * (n * n + a * n + b))) % 32 % n

structure TT (n t : Nat) where
  v : Nat
  h : v < n

theorem TT.ext' {n t : Nat} {a b : TT n t} (e : a.v = b.v) : a = b := by
  cases a; cases b; cases e; rfl

theorem allT {n t : Nat} {p : Nat → Bool} (h : allN n p = true) (x : TT n t) : p x.v = true :=
  allN_sound p n h x.v x.h

instance instMaxTT (n t : Nat) : Max (TT n t) :=
  ⟨fun a b => ⟨F n t a.v b.v, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.h)⟩⟩
instance instMinTT (n t : Nat) : Min (TT n t) :=
  ⟨fun a b => ⟨G n t a.v b.v, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.h)⟩⟩

def latB (n t : Nat) : Bool := allN n fun a => allN n fun b =>
  (F n t a b == F n t b a) && (G n t a b == G n t b a) && (F n t a (G n t a b) == a) &&
  (G n t a (F n t a b) == a) && allN n fun c =>
  (F n t (F n t a b) c == F n t a (F n t b c)) && (G n t (G n t a b) c == G n t a (G n t b c))

theorem latAB {n t : Nat} (hc : latB n t = true) (a b : TT n t) :
    F n t a.v b.v = F n t b.v a.v ∧ G n t a.v b.v = G n t b.v a.v ∧
    F n t a.v (G n t a.v b.v) = a.v ∧ G n t a.v (F n t a.v b.v) = a.v ∧
    ∀ c : TT n t, F n t (F n t a.v b.v) c.v = F n t a.v (F n t b.v c.v) ∧
      G n t (G n t a.v b.v) c.v = G n t a.v (G n t b.v c.v) := by
  have h1 := allT (t := t) hc a
  have h2 := allT (t := t) h1 b
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, fun c => ?_⟩
  have h3 := allT (t := t) h2.2 c
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact h3

def mkLat (n t : Nat) (hc : latB n t = true) : Lattice (TT n t) :=
  Lattice.mk' (fun a b => TT.ext' (latAB hc a b).1)
    (fun a b c => TT.ext' ((latAB hc a b).2.2.2.2 c).1)
    (fun a b => TT.ext' (latAB hc a b).2.1)
    (fun a b c => TT.ext' ((latAB hc a b).2.2.2.2 c).2)
    (fun a b => TT.ext' (latAB hc a b).2.2.1)
    (fun a b => TT.ext' (latAB hc a b).2.2.2.1)

def sdB (n t : Nat) : Bool := allN n fun x => allN n fun y => allN n fun z =>
  ((F n t x y != F n t x z) || (F n t x (G n t y z) == F n t x y)) &&
  ((G n t x y != G n t x z) || (G n t x (F n t y z) == G n t x y))

theorem sd_of {n t : Nat} (hc : latB n t = true) (hs : sdB n t = true) :
    @OMA.S_mo_415486.Semidistributive (TT n t) (mkLat n t hc) := by
  intro x y z
  have h := allT (t := t) (allT (t := t) (allT (t := t) hs x) y) z
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨fun e => TT.ext' ?_, fun e => TT.ext' ?_⟩
  · rcases h.1 with h1 | h1
    · exact absurd (congrArg TT.v e) h1
    · exact h1
  · rcases h.2 with h1 | h1
    · exact absurd (congrArg TT.v e) h1
    · exact h1

def lowB (n t j p : Nat) : Bool :=
  (F n t p j == j) && (p != j) && allN n (fun x => (F n t x j != j) || (x == j) || (F n t x p == p))

theorem lower_of {n t : Nat} (hc : latB n t = true) (j p : TT n t) (h : lowB n t j.v p.v = true) :
    @OMA.S_mo_415486.Lower (TT n t) (mkLat n t hc) j p := by
  simp only [lowB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  unfold OMA.S_mo_415486.Lower
  refine ⟨TT.ext' h.1.1, fun e => h.1.2 (congrArg TT.v e), fun x hx hne => TT.ext' ?_⟩
  have hx' := allT (t := t) h.2 x
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hx'
  rcases hx' with (h1 | h1) | h1
  · exact absurd (congrArg TT.v hx) h1
  · exact absurd (TT.ext' h1) hne
  · exact h1

theorem up {L : Type} [Lattice L] (c : LatticeCon L) {a b a' b' : L} (t : L) (h : c.r a b)
    (e1 : a ⊔ t = a') (e2 : b ⊔ t = b') : c.r a' b' := by
  subst e1; subst e2; exact c.sup h (c.iseqv.refl t)

theorem dn {L : Type} [Lattice L] (c : LatticeCon L) {a b a' b' : L} (t : L) (h : c.r a b)
    (e1 : a ⊓ t = a') (e2 : b ⊓ t = b') : c.r a' b' := by
  subst e1; subst e2; exact c.inf h (c.iseqv.refl t)

/-! ## The 20-element lattice L0 -/

def T0 : Nat := 8065598407256967147357827252983653077256691241573587333006291198646456325323816605811861882942172313423119222349368185904111225248363277036799504079941607294527330741976732486165213358785990843283235546223601697301221048578286718607460940938800754474867406235955482752152411443669145230303452213391211535688316879466181703739339553772906320275065201104824854188884730705772308265966125157420009241533194204041517359949326387373290506187744535931141976769372590322220043412811271792214570365140975258771157216858671343265421826353773902530119900741386894524443462404773139130845262637979177337406411231531465273791723266164943747241902443934890427261569785957860424185227165564683158544840887207113357965546203607362517911891791139653527697479775105865164304564110734456326130620333048806916780949599679036115529781523727632122873592886330964940247017330828489665858422638639109094066968362399445696122136121277145827009024363355345796527252645320570100997700385649700165879330413144497598036644853349099199631241135923654978368482908338519450989225201633134793000947735600391351643889438216711954301414682999762960833057697293265238152286959654255427000765123681711246558653873431051609910795259548370976

theorem hc0 : latB 20 T0 = true := by decide +kernel

abbrev L0 : Type := TT 20 T0

instance iL0 : Lattice L0 := mkLat 20 T0 hc0

theorem fin0 : Finite L0 :=
  Finite.intro (n := 20) ⟨fun x => ⟨x.v, x.h⟩, fun i => ⟨i.val, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩

def e0 (i : Nat) (h : i < 20 := by decide) : L0 := ⟨i, h⟩

theorem svL0 {a b c : L0} (h : F 20 T0 a.v b.v = c.v) : a ⊔ b = c := TT.ext' h
theorem ivL0 {a b c : L0} (h : G 20 T0 a.v b.v = c.v) : a ⊓ b = c := TT.ext' h

theorem sd0 : OMA.S_mo_415486.Semidistributive L0 := sd_of hc0 (by decide +kernel)

theorem ch0a (c : LatticeCon L0) (h0 : c.r (e0 4) (e0 1)) :
    c.r (e0 5) (e0 2) :=
  have h1 : c.r (e0 15) (e0 7) := up c (e0 2) h0 (svL0 (by decide +kernel)) (svL0 (by decide +kernel))
  have h2 : c.r (e0 12) (e0 1) := dn c (e0 12) h1 (ivL0 (by decide +kernel)) (ivL0 (by decide +kernel))
  have h3 : c.r (e0 18) (e0 8) := up c (e0 3) h2 (svL0 (by decide +kernel)) (svL0 (by decide +kernel))
  have h4 : c.r (e0 11) (e0 3) := dn c (e0 11) h3 (ivL0 (by decide +kernel)) (ivL0 (by decide +kernel))
  have h5 : c.r (e0 16) (e0 9) := up c (e0 2) h4 (svL0 (by decide +kernel)) (svL0 (by decide +kernel))
  have h6 : c.r (e0 5) (e0 2) := dn c (e0 5) h5 (ivL0 (by decide +kernel)) (ivL0 (by decide +kernel))
  h6

theorem ch0b (c : LatticeCon L0) (h0 : c.r (e0 5) (e0 2)) :
    c.r (e0 4) (e0 1) :=
  have h1 : c.r (e0 13) (e0 9) := up c (e0 3) h0 (svL0 (by decide +kernel)) (svL0 (by decide +kernel))
  have h2 : c.r (e0 10) (e0 2) := dn c (e0 10) h1 (ivL0 (by decide +kernel)) (ivL0 (by decide +kernel))
  have h3 : c.r (e0 17) (e0 7) := up c (e0 1) h2 (svL0 (by decide +kernel)) (svL0 (by decide +kernel))
  have h4 : c.r (e0 4) (e0 1) := dn c (e0 4) h3 (ivL0 (by decide +kernel)) (ivL0 (by decide +kernel))
  h4

theorem notcu0 : ¬ OMA.S_mo_415486.CongruenceUniform L0 := by
  intro hcu
  have e := hcu.2 (e0 4) (e0 1) (e0 5) (e0 2) (lower_of hc0 _ _ (by decide +kernel))
    (lower_of hc0 _ _ (by decide +kernel)) trivial trivial (fun c => ⟨ch0a c, ch0b c⟩)
  exact absurd (congrArg TT.v e) (by decide)

theorem bot0 (x : L0) : e0 0 ⊔ x = x := by
  have h := allT (t := T0) (p := fun x => F 20 T0 0 x == x) (by decide +kernel) x
  simp only [beq_iff_eq] at h
  exact TT.ext' h

theorem sep0 : OMA.S_mo_415486.Separates (OMA.S_mo_415486.AboveSocle (L := L0)) := by
  intro j p k q hj _ hAj _ _
  have a1 := congrArg TT.v (hAj (e0 1) (e0 0) (lower_of hc0 _ _ (by decide +kernel)) bot0)
  have a2 := congrArg TT.v (hAj (e0 2) (e0 0) (lower_of hc0 _ _ (by decide +kernel)) bot0)
  have a3 := congrArg TT.v (hAj (e0 3) (e0 0) (lower_of hc0 _ _ (by decide +kernel)) bot0)
  have hj19 : j.v = 19 := by
    have h := allT (t := T0) (p := fun j => (F 20 T0 1 j != j) || (F 20 T0 2 j != j) ||
      (F 20 T0 3 j != j) || (j == 19)) (by decide +kernel) j
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact absurd a1 h
    · exact absurd a2 h
    · exact absurd a3 h
    · exact h
  have hjt : j = e0 19 := TT.ext' hj19
  subst hjt
  have b16 := congrArg TT.v (hj.2.2 (e0 16) (svL0 (by decide +kernel))
    (fun e => absurd (congrArg TT.v e) (by decide)))
  have b17 := congrArg TT.v (hj.2.2 (e0 17) (svL0 (by decide +kernel))
    (fun e => absurd (congrArg TT.v e) (by decide)))
  have hp : p.v = 19 := by
    have h := allT (t := T0) (p := fun p => (F 20 T0 16 p != p) || (F 20 T0 17 p != p) ||
      (p == 19)) (by decide +kernel) p
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact absurd b16 h
    · exact absurd b17 h
    · exact h
  exact absurd (TT.ext' hp) hj.2.1

/-! ## L1: L0 with a new bottom adjoined (21 elements) -/

def T1 : Nat := 22451643597279379314387561100858771786139970290656506852279174491052052236520362999706086892224085676985439094492261022212210591240289614845801627738255492570160216747660021229835386421252790119616346224378050724188953583957397824191330169057567015590392422508184251894204971595573181168755941597621854890223453808820116540367416129668345454799040140251010833397257542749910832082027187092127884411947198016031620562287024213203130497003712120219682529572398932393526255699429735982908000631798356649883732518898233817913489490292210559631587346939977417071840309925502201919312753598912472817617955474231000880814218928036090627422248175236465511008637318821602443584325269745189589408761466388926560372807887893880458638094462707642886789062424999997270628759650667649339006793425216023668546011705143666394202643954792229639230594334180949407479327188668648286162285936881667521770929808727043277457488496522036451475175963404580087320817194362959208987726087619042054608937253239365486161369695873186983665010133701561949906135450569390419773336931564036721292741540347493470982923432295861474593701770179799402994437191804094155598397184893928449624087117329193367848047669683950360586778047069900723901584933578534684913270368169565791706736210628271927033777777783667753655487500387580228118787660342697053885130350888992

theorem hc1 : latB 21 T1 = true := by decide +kernel

abbrev L1 : Type := TT 21 T1

instance iL1 : Lattice L1 := mkLat 21 T1 hc1

theorem fin1 : Finite L1 :=
  Finite.intro (n := 21) ⟨fun x => ⟨x.v, x.h⟩, fun i => ⟨i.val, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩

def e1 (i : Nat) (h : i < 21 := by decide) : L1 := ⟨i, h⟩

theorem svL1 {a b c : L1} (h : F 21 T1 a.v b.v = c.v) : a ⊔ b = c := TT.ext' h
theorem ivL1 {a b c : L1} (h : G 21 T1 a.v b.v = c.v) : a ⊓ b = c := TT.ext' h

theorem sd1 : OMA.S_mo_415486.Semidistributive L1 := sd_of hc1 (by decide +kernel)

theorem ch1a (c : LatticeCon L1) (h0 : c.r (e1 5) (e1 2)) :
    c.r (e1 6) (e1 3) :=
  have h1 : c.r (e1 16) (e1 8) := up c (e1 3) h0 (svL1 (by decide +kernel)) (svL1 (by decide +kernel))
  have h2 : c.r (e1 13) (e1 2) := dn c (e1 13) h1 (ivL1 (by decide +kernel)) (ivL1 (by decide +kernel))
  have h3 : c.r (e1 19) (e1 9) := up c (e1 4) h2 (svL1 (by decide +kernel)) (svL1 (by decide +kernel))
  have h4 : c.r (e1 12) (e1 4) := dn c (e1 12) h3 (ivL1 (by decide +kernel)) (ivL1 (by decide +kernel))
  have h5 : c.r (e1 17) (e1 10) := up c (e1 3) h4 (svL1 (by decide +kernel)) (svL1 (by decide +kernel))
  have h6 : c.r (e1 6) (e1 3) := dn c (e1 6) h5 (ivL1 (by decide +kernel)) (ivL1 (by decide +kernel))
  h6

theorem ch1b (c : LatticeCon L1) (h0 : c.r (e1 6) (e1 3)) :
    c.r (e1 5) (e1 2) :=
  have h1 : c.r (e1 14) (e1 10) := up c (e1 4) h0 (svL1 (by decide +kernel)) (svL1 (by decide +kernel))
  have h2 : c.r (e1 11) (e1 3) := dn c (e1 11) h1 (ivL1 (by decide +kernel)) (ivL1 (by decide +kernel))
  have h3 : c.r (e1 18) (e1 8) := up c (e1 2) h2 (svL1 (by decide +kernel)) (svL1 (by decide +kernel))
  have h4 : c.r (e1 5) (e1 2) := dn c (e1 5) h3 (ivL1 (by decide +kernel)) (ivL1 (by decide +kernel))
  h4

theorem above1 (j : L1) (hj : j.v ≠ 0) : OMA.S_mo_415486.AboveSocle j := by
  intro a b hab hb
  have hb0 : b.v = 0 := by
    have e := congrArg TT.v (hb (e1 0))
    have h := allT (t := T1) (p := fun b => (F 21 T1 b 0 != 0) || (b == 0)) (by decide +kernel) b
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd e h
    · exact h
  have ha1 : a.v = 1 := by
    have h := allT (t := T1) (p := fun a => (a == 0) || (a == 1) || (F 21 T1 1 a == a))
      (by decide +kernel) a
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact absurd (TT.ext' (hb0.trans h.symm)) hab.2.1
    · exact h
    · by_cases h1 : a.v = 1
      · exact h1
      · have e := congrArg TT.v (hab.2.2 (e1 1) (TT.ext' h)
          (fun e => h1 (congrArg TT.v e).symm))
        have e' : F 21 T1 1 b.v = b.v := e
        rw [hb0] at e'
        exact absurd e' (by decide +kernel)
  apply TT.ext'
  show F 21 T1 a.v j.v = j.v
  rw [ha1]
  have h := allT (t := T1) (p := fun j => (j == 0) || (F 21 T1 1 j == j)) (by decide +kernel) j
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h hj
  · exact h

theorem notint1 : ¬ OMA.S_mo_415486.Intermediate L1 := by
  intro hi
  have e := hi.2 (e1 5) (e1 2) (e1 6) (e1 3) (lower_of hc1 _ _ (by decide +kernel))
    (lower_of hc1 _ _ (by decide +kernel)) (above1 _ (by decide)) (above1 _ (by decide))
    (fun c => ⟨ch1a c, ch1b c⟩)
  exact absurd (congrArg TT.v e) (by decide)

end OMA.mo_415486_proof

theorem OMA.solution : type_of% @OMA.S_mo_415486.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ h
    exact ⟨h.1, fun j p k q hj hk _ _ hc => h.2 j p k q hj hk trivial trivial hc⟩
  · intro L _ _ h
    exact h.1
  · exact ⟨OMA.mo_415486_proof.L0, OMA.mo_415486_proof.iL0, OMA.mo_415486_proof.fin0,
      ⟨OMA.mo_415486_proof.sd0, OMA.mo_415486_proof.sep0⟩, OMA.mo_415486_proof.notcu0⟩
  · exact ⟨OMA.mo_415486_proof.L1, OMA.mo_415486_proof.iL1, OMA.mo_415486_proof.fin1,
      OMA.mo_415486_proof.sd1, OMA.mo_415486_proof.notint1⟩
