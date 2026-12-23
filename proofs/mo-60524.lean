import OMAStatements.S_mo_60524
import Mathlib

-- Problem: mo-60524
-- Upstream: https://mathoverflow.net/questions/60524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_60524
open OMA.S_mo_60524

variable {S L : Cat} {F : Functor S L} {Q : L.Obj} {Y Z : S.Obj}

theorem extS (s : Schemification F Q Y) {f g : S.Hom Y Z}
    (h : L.comp (F.map f) s.eta = L.comp (F.map g) s.eta) : f = g :=
  (s.uniq _ f h).trans (s.uniq _ g rfl).symm

theorem isoS (s : Schemification F Q Y) (t : Schemification F Q Z) :
    Nonempty (CatIso S Y Z) := by
  refine ⟨s.desc t.eta, t.desc s.eta, ?_, ?_⟩
  · apply extS t
    rw [F.map_comp, ← L.comp_assoc, t.fac, s.fac, F.map_id, L.id_comp]
  · apply extS s
    rw [F.map_comp, ← L.comp_assoc, s.fac, t.fac, F.map_id, L.id_comp]

abbrev chain {R : Cat} (G : Functor R S) (F : Functor S L) : Functor R L where
  obj X := F.obj (G.obj X)
  map f := F.map (G.map f)
  map_id X := by rw [G.map_id, F.map_id]
  map_comp g f := by rw [G.map_comp, F.map_comp]

def composeS {R : Cat} {G : Functor R S} {A : R.Obj}
    (s : Schemification F Q Y) (t : Schemification G Y A) :
    Schemification (chain G F) Q A where
  eta := L.comp (F.map t.eta) s.eta
  desc f := t.desc (s.desc f)
  fac f := by
    dsimp [chain]
    rw [L.comp_assoc, ← F.map_comp, t.fac, s.fac]
  uniq f g h := by
    dsimp [chain] at h
    rw [L.comp_assoc, ← F.map_comp] at h
    exact t.uniq _ _ (s.uniq _ _ h)

def fullS (ff : FullyFaithful F) (Y : S.Obj) : Schemification F (F.obj Y) Y where
  eta := L.id _
  desc f := ff.preimage f
  fac f := by rw [L.comp_id, ff.map_preimage]
  uniq f g h := by rw [L.comp_id] at h; rw [← h, ff.preimage_map]

def adjS {G : Functor L S} (a : Adjunction G F) (X : L.Obj) :
    Schemification F X (G.obj X) where
  eta := a.toRight (S.id _)
  desc f := a.toLeft f
  fac f := by rw [← a.nat_right, S.comp_id, a.right_inv]
  uniq f g h := by rw [← a.nat_right, S.comp_id] at h; rw [← h, a.left_inv]

def restrictS {R : Cat} {G : Functor R S} {A : R.Obj}
    (ff : FullyFaithful F) (s : Schemification (chain G F) (F.obj Y) A) :
    Schemification G Y A where
  eta := ff.preimage s.eta
  desc f := s.desc (F.map f)
  fac f := by
    have e := s.fac (F.map f)
    dsimp [chain] at e
    rw [← ff.preimage_map (S.comp _ _), F.map_comp, ff.map_preimage, e, ff.preimage_map]
  uniq f g h := by
    apply s.uniq
    dsimp [chain]
    rw [← h, F.map_comp, ff.map_preimage]

variable {D : Diagram S} {E : Diagram L} {c : Cocone E Q} {d : Cocone D Y}

theorem extC (a : IsColimit c) {X : L.Obj} {f g : L.Hom Q X}
    (h : ∀ i, L.comp f (c.leg i) = L.comp g (c.leg i)) : f = g := by
  let k : Cocone E X := ⟨fun i => L.comp g (c.leg i),
    fun e => by rw [← L.comp_assoc, c.comm e]⟩
  exact (a.uniq k f h).trans (a.uniq k g (fun _ => rfl)).symm

def liftC (F : Functor S L) (d : Cocone D Y) : Cocone (D.mapF F) (F.obj Y) :=
  ⟨fun i => F.map (d.leg i), fun e => by
    dsimp [Diagram.mapF]; rw [← F.map_comp, d.comm e]⟩

def backC (ff : FullyFaithful F)
    (c : Cocone (D.mapF F) Q) (s : Schemification F Q Y) : Cocone D Y where
  leg i := ff.preimage (L.comp s.eta (c.leg i))
  comm e := by
    have h := c.comm e
    dsimp [Diagram.mapF] at h
    erw [← ff.preimage_map (S.comp _ _), F.map_comp, ff.map_preimage, ← L.comp_assoc, h]

def backCol {c : Cocone (D.mapF F) Q} (ff : FullyFaithful F)
    (a : IsColimit c) (s : Schemification F Q Y) : IsColimit (backC ff c s) where
  desc k := s.desc (a.desc (liftC F k))
  fac k i := by
    dsimp [backC]
    erw [← ff.preimage_map (S.comp _ _), F.map_comp, ff.map_preimage,
      L.comp_assoc, s.fac, a.fac]
    exact ff.preimage_map _
  uniq k u h := by
    apply s.uniq
    apply a.uniq
    intro i
    have e := congrArg F.map (h i)
    dsimp [backC] at e
    erw [F.map_comp, ff.map_preimage, L.comp_assoc] at e
    exact e

theorem glue (cd : CoverSchemData F E D) (a : IsColimit c) (b : IsColimit d) :
    Nonempty (Schemification F Q Y) := by
  obtain ⟨I, U, X, m⟩ := E
  obtain ⟨J, V, W, n⟩ := D
  obtain ⟨hi, he, s, h⟩ := cd
  change J = I at hi
  subst J
  have eq : V = U := funext fun i => funext fun j => he i j
  subst V
  change ∀ {i j} (e : U i j), L.comp (F.map (n e)) (s i).eta =
    L.comp (s j).eta (m e) at h
  let k : Cocone (Diagram.mk I U X m) (F.obj Y) :=
    ⟨fun i => L.comp (F.map (d.leg i)) (s i).eta, fun {i j} e => by
      change L.comp (L.comp _ _) (m e) = _
      rw [← L.comp_assoc, ← h e, L.comp_assoc, ← F.map_comp]
      exact congrArg (fun w => L.comp (F.map w) (s i).eta) (d.comm e)⟩
  let l (Z : S.Obj) (f : L.Hom Q (F.obj Z)) : Cocone (Diagram.mk I U W n) Z :=
    ⟨fun i => (s i).desc (L.comp f (c.leg i)), fun {i j} e => by
      apply extS (s i)
      change L.comp (F.map (S.comp _ (n e))) _ = _
      rw [F.map_comp, ← L.comp_assoc, h e, L.comp_assoc, (s j).fac, (s i).fac,
        ← L.comp_assoc]
      exact congrArg (L.comp f) (c.comm e)⟩
  refine ⟨a.desc k, fun {Z} f => b.desc (l Z f), ?_, ?_⟩
  · intro Z f
    apply extC a
    intro i
    rw [← L.comp_assoc, a.fac]
    dsimp [k]
    rw [L.comp_assoc, ← F.map_comp, b.fac]
    exact (s i).fac _
  · intro Z f g hg
    apply b.uniq
    intro i
    apply (s i).uniq
    rw [F.map_comp, ← L.comp_assoc, ← hg, ← L.comp_assoc, a.fac]

def identityCover (ff : FullyFaithful F) (D : Diagram S) :
    CoverSchemData F (D.mapF F) D where
  hI := rfl
  hEdge _ _ := rfl
  sch i := fullS ff (D.obj i)
  nat e := by dsimp [fullS, Diagram.mapF]; rw [L.comp_id, L.id_comp]

theorem preserve {G : Functor L S} (a : Adjunction G F) {p : Cone D Y}
    (b : IsLimit p) : Nonempty (IsLimit (p.mapF F)) := by
  have inj {X : L.Obj} {W : S.Obj} : Function.Injective
      (a.toRight (X := X) (Y := W)) := fun u v h => by
    rw [← a.left_inv u, ← a.left_inv v, h]
  let k (X : L.Obj) (q : Cone (D.mapF F) X) : Cone D (G.obj X) :=
    ⟨fun i => a.toLeft (q.proj i), fun e => by
      apply inj
      erw [a.nat_right, a.right_inv, a.right_inv]
      exact q.comm e⟩
  refine ⟨fun {X} q => a.toRight (b.lift (k X q)), ?_, ?_⟩
  · intro X q i
    dsimp [Cone.mapF]
    erw [← a.nat_right, b.fac]
    exact a.right_inv _
  · intro X q u h
    suffices a.toLeft u = b.lift (k X q) by rw [← this, a.right_inv]
    apply b.uniq
    intro i
    apply inj
    dsimp [k]
    erw [a.nat_right, a.right_inv, a.right_inv]
    exact h i

theorem bad : ∃ cn : Cone pair46Diag ⟨1, by decide⟩,
    Nonempty (IsLimit cn) ∧ (IsLimit (cn.mapF divNo2Incl) → False) := by
  let p : Cone pair46Diag ⟨1, by decide⟩ :=
    ⟨fun i => ⟨one_dvd _⟩, fun e => PEmpty.elim e⟩
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro X q
    have h : X.val ∣ 2 := Nat.dvd_gcd (show X.val ∣ 4 from (q.proj true).down)
      (show X.val ∣ 6 from (q.proj false).down)
    exact ⟨dvd_refl _ |>.trans (show X.val ∣ 1 by
      rw [(Nat.dvd_prime Nat.prime_two).mp h |>.resolve_right X.property])⟩
  · intros; rfl
  · intros; rfl
  · intro b
    let q : Cone (pair46Diag.mapF divNo2Incl) (2 : Nat) :=
      ⟨fun i => by change Bool at i; cases i; exact ⟨show (2 : Nat) ∣ 6 by decide⟩; exact ⟨show (2 : Nat) ∣ 4 by decide⟩, fun e => PEmpty.elim e⟩
    exact (by decide : ¬ (2 : Nat) ∣ 1) (b.lift q).down

abbrev OIdeal := OMA.S_mo_60524.Ideal

theorem maximalPrime (A : CRing) (M : OIdeal A) (h : IsMaximal M) : IsPrime M := by
  let : Add A.R := ⟨A.add⟩
  let : Mul A.R := ⟨A.mul⟩
  let : Neg A.R := ⟨A.neg⟩
  let : Zero A.R := ⟨A.zero⟩
  let : One A.R := ⟨A.one⟩
  let : CommRing A.R := CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg
    A.mul_assoc A.mul_comm A.one_mul A.left_distrib
  refine ⟨h.1, ?_⟩
  intro x y hxy
  let J : OIdeal A := {
    mem := fun z => M.mem (z * y)
    mem_zero := by change M.mem (0 * y); rw [zero_mul]; exact M.mem_zero
    mem_add := by
      intro a b ha hb
      change M.mem ((a + b) * y)
      rw [add_mul]
      exact M.mem_add ha hb
    mem_mul := by
      intro r a ha
      change M.mem ((r * a) * y)
      rw [mul_assoc]
      exact M.mem_mul r ha }
  rcases h.2 J (fun z hz => by
    change M.mem (z * y); rw [mul_comm]; exact M.mem_mul y hz) with hy | hx
  · right
    change M.mem (1 * y) at hy
    rwa [one_mul] at hy
  · exact Or.inl (hx x hxy)

theorem cover (A : CRing) (fs : List A.R) (h : GeneratesUnit A fs)
    (M : OIdeal A) (hm : ¬ M.mem A.one) : ∃ f ∈ fs, ¬ M.mem f := by
  obtain ⟨cs, hlen, e⟩ := h
  by_contra! hall
  apply hm
  rw [← e]
  clear e hlen
  induction fs generalizing cs with
  | nil => cases cs <;> exact M.mem_zero
  | cons f fs ih =>
    cases cs with
    | nil => exact M.mem_zero
    | cons c cs =>
      exact M.mem_add (M.mem_mul c (hall f (by simp)))
        (ih cs (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem cancelPow (B : CRing) (v u : B.R) (hu : B.mul v u = B.one)
    (x y : B.R) (n : Nat) (h : B.mul x (B.pow v n) = B.mul y (B.pow v n)) : x = y := by
  have one (z : B.R) : B.mul z B.one = z := by rw [B.mul_comm, B.one_mul]
  induction n with
  | zero => simpa only [CRing.pow, one] using h
  | succ n ih =>
    apply ih
    have e := congrArg (fun w => B.mul w u) h
    simpa only [CRing.pow, B.mul_assoc, hu, one] using e

theorem intJac : IsJacobsonPrincipal cringInt := by
  intro f hf P _
  change ℤ at f
  by_cases hz : f = 0
  · subst f; exact P.mem_zero
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (f.natAbs + 1)
  let K := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hk : K.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hprime)).irreducible
  let M : OIdeal cringInt := {
    mem := fun x => (x : ℤ) ∈ K
    mem_zero := K.zero_mem
    mem_add := fun ha hb => K.add_mem ha hb
    mem_mul := fun r {_} ha => K.mul_mem_left r ha }
  have hm : IsMaximal M := by
    refine ⟨(Ideal.isMaximal_iff.mp hk).1, ?_⟩
    intro J hj
    by_cases h : J.mem cringInt.one
    · exact Or.inl h
    right
    intro x hx
    by_contra hn
    let T : Ideal ℤ := {
      carrier := {z | J.mem z}
      zero_mem' := J.mem_zero
      add_mem' := fun ha hb => J.mem_add ha hb
      smul_mem' := fun r _ ha => J.mem_mul r ha }
    exact h ((Ideal.isMaximal_iff.mp hk).2 T x (fun {z} => hj z) hn hx)
  have hd : (p : ℤ) ∣ f := Ideal.mem_span_singleton.mp (hf M hm)
  have hd' : p ∣ f.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact False.elim ((Nat.not_succ_le_self _) (hp.trans (Nat.le_of_dvd
    (Int.natAbs_pos.mpr hz) hd')))

abbrev T := ZLoc2Carrier

theorem nz (d : OddNat) : (d.val : ℚ) ≠ 0 := by
  have := d.property
  exact_mod_cast (show d.val ≠ 0 by omega)

def frac (p : ZLoc2Pair) : ℚ := (p.1 : ℚ) / p.2.val

theorem frac_eq (p q : ZLoc2Pair) : frac p = frac q ↔ ZLoc2Rel p q := by
  unfold frac ZLoc2Rel
  rw [div_eq_div_iff (nz _) (nz _)]
  norm_cast

def val : T → ℚ := Quot.lift frac (fun p q => (frac_eq p q).mpr)

theorem vinj : Function.Injective val := by
  intro x y
  refine Quot.inductionOn x fun p => Quot.inductionOn y fun q h => ?_
  exact Quot.sound ((frac_eq p q).mp h)

def mk (a : ℤ) (d : OddNat) : T := Quot.mk ZLoc2Rel (a, d)

theorem vm (a : ℤ) (d : OddNat) : val (mk a d) = (a : ℚ) / d.val := rfl
theorem vz : val zLoc2Zero = 0 := by change ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = _; norm_num
theorem vo : val zLoc2One = 1 := by change ((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = _; norm_num
theorem vt : val zLoc2Two = 2 := by change ((2 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = _; norm_num

def prodD (d e : OddNat) : OddNat :=
  ⟨d.val * e.val, by rw [Nat.mul_mod, d.property, e.property]⟩

theorem reprT (x : T) : ∃ (a : ℤ) (d : OddNat), x = mk a d :=
  Quot.inductionOn x fun p => ⟨p.1, p.2, rfl⟩

theorem plusT (x y : T) : ∃ z, val z = val x + val y := by
  obtain ⟨a,d,rfl⟩ := reprT x
  obtain ⟨b,e,rfl⟩ := reprT y
  refine ⟨mk (a * e.val + b * d.val) (prodD d e), ?_⟩
  rw [vm, vm, vm]
  simp only [prodD, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [div_add_div _ _ (nz d) (nz e), mul_comm (b : ℚ)]

theorem timesT (x y : T) : ∃ z, val z = val x * val y := by
  obtain ⟨a,d,rfl⟩ := reprT x
  obtain ⟨b,e,rfl⟩ := reprT y
  refine ⟨mk (a * b) (prodD d e), ?_⟩
  rw [vm, vm, vm]
  simp only [prodD, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem negT (x : T) : ∃ z, val z = -val x := by
  obtain ⟨a,d,rfl⟩ := reprT x
  exact ⟨mk (-a) d, by simp only [vm, Int.cast_neg, neg_div]⟩

noncomputable def plus (x y : T) := (plusT x y).choose
noncomputable def times (x y : T) := (timesT x y).choose
noncomputable def opp (x : T) := (negT x).choose
theorem vp (x y : T) : val (plus x y) = val x + val y := (plusT x y).choose_spec
theorem vx (x y : T) : val (times x y) = val x * val y := (timesT x y).choose_spec
theorem vn (x : T) : val (opp x) = -val x := (negT x).choose_spec

noncomputable abbrev localR : CRing where
  R := T
  zero := zLoc2Zero
  one := zLoc2One
  add := plus
  mul := times
  neg := opp
  add_assoc := by intros; apply vinj; simp only [vp, add_assoc]
  zero_add := by intros; apply vinj; simp only [vp, vz, zero_add]
  add_comm := by intros; apply vinj; simp only [vp, add_comm]
  add_left_neg := by intros; apply vinj; simp only [vp, vn, vz, neg_add_cancel]
  mul_assoc := by intros; apply vinj; simp only [vx, mul_assoc]
  one_mul := by intros; apply vinj; simp only [vx, vo, one_mul]
  mul_comm := by intros; apply vinj; simp only [vx, mul_comm]
  left_distrib := by intros; apply vinj; simp only [vx, vp, mul_add]

theorem invertT (x : T) : ∃ w, val w * (1 - 2 * val x) = 1 := by
  obtain ⟨a,d,rfl⟩ := reprT x
  let k : ℤ := d.val - 2 * a
  have odd : k.natAbs % 2 = 1 := by
    rw [Int.natAbs_emod_two]
    have := d.property
    unfold k
    omega
  let e : OddNat := ⟨k.natAbs, odd⟩
  have he := nz e
  have hd := nz d
  have hk : (k : ℚ) = d.val - 2 * (a : ℚ) := by simp [k]
  rcases Int.natAbs_eq k with h | h
  · refine ⟨mk d.val e, ?_⟩
    have hh : (k : ℚ) = e.val := by rw [← Int.cast_natCast, ← (show k = (e.val : ℤ) from h)]
    rw [vm, vm, Int.cast_natCast]
    field_simp
    linarith
  · refine ⟨mk (-(d.val : ℤ)) e, ?_⟩
    have hh : (k : ℚ) = -(e.val : ℚ) := by dsimp [e]; exact_mod_cast h
    rw [vm, vm, Int.cast_neg, Int.cast_natCast]
    field_simp
    linarith

theorem allMax (M : OIdeal localR) (hm : IsMaximal M) : M.mem zLoc2Two := by
  let J : OIdeal localR := {
    mem := fun x => ∃ a b : T, M.mem a ∧ val x = val a + 2 * val b
    mem_zero := ⟨zLoc2Zero, zLoc2Zero, M.mem_zero, by change val zLoc2Zero = _; simp [vz]⟩
    mem_add := by
      rintro x y ⟨a,b,ha,hx⟩ ⟨c,d,hc,hy⟩
      refine ⟨plus a c, plus b d, M.mem_add ha hc, ?_⟩
      change val (plus x y) = _
      rw [vp, hx, hy, vp, vp]
      ring
    mem_mul := by
      rintro r x ⟨a,b,ha,hx⟩
      refine ⟨times r a, times r b, M.mem_mul r ha, ?_⟩
      change val (times r x) = _
      rw [vx, hx, vx, vx]
      ring }
  have le : ∀ x, M.mem x → J.mem x :=
    fun x hx => ⟨x, zLoc2Zero, hx, by simp [vz]⟩
  rcases hm.2 J le with ⟨a,b,ha,h⟩ | h
  · obtain ⟨w, hw⟩ := invertT b
    change val zLoc2One = _ at h
    rw [vo] at h
    have e : times w a = zLoc2One := by
      apply vinj
      rw [vx, vo, show val a = 1 - 2 * val b by linarith, hw]
    exact False.elim (hm.1 (e ▸ (show M.mem (times w a) from M.mem_mul w ha) : M.mem zLoc2One))
  · exact h _ ⟨zLoc2Zero, zLoc2One, M.mem_zero, by norm_num [vz, vo, vt]⟩

theorem notJac : ¬ IsJacobsonPrincipal localR := by
  let P : OIdeal localR := {
    mem := fun x => val x = 0
    mem_zero := vz
    mem_add := fun {x y} hx hy => by
      change val (plus x y) = 0
      rw [vp, hx, hy, add_zero]
    mem_mul := fun r {x} hx => by
      change val (times r x) = 0
      rw [vx, hx, mul_zero] }
  have hp : IsPrime P := by
    refine ⟨show val zLoc2One ≠ 0 by rw [vo]; decide, ?_⟩
    intro x y h
    change val (times x y) = 0 at h
    rw [vx] at h
    exact mul_eq_zero.mp h
  intro j
  have h : val zLoc2Two = 0 := j zLoc2Two allMax P hp
  norm_num [vt] at h

end OMA.Aux_mo_60524

open OMA.S_mo_60524 OMA.Aux_mo_60524 in
theorem OMA.solution : type_of% @OMA.S_mo_60524.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨intJac, ?_⟩, ?_, bad, ?_⟩
  · intro S L F ff D Q c a Y
    constructor
    · rintro ⟨d, ⟨b⟩⟩
      exact glue (identityCover ff D) a b
    · rintro ⟨s⟩
      exact ⟨backC ff c s, ⟨backCol ff a s⟩⟩
  · intros; apply isoS <;> assumption
  · intro ctx Q Y s
    have t : Schemification (chain ctx.spec ctx.ι) Q (ctx.gamma.obj Q) :=
      adjS ctx.adj Q
    constructor
    · exact isoS t (composeS s (restrictS ctx.ι_ff
        (G := ctx.spec) (adjS ctx.adj (ctx.ι.obj Y))))
    · rintro A rfl
      exact isoS t (composeS s (fullS ctx.spec_ff A))
  · intro S L F E D cd Q c Y d a b
    exact glue cd a b
  · intro A fs h
    constructor <;> intro P hp <;>
      obtain ⟨f,hf,hn⟩ := cover A fs h P hp.1 <;> exact ⟨f,hf,hp,hn⟩
  · intro A h f
    constructor
    · rintro hn P ⟨hp,hf⟩
      exact hf (h f (fun M hm => Classical.byContradiction fun e => hn M ⟨hm,e⟩) P hp)
    · rintro hn M ⟨hm,hf⟩
      exact hn M ⟨maximalPrime A M hm,hf⟩
  · intro A B f g k u h hg hk hu x
    refine Quot.inductionOn x fun p => ?_
    apply cancelPow B _ u hu _ _ p.2
    rw [hg p, h, h, hk p]
  · exact ⟨localR, rfl, rfl, rfl, allMax, notJac⟩
  · intro C D L R a diag P cn b
    exact preserve a b
  · intro L a
    obtain ⟨p, ⟨b⟩, hn⟩ := bad
    exact (preserve a b).elim hn
