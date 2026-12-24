import OMAStatements.S_mo_495667
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Set

open OMA.S_mo_495667

namespace OMA.P_mo_495667

instance instCR (R : CRing) : CommRing R.Carrier :=
  @CommRing.ofMinimalAxioms R.Carrier ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.neg_add R.mul_assoc R.mul_comm R.one_mul R.left_distrib

def toRH {R T : CRing} (f : CRingHom R T) : R.Carrier →+* T.Carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem toRH_apply {R T : CRing} (f : CRingHom R T) (x : R.Carrier) : toRH f x = f.toFun x := rfl

theorem h_add {R T : CRing} (φ : CRingHom R T) (a b : R.Carrier) :
    φ.toFun (R.add a b) = T.add (φ.toFun a) (φ.toFun b) := φ.map_add a b
theorem h_mul {R T : CRing} (φ : CRingHom R T) (a b : R.Carrier) :
    φ.toFun (R.mul a b) = T.mul (φ.toFun a) (φ.toFun b) := φ.map_mul a b
theorem h_zero {R T : CRing} (φ : CRingHom R T) : φ.toFun R.zero = T.zero := φ.map_zero
theorem h_one {R T : CRing} (φ : CRingHom R T) : φ.toFun R.one = T.one := φ.map_one
theorem h_neg {R T : CRing} (φ : CRingHom R T) (a : R.Carrier) :
    φ.toFun (R.neg a) = T.neg (φ.toFun a) := (toRH φ).map_neg a
theorem h_sum {R T : CRing} (φ : CRingHom R T) : ∀ (n : Nat) (f : Fin n → R.Carrier),
    φ.toFun (ringSum R n f) = ringSum T n (fun k => φ.toFun (f k))
  | 0, _ => φ.map_zero
  | n + 1, f => by rw [ringSum, ringSum, φ.map_add, h_sum φ n]
theorem h_pow {R T : CRing} (φ : CRingHom R T) (x : R.Carrier) : ∀ n : Nat,
    φ.toFun (ringPow R x n) = ringPow T (φ.toFun x) n
  | 0 => φ.map_one
  | n + 1 => by rw [ringPow, ringPow, φ.map_mul, h_pow φ x n]
theorem h_ite {R T : CRing} (φ : CRingHom R T) (p : Prop) [Decidable p] (x : R.Carrier) :
    φ.toFun (if p then x else R.zero) = if p then φ.toFun x else T.zero := by
  split
  · rfl
  · exact φ.map_zero

def ofCR (X : Type) [CommRing X] : CRing where
  Carrier := X
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

def homTo {R : CRing} {Y : Type} [CommRing Y] (f : R.Carrier →+* Y) : CRingHom R (ofCR Y) where
  toFun := f
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

def homOf {X : Type} [CommRing X] {T : CRing} (f : X →+* T.Carrier) : CRingHom (ofCR X) T where
  toFun := f
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

def homCC {X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y) : CRingHom (ofCR X) (ofCR Y) where
  toFun := f
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-! finitely generated ideals -/

theorem fg_add {R : CRing} {L : List R.Carrier} {a b : R.Carrier} (ha : InFGIdeal R L a)
    (hb : InFGIdeal R L b) : InFGIdeal R L (R.add a b) := by
  induction ha with
  | zero => rw [R.zero_add]; exact hb
  | add_mul c g x hg _ ih => rw [R.add_assoc]; exact InFGIdeal.add_mul c g _ hg ih

theorem fg_mul {R : CRing} {L : List R.Carrier} (c : R.Carrier) {a : R.Carrier}
    (ha : InFGIdeal R L a) : InFGIdeal R L (R.mul c a) := by
  induction ha with
  | zero =>
    have : R.mul c R.zero = R.zero := mul_zero (M₀ := R.Carrier) c
    rw [this]; exact InFGIdeal.zero
  | add_mul c' g x hg _ ih =>
    rw [R.left_distrib, ← R.mul_assoc]; exact InFGIdeal.add_mul _ g _ hg ih

def fgIdeal (R : CRing) (L : List R.Carrier) : OMA.S_mo_495667.Ideal R where
  mem := InFGIdeal R L
  zero_mem := InFGIdeal.zero
  add_mem := fg_add
  mul_mem_left := fun c _ ha => fg_mul c ha

theorem fg_map {R T : CRing} (φ : CRingHom R T) (L : List R.Carrier) {x : R.Carrier}
    (hx : InFGIdeal R L x) : InFGIdeal T (L.map φ.toFun) (φ.toFun x) := by
  induction hx with
  | zero => rw [φ.map_zero]; exact InFGIdeal.zero
  | add_mul c g x hg _ ih =>
    rw [φ.map_add, φ.map_mul]; exact InFGIdeal.add_mul _ _ _ (List.mem_map_of_mem hg) ih

def toMI {R : CRing} (I : OMA.S_mo_495667.Ideal R) : _root_.Ideal R.Carrier where
  carrier := {x | I.mem x}
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' := fun c _ hx => I.mul_mem_left c hx

/-! Part 2: quotients -/

theorem part2 (R : CRing) (I : OMA.S_mo_495667.Ideal R) :
    ∃ (Q : CRing) (proj : CRingHom R Q),
      IsQuotRing R I Q proj ∧
      ∀ (T : CRing) (f : CRingHom R T),
        (∀ r : R.Carrier, I.mem r → f.toFun r = T.zero) →
        ∃ g : CRingHom Q T,
          (∀ r : R.Carrier, g.toFun (proj.toFun r) = f.toFun r) ∧
          ∀ g' : CRingHom Q T,
            (∀ r : R.Carrier, g'.toFun (proj.toFun r) = f.toFun r) →
            ∀ q : Q.Carrier, g'.toFun q = g.toFun q := by
  refine ⟨ofCR (R.Carrier ⧸ toMI I), homTo (Ideal.Quotient.mk (toMI I)),
    ⟨fun q => Ideal.Quotient.mk_surjective q, fun r => Ideal.Quotient.eq_zero_iff_mem⟩, ?_⟩
  intro T f hf
  refine ⟨homOf (Ideal.Quotient.lift (toMI I) (toRH f) (fun r hr => hf r hr)),
    fun r => Ideal.Quotient.lift_mk _ _ _, ?_⟩
  intro g' hg' q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := toMI I) q
  exact (hg' r).trans (Ideal.Quotient.lift_mk (toMI I) (toRH f) _).symm

/-! Part 3: colimits -/

abbrev Ix (J : DirectedPoset) : Type := J.Idx

instance ixPre (J : DirectedPoset) : Preorder (Ix J) where
  le := J.le
  le_refl := J.le_refl
  le_trans := fun _ _ _ => J.le_trans

instance ixDir (J : DirectedPoset) : IsDirected (Ix J) (· ≤ ·) :=
  ⟨fun a b => ⟨J.upper a b, J.le_upper_left a b, J.le_upper_right a b⟩⟩

instance ixNe (J : DirectedPoset) : Nonempty (Ix J) := ⟨J.base⟩

abbrev GG {J : DirectedPoset} (S : DirectedRingSys J) (i : Ix J) : Type := (S.ring i).Carrier

def FF {J : DirectedPoset} (S : DirectedRingSys J) (i j : Ix J) (h : i ≤ j) : GG S i →+* GG S j :=
  toRH (S.trans h)

instance ffDS {J : DirectedPoset} (S : DirectedRingSys J) :
    DirectedSystem (GG S) (fun i j h => FF S i j h) :=
  ⟨fun _ x => S.trans_id _ x, fun _ _ _ hij hjk x => S.trans_comp hij hjk x⟩

theorem part3 {J : DirectedPoset} (S : DirectedRingSys J) :
    ∃ (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A),
      IsColimitRing S A inMap ∧
      ∀ (T : CRing) (f : ∀ i : J.Idx, CRingHom (S.ring i) T),
        (∀ {i j : J.Idx} (h : J.le i j) (x : (S.ring i).Carrier),
          (f j).toFun ((S.trans h).toFun x) = (f i).toFun x) →
        ∃ g : CRingHom A T,
          (∀ (i : J.Idx) (x : (S.ring i).Carrier),
            g.toFun ((inMap i).toFun x) = (f i).toFun x) ∧
          ∀ g' : CRingHom A T,
            (∀ (i : J.Idx) (x : (S.ring i).Carrier),
              g'.toFun ((inMap i).toFun x) = (f i).toFun x) →
            ∀ a : A.Carrier, g'.toFun a = g.toFun a := by
  refine ⟨ofCR (Ring.DirectLimit (GG S) (fun i j h => FF S i j h)),
    fun i => homTo (R := S.ring i) (Ring.DirectLimit.of (GG S) (fun i j h => FF S i j h) i),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j h x
    exact Ring.DirectLimit.of_f (G := GG S) (f := fun i j h => FF S i j h) h x
  · intro a
    obtain ⟨i, x, hx⟩ := Ring.DirectLimit.exists_of (G := GG S) (f := fun i j h => FF S i j h) a
    exact ⟨i, x, hx⟩
  · intro i j x y hxy
    have hik : J.le i (J.upper i j) := J.le_upper_left i j
    have hjk : J.le j (J.upper i j) := J.le_upper_right i j
    have h0 : Ring.DirectLimit.of (GG S) (fun i j h => FF S i j h) (J.upper i j)
        (FF S i (J.upper i j) hik x - FF S j (J.upper i j) hjk y) = 0 := by
      rw [map_sub, Ring.DirectLimit.of_f, Ring.DirectLimit.of_f]
      exact sub_eq_zero.2 hxy
    obtain ⟨k', hkk', hz⟩ := Ring.DirectLimit.of.zero_exact h0
    rw [map_sub, sub_eq_zero] at hz
    refine ⟨k', J.le_trans hik hkk', J.le_trans hjk hkk', ?_⟩
    rw [← S.trans_comp hik hkk' x, ← S.trans_comp hjk hkk' y]
    exact hz
  · intro T f hf
    refine ⟨homOf (Ring.DirectLimit.lift (GG S) (fun i j h => FF S i j h) T.Carrier
      (fun i => toRH (f i)) (fun i j h x => hf h x)), fun i x => ?_, ?_⟩
    · exact Ring.DirectLimit.lift_of ..
    · intro g' hg' a
      obtain ⟨i, x, rfl⟩ := Ring.DirectLimit.exists_of (G := GG S) (f := fun i j h => FF S i j h) a
      exact (hg' i x).trans (Ring.DirectLimit.lift_of T.Carrier (fun i => toRH (f i))
        (fun i j h x => hf h x) i x).symm

/-! eventually -/

abbrev Ev (J : DirectedPoset) (P : J.Idx → Prop) : Prop := ∃ k, ∀ k', J.le k k' → P k'

theorem ev_and {J : DirectedPoset} {P Q : J.Idx → Prop} : Ev J P → Ev J Q → Ev J (fun k => P k ∧ Q k)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨J.upper a b, fun k hk =>
      ⟨ha k (J.le_trans (J.le_upper_left a b) hk), hb k (J.le_trans (J.le_upper_right a b) hk)⟩⟩

theorem ev_mono {J : DirectedPoset} {P Q : J.Idx → Prop} (h : ∀ k, P k → Q k) : Ev J P → Ev J Q
  | ⟨a, ha⟩ => ⟨a, fun k hk => h k (ha k hk)⟩

theorem ev_fin {J : DirectedPoset} : ∀ (n : Nat) (P : Fin n → J.Idx → Prop),
    (∀ a, Ev J (P a)) → Ev J (fun k => ∀ a, P a k)
  | 0, _, _ => ⟨J.base, fun _ _ a => a.elim0⟩
  | n + 1, P, hP => by
    have h1 := ev_fin n (fun a => P a.castSucc) (fun a => hP _)
    have h2 := ev_and h1 (hP (Fin.last n))
    refine ev_mono ?_ h2
    intro k hk a
    induction a using Fin.lastCases with
    | last => exact hk.2
    | cast a => exact hk.1 a

theorem ev_of {J : DirectedPoset} {P : J.Idx → Prop} (hmono : ∀ k k', J.le k k' → P k → P k') :
    (∃ k, P k) → Ev J P
  | ⟨k, hk⟩ => ⟨k, fun k' h => hmono k k' h hk⟩

theorem ev_get {J : DirectedPoset} {P : J.Idx → Prop} : Ev J P → ∃ k, P k
  | ⟨k, h⟩ => ⟨k, h k (J.le_refl k)⟩

theorem ev_lift {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcol : IsColimitRing S A inMap) (a : A.Carrier) :
    Ev J (fun k => ∃ x, (inMap k).toFun x = a) := by
  obtain ⟨i, x, hx⟩ := hcol.surj a
  exact ⟨i, fun k hk => ⟨(S.trans hk).toFun x, (hcol.compat hk x).trans hx⟩⟩

theorem tr_tr {J : DirectedPoset} (S : DirectedRingSys J) {i j k : J.Idx} (hij : J.le i j)
    (hjk : J.le j k) (hik : J.le i k) (x : (S.ring i).Carrier) :
    (S.trans hjk).toFun ((S.trans hij).toFun x) = (S.trans hik).toFun x := S.trans_comp hij hjk x

theorem map_tr {J : DirectedPoset} (S : DirectedRingSys J) {i0 k k' : J.Idx}
    (L : List (S.ring i0).Carrier) (h0 : J.le i0 k) (hk : J.le k k') (h0' : J.le i0 k') :
    (L.map (S.trans h0).toFun).map (S.trans hk).toFun = L.map (S.trans h0').toFun := by
  rw [List.map_map]; congr 1; funext x; exact S.trans_comp h0 hk x

abbrev Mem {J : DirectedPoset} (S : DirectedRingSys J) {i0 : J.Idx} (L : List (S.ring i0).Carrier)
    {j : J.Idx} (y : (S.ring j).Carrier) (k : J.Idx) : Prop :=
  ∃ (h0 : J.le i0 k) (hj : J.le j k),
    InFGIdeal (S.ring k) (L.map (S.trans h0).toFun) ((S.trans hj).toFun y)

theorem mem_mono {J : DirectedPoset} (S : DirectedRingSys J) {i0 : J.Idx} (L : List (S.ring i0).Carrier)
    {j : J.Idx} (y : (S.ring j).Carrier) {k k' : J.Idx} (hk : J.le k k') :
    Mem S L y k → Mem S L y k'
  | ⟨h0, hj, hm⟩ => ⟨J.le_trans h0 hk, J.le_trans hj hk, by
      have := fg_map (S.trans hk) _ hm
      rwa [map_tr S L h0 hk (J.le_trans h0 hk), tr_tr S hj hk (J.le_trans hj hk)] at this⟩

theorem fg_lift_ex {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcol : IsColimitRing S A inMap) {i0 : J.Idx}
    (L : List (S.ring i0).Carrier) {G : List A.Carrier} (hG : L.map (inMap i0).toFun = G)
    {a : A.Carrier} (ha : InFGIdeal A G a) :
    ∀ (j : J.Idx) (y : (S.ring j).Carrier), (inMap j).toFun y = a → ∃ k, Mem S L y k := by
  subst hG
  induction ha with
  | zero =>
    intro j y hy
    obtain ⟨k, hjk, hjk', he⟩ := hcol.ker_eq y (S.ring j).zero (hy.trans (inMap j).map_zero.symm)
    refine ⟨J.upper k i0, J.le_upper_right k i0, J.le_trans hjk (J.le_upper_left k i0), ?_⟩
    rw [← tr_tr S hjk (J.le_upper_left k i0), he, (S.trans hjk').map_zero, (S.trans _).map_zero]
    exact InFGIdeal.zero
  | add_mul c g x hg _ ih =>
    intro j y hy
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    obtain ⟨jc, yc, hyc⟩ := hcol.surj c
    obtain ⟨jx, yx, hyx⟩ := hcol.surj x
    obtain ⟨k1, h01, hx1, hm⟩ := ih jx yx hyx
    have hjK : J.le j (J.upper (J.upper j jc) k1) :=
      J.le_trans (J.le_upper_left j jc) (J.le_upper_left _ k1)
    have hcK : J.le jc (J.upper (J.upper j jc) k1) :=
      J.le_trans (J.le_upper_right j jc) (J.le_upper_left _ k1)
    have h1K : J.le k1 (J.upper (J.upper j jc) k1) := J.le_upper_right _ k1
    have h0K : J.le i0 (J.upper (J.upper j jc) k1) := J.le_trans h01 h1K
    have hxK : J.le jx (J.upper (J.upper j jc) k1) := J.le_trans hx1 h1K
    obtain ⟨k2, hK2, hK2', he⟩ := hcol.ker_eq ((S.trans hjK).toFun y)
      ((S.ring _).add ((S.ring _).mul ((S.trans hcK).toFun yc) ((S.trans h0K).toFun g0))
        ((S.trans hxK).toFun yx))
      (by rw [hcol.compat hjK y, hy, h_add, h_mul, hcol.compat hcK yc, hcol.compat h0K g0,
            hcol.compat hxK yx, hyc, hyx])
    obtain ⟨h02, hx2, hm2⟩ := mem_mono S L yx (J.le_trans h1K hK2) ⟨h01, hx1, hm⟩
    refine ⟨k2, h02, J.le_trans hjK hK2, ?_⟩
    rw [← tr_tr S hjK hK2, he, h_add, h_mul, tr_tr S hcK hK2' (J.le_trans hcK hK2'),
      tr_tr S h0K hK2' (J.le_trans h0K hK2'), tr_tr S hxK hK2' (J.le_trans hxK hK2')]
    exact InFGIdeal.add_mul _ _ _ (List.mem_map_of_mem hg0) hm2

theorem list_lift {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcol : IsColimitRing S A inMap) :
    ∀ gens : List A.Carrier, ∃ (i0 : J.Idx) (L : List (S.ring i0).Carrier),
      L.map (inMap i0).toFun = gens
  | [] => ⟨J.base, [], rfl⟩
  | a :: gens => by
    obtain ⟨i, L, hL⟩ := list_lift hcol gens
    obtain ⟨j, x, hx⟩ := hcol.surj a
    refine ⟨J.upper i j, (S.trans (J.le_upper_right i j)).toFun x ::
      L.map (S.trans (J.le_upper_left i j)).toFun, ?_⟩
    rw [List.map_cons, List.map_map, hcol.compat, hx]
    congr 1
    rw [← hL]; congr 1; funext y; exact hcol.compat _ y

/-! Part 4: quotient systems -/

def qI {J : DirectedPoset} (S : DirectedRingSys J) {i0 : J.Idx} (L : List (S.ring i0).Carrier)
    {i1 : J.Idx} (h01 : J.le i0 i1) (t : (tailPoset J i1).Idx) : _root_.Ideal (S.ring t.val).Carrier :=
  toMI (fgIdeal (S.ring t.val) (L.map (S.trans (J.le_trans h01 t.property)).toFun))

theorem qI_mono {J : DirectedPoset} (S : DirectedRingSys J) {i0 : J.Idx} (L : List (S.ring i0).Carrier)
    {i1 : J.Idx} (h01 : J.le i0 i1) {t t' : (tailPoset J i1).Idx} (h : J.le t.val t'.val)
    (x : (S.ring t.val).Carrier) (hx : x ∈ qI S L h01 t) :
    (S.trans h).toFun x ∈ qI S L h01 t' := by
  have := fg_map (S.trans h) _ hx
  rw [map_tr S L (J.le_trans h01 t.property) h (J.le_trans h01 t'.property)] at this
  exact this

def qSys {J : DirectedPoset} (S : DirectedRingSys J) {i0 : J.Idx} (L : List (S.ring i0).Carrier)
    {i1 : J.Idx} (h01 : J.le i0 i1) : DirectedRingSys (tailPoset J i1) where
  ring t := ofCR ((S.ring t.val).Carrier ⧸ qI S L h01 t)
  trans {t t'} h := homCC (Ideal.Quotient.lift (qI S L h01 t)
    ((Ideal.Quotient.mk (qI S L h01 t')).comp (toRH (S.trans h)))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (qI_mono S L h01 h a ha)))
  trans_id t x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := qI S L h01 t) x
    exact congrArg (Ideal.Quotient.mk _) (S.trans_id _ r)
  trans_comp {t t' t''} h h' x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := qI S L h01 t) x
    exact congrArg (Ideal.Quotient.mk _) (S.trans_comp h h' r)

theorem quot_sys {J : DirectedPoset} (S : DirectedRingSys J) (A : CRing)
    (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (gens : List A.Carrier) (I : OMA.S_mo_495667.Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hcol : IsColimitRing S A inMap) (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hQ : IsQuotRing A I Q proj)
    {i0 : J.Idx} (L : List (S.ring i0).Carrier) (hL : L.map (inMap i0).toFun = gens)
    (i1 : J.Idx) (h01 : J.le i0 i1) :
    ∃ (QS : DirectedRingSys (tailPoset J i1))
      (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
      (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
      (∀ (t : (tailPoset J i1).Idx) (Ii : OMA.S_mo_495667.Ideal (S.ring t.val)),
        (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val)
          (L.map (S.trans (J.le_trans h01 t.property)).toFun) x) →
        IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
      (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
        (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
      IsColimitRing QS Q qIn := by
  have hvan : ∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier), x ∈ qI S L h01 t →
      (toRH proj).comp (toRH (inMap t.val)) x = 0 := by
    intro t x hx
    have h1 := fg_map (inMap t.val) _ hx
    rw [List.map_map, show (inMap t.val).toFun ∘ (S.trans (J.le_trans h01 t.property)).toFun =
      (inMap i0).toFun from funext (hcol.compat _), hL, ← hI] at h1
    exact (hQ.ker_iff _).2 h1
  refine ⟨qSys S L h01, fun t => homTo (Ideal.Quotient.mk (qI S L h01 t)),
    fun t => homOf (Ideal.Quotient.lift (qI S L h01 t) ((toRH proj).comp (toRH (inMap t.val)))
      (hvan t)), ?_, ?_, ?_⟩
  · intro t Ii hIi
    exact ⟨fun q => Ideal.Quotient.mk_surjective q,
      fun r => Ideal.Quotient.eq_zero_iff_mem.trans (hIi r).symm⟩
  · intro t x
    exact Ideal.Quotient.lift_mk _ _ _
  · refine ⟨?_, ?_, ?_⟩
    · intro t t' h x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := qI S L h01 t) x
      exact congrArg proj.toFun (hcol.compat h r)
    · intro q
      obtain ⟨a, rfl⟩ := hQ.surj q
      obtain ⟨i, x, rfl⟩ := hcol.surj a
      refine ⟨⟨J.upper i1 i, J.le_upper_left i1 i⟩,
        Ideal.Quotient.mk _ ((S.trans (J.le_upper_right i1 i)).toFun x), ?_⟩
      exact congrArg proj.toFun (hcol.compat _ x)
    · intro t t' x y hxy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := qI S L h01 t) x
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective (I := qI S L h01 t') y
      have hxy' : proj.toFun ((inMap t.val).toFun r) = proj.toFun ((inMap t'.val).toFun r') := by
        have e1 := Ideal.Quotient.lift_mk (qI S L h01 t) ((toRH proj).comp (toRH (inMap t.val)))
          (hvan t) (a := r)
        have e2 := Ideal.Quotient.lift_mk (qI S L h01 t') ((toRH proj).comp (toRH (inMap t'.val)))
          (hvan t') (a := r')
        exact e1.symm.trans (hxy.trans e2)
      have hK1 : J.le t.val (J.upper t.val t'.val) := J.le_upper_left _ _
      have hK2 : J.le t'.val (J.upper t.val t'.val) := J.le_upper_right _ _
      have hzA : (inMap (J.upper t.val t'.val)).toFun
          ((S.trans hK1).toFun r - (S.trans hK2).toFun r') =
          (inMap t.val).toFun r - (inMap t'.val).toFun r' := by
        have := (toRH (inMap (J.upper t.val t'.val))).map_sub ((S.trans hK1).toFun r)
          ((S.trans hK2).toFun r')
        simp only [toRH_apply] at this
        rw [this, hcol.compat, hcol.compat]
      have hpz : proj.toFun ((inMap (J.upper t.val t'.val)).toFun
          ((S.trans hK1).toFun r - (S.trans hK2).toFun r')) = Q.zero := by
        rw [hzA]
        have := (toRH proj).map_sub ((inMap t.val).toFun r) ((inMap t'.val).toFun r')
        simp only [toRH_apply] at this
        rw [this, hxy', sub_self]
        rfl
      have hmA := (hI _).1 ((hQ.ker_iff _).1 hpz)
      obtain ⟨k, h0k, hKk, hm⟩ := fg_lift_ex hcol L hL hmA _ _ rfl
      refine ⟨⟨k, J.le_trans (J.le_trans t.property hK1) hKk⟩, J.le_trans hK1 hKk,
        J.le_trans hK2 hKk, ?_⟩
      have e : (S.trans hKk).toFun ((S.trans hK1).toFun r - (S.trans hK2).toFun r') =
          (S.trans (J.le_trans hK1 hKk)).toFun r - (S.trans (J.le_trans hK2 hKk)).toFun r' := by
        have := (toRH (S.trans hKk)).map_sub ((S.trans hK1).toFun r) ((S.trans hK2).toFun r')
        simp only [toRH_apply] at this
        rw [this, tr_tr, tr_tr]
      rw [e] at hm
      exact (Ideal.Quotient.eq (I := qI S L h01 ⟨k, J.le_trans (J.le_trans t.property hK1) hKk⟩)).2 hm

/-! Part 5 -/

theorem part5 {J : DirectedPoset} (S : DirectedRingSys J) (A : CRing)
    (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (m : Nat) (DS : CompatDerivSys S A inMap m)
    (gens : List A.Carrier) (I : OMA.S_mo_495667.Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hcol : IsColimitRing S A inMap) (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hQ : IsQuotRing A I Q proj) (hZ : ZariskiJacobianSmooth A m DS.derivLim gens) :
    ∃ (i1 : J.Idx) (gens1 : List (S.ring i1).Carrier),
      gens1.map (inMap i1).toFun = gens ∧
      (∀ (i : J.Idx) (h : J.le i1 i),
        ZariskiJacobianSmooth (S.ring i) m (DS.derivAt i) (gens1.map (S.trans h).toFun)) ∧
      ∃ (QS : DirectedRingSys (tailPoset J i1))
        (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
        (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
        (∀ (t : (tailPoset J i1).Idx) (Ii : OMA.S_mo_495667.Ideal (S.ring t.val)),
          (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val) (gens1.map (S.trans t.property).toFun) x) →
          IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
        (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
          (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
        IsColimitRing QS Q qIn := by
  obtain ⟨s, hc, u, N, M, hcov, hjac⟩ := hZ
  obtain ⟨i0, L0, hL0⟩ := list_lift hcol gens
  have E1 : Ev J (fun k => J.le i0 k) := ⟨i0, fun _ hh => hh⟩
  have E2 : Ev J (fun k => ∀ α : Fin s, ∃ x, (inMap k).toFun x = hc α) :=
    ev_fin s _ (fun α => ev_lift hcol (hc α))
  have E3 : Ev J (fun k => ∀ α : Fin s, ∃ x, (inMap k).toFun x = u α) :=
    ev_fin s _ (fun α => ev_lift hcol (u α))
  have E4 : Ev J (fun k => ∀ (α : Fin s) (b : Fin m) (c : Fin gens.length),
      ∃ x, (inMap k).toFun x = M α b c) :=
    ev_fin s _ (fun α => ev_fin m _ (fun b => ev_fin _ _ (fun c => ev_lift hcol (M α b c))))
  obtain ⟨k0, hi0, H2, H3, H4⟩ := ev_get (ev_and E1 (ev_and E2 (ev_and E3 E4)))
  choose hc' hhc' using H2
  choose u' hu' using H3
  choose M' hM' using H4
  have hL' : (L0.map (S.trans hi0).toFun).map (inMap k0).toFun = gens := by
    rw [List.map_map, ← hL0]; congr 1; funext y; exact hcol.compat hi0 y
  obtain ⟨L, hL⟩ : ∃ L : List (S.ring k0).Carrier, L.map (inMap k0).toFun = gens := ⟨_, hL'⟩
  subst hL
  have hlen : (L.map (inMap k0).toFun).length = L.length := by simp
  set E0 : (S.ring k0).Carrier := (S.ring k0).add
    (ringSum (S.ring k0) s (fun α => (S.ring k0).mul (u' α) (hc' α)))
    ((S.ring k0).neg (S.ring k0).one) with hE0
  have hE0A : (inMap k0).toFun E0 =
      A.add (ringSum A s (fun α => A.mul (u α) (hc α))) (A.neg A.one) := by
    simp only [hE0, h_add, h_sum, h_mul, h_neg, h_one, hhc', hu']
  have m0 := fg_lift_ex hcol L rfl hcov k0 E0 hE0A
  let E' : Fin s → Fin (L.map (inMap k0).toFun).length → Fin (L.map (inMap k0).toFun).length →
      (S.ring k0).Carrier := fun α a c =>
    (S.ring k0).add (ringSum (S.ring k0) m (fun b => (S.ring k0).mul
      ((DS.derivAt k0 b).toFun (L.get (Fin.cast hlen a))) (M' α b c)))
      ((S.ring k0).neg (if a.val = c.val then ringPow (S.ring k0) (hc' α) (N α)
        else (S.ring k0).zero))
  have hEA : ∀ α a c, (inMap k0).toFun (E' α a c) =
      A.add (ringSum A m (fun b => A.mul ((DS.derivLim b).toFun
        ((L.map (inMap k0).toFun).get a)) (M α b c)))
        (A.neg (if a.val = c.val then ringPow A (hc α) (N α) else A.zero)) := by
    intro α a c
    simp only [E', h_add, h_sum, h_mul, h_neg, h_ite, h_pow, ← DS.comm_in, hhc', hM',
      List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  have EvE0 : Ev J (Mem S L E0) := ev_of (fun k k' hk hm => mem_mono S L E0 hk hm) m0
  have EvE' : Ev J (fun k => ∀ α a c, Mem S L (E' α a c) k) :=
    ev_fin s _ (fun α => ev_fin _ _ (fun a => ev_fin _ _ (fun c =>
      ev_of (fun k k' hk hm => mem_mono S L _ hk hm)
        (fg_lift_ex hcol L rfl (hjac α a c) k0 _ (hEA α a c)))))
  have EvP : Ev J (fun k => ∃ hk : J.le k0 k,
      ZariskiJacobianSmooth (S.ring k) m (DS.derivAt k) (L.map (S.trans hk).toFun)) := by
    refine ev_mono ?_ (ev_and EvE0 EvE')
    rintro k ⟨⟨h0, hj, hm0⟩, hm'⟩
    have hcl : (L.map (S.trans h0).toFun).length = (L.map (inMap k0).toFun).length := by simp
    refine ⟨h0, ?_⟩
    unfold ZariskiJacobianSmooth
    refine ⟨s, fun α => (S.trans h0).toFun (hc' α), fun α => (S.trans h0).toFun (u' α), N,
      fun α b c => (S.trans h0).toFun (M' α b (Fin.cast hcl c)), ?_, ?_⟩
    · simp only [hE0, h_add, h_sum, h_mul, h_neg, h_one] at hm0
      exact hm0
    · intro α a c
      obtain ⟨h0', hj', hm⟩ := hm' α (Fin.cast hcl a) (Fin.cast hcl c)
      simp only [E', h_add, h_sum, h_mul, h_neg, h_ite, h_pow, ← DS.comm_trans,
        List.get_eq_getElem, List.getElem_map, Fin.val_cast] at hm ⊢
      exact hm
  obtain ⟨K, hK⟩ := EvP
  obtain ⟨hk0K, -⟩ := hK K (J.le_refl K)
  have hG1 : (L.map (S.trans hk0K).toFun).map (inMap K).toFun = L.map (inMap k0).toFun := by
    rw [List.map_map]; congr 1; funext y; exact hcol.compat hk0K y
  refine ⟨K, L.map (S.trans hk0K).toFun, hG1, ?_, ?_⟩
  · intro i hKi
    obtain ⟨hk, hz⟩ := hK i hKi
    rw [map_tr S L hk0K hKi hk]
    exact hz
  · exact quot_sys S A inMap _ I Q proj hcol hI hQ _ hG1 K (J.le_refl K)

/-! Part 6 -/

def boolR : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := fun a b => a && b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  neg_add := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  one_mul := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

def boolId : CRingHom boolR boolR where
  toFun := id
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def boolD : RingDeriv boolR where
  toFun := fun _ => false
  map_add := fun _ _ => rfl
  leibniz := fun a b => by cases a <;> cases b <;> rfl

def boolSys : DirectedRingSys natDirectedPoset where
  ring := fun _ => boolR
  trans := fun _ => boolId
  trans_id := fun _ _ => rfl
  trans_comp := fun _ _ _ => rfl

theorem part6 : ∃ (S : DirectedRingSys natDirectedPoset)
       (A : CRing) (inMap : ∀ i : Nat, CRingHom (S.ring i) A)
       (DS : CompatDerivSys S A inMap 1)
       (g : A.Carrier),
      IsColimitRing S A inMap ∧
      g ≠ A.zero ∧
      ZariskiJacobianSmooth A 1 DS.derivLim [g] := by
  refine ⟨boolSys, boolR, fun _ => boolId,
    { derivAt := fun _ _ => boolD, derivLim := fun _ => boolD,
      comm_trans := fun _ _ _ => rfl, comm_in := fun _ _ _ => rfl }, true,
    ⟨fun _ _ => rfl, fun a => ⟨(0 : Nat), a, rfl⟩,
      fun {i j} x y h => ⟨Nat.add i j, Nat.le_add_right i j, Nat.le_add_left j i, h⟩⟩,
    fun h => Bool.noConfusion h, ?_⟩
  unfold ZariskiJacobianSmooth
  refine ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_,
    fun a => a.elim0⟩
  show InFGIdeal boolR [true] true
  exact InFGIdeal.add_mul (R := boolR) (gens := [true]) true true boolR.zero
    (List.mem_singleton_self true) InFGIdeal.zero

end OMA.P_mo_495667

open OMA.P_mo_495667

theorem OMA.solution : type_of% @OMA.S_mo_495667.main := by
  refine ⟨⟨fun R gens => ⟨fgIdeal R gens, fun x => Iff.rfl⟩, part2, fun S => part3 S⟩, ?_, ?_, part6⟩
  · intro J S A inMap gens I Q proj hcol hI hQ
    obtain ⟨i0, L, hL⟩ := list_lift hcol gens
    exact ⟨i0, L, hL, fun i1 h01 => quot_sys S A inMap gens I Q proj hcol hI hQ L hL i1 h01⟩
  · intro J S A inMap m DS gens I Q proj hcol hI hQ hZ
    exact part5 S A inMap m DS gens I Q proj hcol hI hQ hZ
