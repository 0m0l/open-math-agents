import OMAStatements.S_mo_437949
/-!
# The middle-line and centroid properties of a neutral Tarski plane

Source: Taras Banakh, MathOverflow 437949. Proof for the registered statement
by yuka30240. The neutral foundations follow the constructions in
Schwabhäuser–Szmielew–Tarski, chapters 2–7, with original Lean proofs.
Geometric precedents: GeoCoq Ch03–Ch07 (neutral betweenness and Gupta's
isosceles midpoint). We prove ray connectivity using A9 on a bisector. For
ML we do not need general neutral midpoint existence (SST 8.22): a middle
line of an isosceles configuration transports bisection to arbitrary lengths.
For CE it follows immediately from its witnesses. After constructing the
midpoint loop, we prove its associativity by central translations and
injectivity of tripling. All arguments include the non-strict/degenerate cases.
-/
namespace OMA.Tarski437949
open OMA.S_mo_437949
universe u
-- Use abstract segment lengths only as equality classes for Cong. They have
-- no order, no scalar operations, and no Archimedean assumption.
private theorem segment_quotient {X : Type u} {B : X → X → X → Prop} {C : X → X → X → X → Prop} (T : IsTarskiPlane B C) :
    ∃ (L : Type u) (d : X → X → L), (∀ a b c e, C a b c e ↔ d a b = d c e) ∧
    (∀ a b, d a b = d b a) ∧ (∀ a b, d a a = d b b) ∧ (∀ t, ∃ a b, d a b = t) := by
  have re (a b : X) := T.cong_inner_trans b a a b a b (T.cong_pseudo_refl b a) (T.cong_pseudo_refl b a)
  have sy (a b c e : X) (h : C a b c e) := T.cong_inner_trans a b c e a b h (re a b)
  let s : Setoid (X × X) := ⟨fun p q => C p.1 p.2 q.1 q.2,
    ⟨fun p => re p.1 p.2, fun {_ _} h => sy _ _ _ _ h,
     fun {p q r} h k => T.cong_inner_trans q.1 q.2 p.1 p.2 r.1 r.2 (sy _ _ _ _ h) k⟩⟩
  refine ⟨Quotient s, fun a b => Quotient.mk s (a,b), fun a b c e => ⟨@Quotient.sound _ s (a,b) (c,e),@Quotient.exact _ s (a,b) (c,e)⟩,
    fun a b => @Quotient.sound _ s (a,b) (b,a) (T.cong_pseudo_refl a b), ?_,
    fun t => Quotient.inductionOn t (fun p => ⟨p.1,p.2,rfl⟩)⟩
  intro a b
  obtain ⟨v,_,hv⟩ := T.segment_construction a a b b
  obtain rfl := T.cong_identity _ _ _ hv
  exact @Quotient.sound _ s (a,a) (b,b) hv

section Metric
variable {X L : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop} {d : X → X → L}
variable (T : IsTarskiPlane B C) (D : ∀ a b c e, C a b c e ↔ d a b = d c e)
variable (rev : ∀ a b, d a b = d b a) (zero : ∀ a b, d a a = d b b)
include T D
private theorem nullseg {a b c : X} (h : d a b = d c c) : a = b := T.cong_identity _ _ _ ((D ..).2 h)
private theorem grow (a b c e : X) : ∃ x, B a b x ∧ d b x = d c e := by
  obtain ⟨x,h,k⟩ := T.segment_construction a b c e; exact ⟨x,h,(D ..).1 k⟩
private theorem five {a b c p A E F Q : X} (ne : a ≠ b) (h : B a b c) (k : B A E F)
    (ab : d a b = d A E) (bc : d b c = d E F) (ap : d a p = d A Q) (bp : d b p = d E Q) : d c p = d F Q :=
  (D ..).1 (T.five_segment _ _ _ _ _ _ _ _ ne h k ((D ..).2 ab) ((D ..).2 bc) ((D ..).2 ap) ((D ..).2 bp))
private theorem endbet (a b : X) : B a b b := by
  obtain ⟨x,h,k⟩ := grow T D a b b b
  rwa [← nullseg T D k] at h
private theorem back {a b c : X} (h : B a b c) : B c b a := by
  obtain ⟨x,hx,k⟩ := T.inner_pasch a b c b c h (endbet T D b c)
  rwa [← T.between_identity _ _ hx] at k
private theorem startbet (a b : X) : B a a b := back T D (endbet T D b a)
private theorem neGrow (a b : X) : ∃ x, B a b x ∧ b ≠ x := by
  obtain ⟨i,j,k,h,_,_⟩ := T.lower_dim
  obtain ⟨x,hx,kx⟩ := grow T D a b i j
  exact ⟨x,hx, fun e => h (by have ij : i = j := nullseg T D (by simpa only [e] using kx.symm); subst j; exact startbet T D _ _)⟩
include rev zero
private theorem glue {a b c A E F : X} (h : B a b c) (k : B A E F)
    (ab : d a b = d A E) (bc : d b c = d E F) : d a c = d A F := by
  by_cases ne : a = b
  · subst b; have := nullseg T D ab.symm; subst E; exact bc
  have v := five T D (p := a) (Q := A) ne h k ab bc (zero ..) (by grind)
  grind
private theorem enduniq {a b p q : X} (ne : a ≠ b) (h : B a b p) (k : B a b q)
    (le : d b p = d b q) : p = q := by
  apply nullseg T D (c := q)
  exact five T D ne h k rfl le rfl rfl
omit rev zero in
private theorem backwards {a b c e : X} (h : B a b c) (k : B a c e) : B b c e := by
  obtain ⟨x,hx,kx⟩ := T.inner_pasch c e a b c (back T D h) (back T D k)
  rwa [← T.between_identity _ _ kx] at hx
omit rev zero in
private theorem innerB {a b c e : X} (h : B a b e) (k : B b c e) : B a b c := by
  obtain ⟨x,hx,kx⟩ := T.inner_pasch a b e b c h k
  rw [← T.between_identity _ _ hx] at kx
  exact back T D kx
private theorem extendB {a b c e : X} (h : B a b c) (k : B b c e) (ne : b ≠ c) : B a c e := by
  obtain ⟨x,hx,kx⟩ := grow T D a c c e
  have eq := enduniq T D rev zero ne (backwards T D h hx) k kx
  rwa [eq] at hx
private theorem outerB {a b c e : X} (h : B a b c) (k : B b c e) (ne : b ≠ c) : B a b e :=
  back T D (extendB T D rev zero (back T D k) (back T D h) ne.symm)
private theorem through {a b c e : X} (h : B a b c) (k : B a c e) : B a b e := by
  by_cases ne : b = c
  · simpa only [ne] using k
  exact outerB T D rev zero h (backwards T D h k) ne
private theorem insideB {a b c e : X} (h : B a b e) (k : B b c e) : B a c e :=
  back T D (through T D rev zero (back T D k) (back T D h))
private theorem innerFive {a b c p A E F Q : X} (h : B a b c) (k : B A E F)
    (ac : d a c = d A F) (bc : d b c = d E F) (ap : d a p = d A Q) (cp : d c p = d F Q) : d b p = d E Q := by
  by_cases ne : a = c
  · subst c; obtain rfl := T.between_identity _ _ h
    have eq := nullseg T D ac.symm; subst F; obtain rfl := T.between_identity _ _ k; exact ap
  obtain ⟨x,hx,nx⟩ := neGrow T D a c
  obtain ⟨y,hy,ly⟩ := grow T D A F c x
  have xp := five T D ne hx hy ac ly.symm ap cp
  exact five T D nx.symm (back T D (backwards T D h hx)) (back T D (backwards T D k hy))
    (by grind) (by grind) xp cp
private theorem rigid_point {a b x y : X} (hx : B a x b) (ax : d a x = d a y) (bx : d b x = d b y) : x = y := by
  apply nullseg T D (c := x)
  exact (innerFive T D rev zero hx hx rfl rfl ax bx).symm
private theorem split_segment {a b c A F : X} (h : B a b c) (le : d a c = d A F) :
    ∃ E, B A E F ∧ d a b = d A E ∧ d b c = d E F := by
  obtain ⟨t,ht,nt⟩ := neGrow T D F A
  obtain ⟨v,hv,lv⟩ := grow T D t A a b
  obtain ⟨w,hw,lw⟩ := grow T D t v b c
  have hvw : B A v w := backwards T D hv hw
  have htw := through T D rev zero hv hw
  have law := glue T D rev zero hvw h lv lw
  have ef := enduniq T D rev zero nt.symm htw (back T D ht) (law.trans le)
  exact ⟨v, ef ▸ hvw,lv.symm, ef ▸ lw.symm⟩
private theorem congr_bet {a b c A E F : X} (h : B a b c) (ab : d a b = d A E) (bc : d b c = d E F) (ac : d a c = d A F) : B A E F := by
  obtain ⟨v,hv,lv,kv⟩ := split_segment T D rev zero h ac
  have : v = E := rigid_point T D rev zero hv (lv.symm.trans ab) (by grind)
  rwa [this] at hv

private theorem halfturn_iso {a b o A E : X} (ha : Mid B C a o A) (hb : Mid B C b o E) : d a b = d A E := by
  obtain ⟨ba,la⟩ := ha; obtain ⟨bb,lb⟩ := hb
  have da := (D ..).1 la; have db := (D ..).1 lb
  by_cases oa : o = a
  · subst a; have oo := nullseg T D (by exact da.symm); subst A; grind
  by_cases ob : o = b
  · subst b; have oo := nullseg T D (by exact db.symm); subst E; grind
  have oa' : o ≠ A := by rintro rfl; exact oa (nullseg T D da).symm
  have ob' : o ≠ E := by rintro rfl; exact ob (nullseg T D db).symm
  obtain ⟨u,ou,au⟩ := grow T D o a o b
  obtain ⟨U,oU,AU⟩ := grow T D o A o b
  obtain ⟨v,ov,bv⟩ := grow T D o b o a
  obtain ⟨V,oV,EV⟩ := grow T D o E o a
  have rau := glue T D rev zero ou oU (by grind) (by grind)
  have rbv := glue T D rev zero ov oV (by grind) (by grind)
  have rab := glue T D rev zero (back T D ou) ov (by grind) (by grind)
  have uu : B u o U := outerB T D rev zero (back T D (outerB T D rev zero (back T D ba) ou oa)) oU oa'
  have vv : B v o V := outerB T D rev zero (back T D (outerB T D rev zero (back T D bb) ov ob)) oV ob'
  have uo : u ≠ o := fun h => oa (T.between_identity _ _ (h ▸ ou))
  have diagon := five T D (p := V) (Q := u) uo uu (back T D vv) (by grind) (by grind) (by grind) (by grind)
  have av := innerFive T D rev zero (p := v) (Q := V) ou oU rau (by grind) rbv (by grind)
  have ab := innerFive T D rev zero (p := a) (Q := A) ov oV rbv (by grind) (by grind) (by grind)
  grind

private theorem revmid {a b c : X} (h : Mid B C a b c) : Mid B C c b a := by
  exact ⟨back T D h.1, (D ..).2 (by have := (D ..).1 h.2; grind)⟩
private theorem reflect_exists (a p : X) : ∃ q, Mid B C a p q := by
  obtain ⟨q,h,l⟩ := grow T D a p a p
  exact ⟨q,h,(D ..).2 l.symm⟩
private theorem reflect_unique {a p b c : X} (h : Mid B C a p b) (k : Mid B C a p c) : b = c := by
  have hb := (D ..).1 h.2; have hc := (D ..).1 k.2
  by_cases ap : a = p
  · subst a; have t := nullseg T D hb.symm; have s := nullseg T D hc.symm; exact t.symm.trans s
  exact enduniq T D rev zero ap h.1 k.1 (hb.symm.trans hc)
private theorem mid_unique {a b x y : X} (h : Mid B C a x b) (k : Mid B C a y b) : x = y := by
  obtain ⟨v,hv⟩ := reflect_exists T D rev zero y x
  have av := halfturn_iso T D rev zero h hv
  have bv := halfturn_iso T D rev zero (revmid T D rev zero h) hv
  have ky := (D ..).1 k.2
  have yv := rigid_point T D rev zero k.1 (by grind) (by grind) (y := v)
  exact (T.between_identity _ _ (yv ▸ hv.1)).symm
private theorem half_cong {a b x A E y : X} (h : Mid B C a x b) (k : Mid B C A y E) (le : d a b = d A E) : d a x = d A y := by
  obtain ⟨v,bv,lv,kv⟩ := split_segment T D rev zero h.1 le
  have hv : Mid B C A v E := ⟨bv, (D ..).2 (lv.symm.trans (((D ..).1 h.2).trans kv))⟩
  rwa [mid_unique T D rev zero hv k] at lv
end Metric

private theorem midpoint_calculus {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (ex : ∀ a b, ∃ x, Mid B C a x b) : ∃ m r : X → X → X,
    (∀ a x b, Mid B C a x b ↔ x = m a b) ∧
    (∀ a b, m a b = m b a) ∧ (∀ a, m a a = a) ∧
    (∀ a x b, m a x = b ↔ x = r b a) ∧
    (∀ o a b, r o (m a b) = m (r o a) (r o b)) ∧
    (∀ o a b, C (r o a) (r o b) a b) ∧
    (∀ a b c e, C a b c e → C a (m a b) c (m c e)) ∧
    (∀ a b x, C a x a (m a b) → C b x b (m a b) → x = m a b) := by
  classical
  obtain ⟨L,d,D,rev,zero,_⟩ := segment_quotient T
  choose m hm using ex
  have rex (o a : X) := reflect_exists T D rev zero a o
  choose r hr using rex
  have mu := @mid_unique X L B C d T D rev zero
  have isom (o a b : X) := halfturn_iso T D rev zero (hr o a) (hr o b)
  refine ⟨m,r,fun a x b => ⟨fun h => mu h (hm ..),fun h => h ▸ hm ..⟩,
    fun a b => mu (revmid T D rev zero (hm a b)) (hm b a),
    fun a => (T.between_identity _ _ (hm a a).1).symm, ?_, ?_,
    fun o a b => (D ..).2 (isom o a b).symm, fun a b c e h => (D ..).2 (half_cong T D rev zero (hm ..) (hm ..) ((D ..).1 h)), ?_⟩
  · intro a x b; constructor
    · intro h; exact reflect_unique T D rev zero (h ▸ hm a x) (hr b a)
    · rintro rfl; exact mu (hm ..) (hr ..)
  · intro o a b
    apply mu _ (hm ..)
    refine ⟨congr_bet T D rev zero (hm a b).1 (isom ..) (isom ..) (isom ..),(D ..).2 ?_⟩
    exact (isom o a (m a b)).symm.trans (((D ..).1 (hm a b).2).trans (isom o (m a b) b))
  · intro a b x ax bx
    exact (rigid_point T D rev zero (hm a b).1 ((D ..).1 ax).symm ((D ..).1 bx).symm).symm

section Lengths
variable {X L : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop} {d : X → X → L}
private theorem length_arithmetic (T : IsTarskiPlane B C) (D : ∀ a b c e, C a b c e ↔ d a b = d c e)
    (rev : ∀ a b, d a b = d b a) (zero : ∀ a b, d a a = d b b) (surj : ∀ t, ∃ a b, d a b = t)
    (conn : ∀ a b p q, a ≠ b → B a b p → B a b q → B b p q ∨ B b q p) :
    ∃ g : AddCancelCommMonoid L, letI := g; ∃ o : LinearOrder L, letI := o;
      IsOrderedCancelAddMonoid L ∧ (∀ a b, 0 ≤ d a b) ∧ (∀ a, d a a = 0) ∧
      (∀ a b c, B a b c → d a b + d b c = d a c) := by
  classical
  obtain ⟨i,j,k,ij,_,_⟩ := T.lower_dim
  have place (a b : X) (v : L) : ∃ c, B a b c ∧ d b c = v := by
    obtain ⟨q,t,rfl⟩ := surj v; exact grow T D _ _ _ _
  have span (u v : L) : ∃ a b c, B a b c ∧ d a b = u ∧ d b c = v := by
    obtain ⟨a,b,h⟩ := surj u; obtain ⟨c,hc,l⟩ := place a b v; exact ⟨a,b,c,hc,h,l⟩
  have span' := span
  choose A E F seg ab bc using span'
  letI : Zero L := ⟨d i i⟩
  letI : Add L := ⟨fun u v => d (A u v) (F u v)⟩
  have sum (a b c : X) (h : B a b c) : d a b + d b c = d a c :=
    glue T D rev zero (seg ..) h (ab ..) (bc ..)
  have zlen (a : X) : d a a = 0 := zero a i
  have comm (u v : L) : u + v = v + u := by
    obtain ⟨a,b,c,h,rfl,rfl⟩ := span u v
    have ha := sum _ _ _ h; have hb := sum _ _ _ (back T D h); grind
  have unit (u : L) : u + 0 = u := by
    obtain ⟨a,b,rfl⟩ := surj u; rw [← zlen b]; exact sum _ _ _ (endbet T D ..)
  have assoc (u v w : L) : u + v + w = u + (v + w) := by
    obtain ⟨a,b,c,h,rfl,rfl⟩ := span u v
    obtain ⟨e,k,rfl⟩ := place a c w
    rw [sum _ _ _ h, sum _ _ _ k, sum _ _ _ (backwards T D h k), sum _ _ _ (through T D rev zero h k)]
  have cancel (u v w : L) (eq : u + v = u + w) : v = w := by
    obtain ⟨a,b,rfl⟩ := surj u
    obtain ⟨c,h,rfl⟩ := place a b v; obtain ⟨e,k,rfl⟩ := place a b w
    rw [sum _ _ _ h, sum _ _ _ k] at eq
    exact innerFive T D rev zero (back T D h) (back T D k) (by grind) rfl (zero ..) eq
  letI g : AddCancelCommMonoid L := { add_assoc := assoc, add_zero := unit, zero_add := fun x => (comm ..).trans (unit x), nsmul := nsmulRec, add_comm := comm, add_left_cancel := fun x _ _ => cancel x _ _ }
  have conical (u v : L) (eq : u + v = 0) : u = 0 := by
    obtain ⟨a,b,c,h,rfl,rfl⟩ := span u v
    rw [sum _ _ _ h, ← zlen a] at eq
    obtain rfl := nullseg T D eq
    obtain rfl := T.between_identity _ _ h; exact zlen _
  have total (u v : L) : (∃ w, u+w=v) ∨ (∃ w, v+w=u) := by
    have ine : i ≠ j := by rintro rfl; exact ij (startbet T D _ _)
    obtain ⟨p,hp,rfl⟩ := place i j u; obtain ⟨q,hq,rfl⟩ := place i j v
    rcases conn _ _ _ _ ine hp hq with h|h
    · exact Or.inl ⟨_,sum _ _ _ h⟩
    · exact Or.inr ⟨_,sum _ _ _ h⟩
  letI o : LinearOrder L := {
    le := fun u v => ∃ w, u+w=v
    le_refl := fun u => ⟨0,add_zero u⟩
    le_trans := fun u v w ⟨t,h⟩ ⟨s,k⟩ => ⟨t+s, by rw [← add_assoc,h,k]⟩
    le_antisymm := by
      intro u v ⟨s,h⟩ ⟨t,k⟩
      have eq : u + (s+t) = u+0 := by rw [← add_assoc,h,k,add_zero]
      have se := conical _ _ (add_left_cancel eq)
      simpa only [se,add_zero] using h
    le_total := total
    toDecidableLE := Classical.decRel _ }
  have mono : IsOrderedAddMonoid L := by
    constructor <;> intro a b h c <;> obtain ⟨w,hw⟩ := h <;> exact ⟨w, by rw [← hw]; ac_rfl⟩
  have ord : IsOrderedCancelAddMonoid L := by
    letI := mono
    constructor
    intro a b c h
    obtain ⟨w,hw⟩ := h
    exact ⟨w, add_left_cancel (by simpa only [add_assoc] using hw : a + (b+w) = a+c)⟩
    intro a b c h
    obtain ⟨w,hw⟩ := h
    exact ⟨w, add_right_cancel (by calc (b+w)+a = (b+a)+w := by ac_rfl
                                        _ = c+a := hw)⟩
  exact ⟨g,o,ord,fun a b => ⟨d a b,zero_add _⟩,zlen,sum⟩
end Lengths

section SegmentOrder
variable {X L : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop} {d : X → X → L}
private theorem compare_inside (T : IsTarskiPlane B C) (D : ∀ a b c e, C a b c e ↔ d a b = d c e)
    (conn : ∀ a b p q, a ≠ b → B a b p → B a b q → B b p q ∨ B b q p)
    {o a b e : X} (h : B o a e) (k : B o b e) : B o a b ∨ B o b a := by
  obtain ⟨s,hs,ns⟩ := neGrow T D e o
  have f := back T D hs
  exact conn _ _ _ _ ns.symm (innerB T D f h) (innerB T D f k)

private theorem oneline (T : IsTarskiPlane B C)
    (conn : ∀ a b p q, a ≠ b → B a b p → B a b q → B b p q ∨ B b q p) :
    (∀ a x y b, Mid B C a x y → Mid B C x y b → B a x b ∧ B a y b) ∧
    (∀ a b x y x' y', Mid B C a x y → Mid B C x y b → Mid B C a x' y' → Mid B C x' y' b → x = x') ∧
    (∀ a b c x y z, (B a b c ∨ B b c a ∨ B c a b) → Mid B C a x b → Mid B C b y c → Mid B C c z a → C x y a z) := by
  obtain ⟨L,d,D,rev,zero,surj⟩ := segment_quotient T
  obtain ⟨g,o,ord,nn,zl,add⟩ := length_arithmetic T D rev zero surj conn
  letI := g; letI := o; letI := ord
  have chain (a x y b : X) (h : Mid B C a x y) (k : Mid B C x y b) : B a x b ∧ B a y b := by
    by_cases n : x = y
    · subst y; have ax := nullseg T D ((D ..).1 h.2); subst a; exact ⟨k.1,k.1⟩
    exact ⟨outerB T D rev zero h.1 k.1 n,extendB T D rev zero h.1 k.1 n⟩
  have triple (a x y b : X) (h : Mid B C a x y) (k : Mid B C x y b) : d a x + d a x + d a x = d a b := by
    have ha := (D ..).1 h.2; have hb := (D ..).1 k.2
    have hc := add _ _ _ (chain _ _ _ _ h k).1; have hh := add _ _ _ k.1
    grind only
  refine ⟨chain, ?_, ?_⟩
  · intro a b x y v w h k i j
    have ha := triple _ _ _ _ h k; have hb := triple _ _ _ _ i j
    have h₁ := (chain _ _ _ _ h k).1; have h₂ := (chain _ _ _ _ i j).1
    have la := add _ _ _ h₁; have lb := add _ _ _ h₂
    exact rigid_point T D rev zero h₁ (by grind only) (by rw [rev b x,rev b v]; grind only)
  · intro a b c x y z col hx hy hz
    have endpoints : ∃ s t, B s a t ∧ B s b t ∧ B s c t := by
      rcases col with h|h|h
      · exact ⟨a,c,startbet T D ..,h,endbet T D ..⟩
      · exact ⟨b,a,endbet T D ..,startbet T D ..,h⟩
      · exact ⟨c,b,h,endbet T D ..,startbet T D ..⟩
    obtain ⟨s,t,sa,sb,sc⟩ := endpoints
    have liner (a x b : X) (ha : B s a t) (hb : B s b t) (hm : Mid B C a x b) : B s x t ∧ d s x + d s x = d s a + d s b := by
      have aux (u v : X) (huv : B s u v) (hv : B s v t) (h : Mid B C u x v) : B s x t ∧ d s x + d s x = d s u + d s v := by
        have sx := insideB T D rev zero huv h.1
        have e := add _ _ _ (innerB T D huv h.1)
        have f := add _ _ _ sx; have k := (D ..).1 h.2
        exact ⟨through T D rev zero sx hv,by grind only⟩
      rcases compare_inside T D conn ha hb with h|h
      · exact aux _ _ h hb hm
      · simpa only [add_comm (d s b) (d s a)] using aux _ _ h ha (revmid T D rev zero hm)
    obtain ⟨sx,ex⟩ := liner _ _ _ sa sb hx
    obtain ⟨sy,ey⟩ := liner _ _ _ sb sc hy
    obtain ⟨sz,ez⟩ := liner _ _ _ sc sa hz
    have dist (u v : X) (a : B s u t) (b : B s v t) : d s u + d u v = d s v ∨ d s v + d u v = d s u := by
      rcases compare_inside T D conn a b with h|h
      · exact Or.inl (add _ _ _ h)
      · right; rw [rev u v]; exact add _ _ _ h
    have eq₁ := dist _ _ sx sy; have eq₂ := dist _ _ sa sz
    have pos₁ := nn x y; have pos₂ := nn a z
    exact (D ..).2 (by grind only)
end SegmentOrder

private theorem neutral_lines {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (conn : ∀ a b p q, a ≠ b → B a b p → B a b q → B b p q ∨ B b q p) : ∃ lines : Set (Set X),
  (∀ a b, ∃ s ∈ lines, a ∈ s ∧ b ∈ s) ∧
  (∀ s ∈ lines, ∀ t ∈ lines, s ≠ t → (s ∩ t).Subsingleton) ∧
  (∀ s ∈ lines, ∃ a, a ∉ s) ∧
  (∀ s ∈ lines, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, B a b c ∨ B b c a ∨ B c a b) ∧
  (∀ s ∈ lines, ∀ a x b, a ∈ s → b ∈ s → B a x b → x ∈ s) ∧
  (∀ s ∈ lines, ∀ a x b, a ∈ s → x ∈ s → Mid B C a x b → b ∈ s) := by
  classical
  obtain ⟨L,d,D,rev,zero,_⟩ := segment_quotient T
  let col (a b c : X) := B a b c ∨ B b c a ∨ B c a b
  have last (a b c : X) : col a b c ↔ col a c b := by
    dsimp [col]; have bk := @back X L B C d T D; grind
  have swap (a b c : X) : col a b c ↔ col b a c := by
    dsimp [col]; have bk := @back X L B C d T D; grind
  have tr₁ (a b : X) : col a b a := Or.inr (Or.inr (startbet T D ..))
  have tr₂ (a b : X) : col a b b := Or.inl (endbet T D ..)
  have gen (p q a b : X) (pq : p ≠ q) (ha : col p q a) (hb : col p q b) : col p a b := by
    have pos (h : B p q a) (k : B p q b) : col p a b := by
      rcases conn _ _ _ _ pq h k with o|o
      · by_cases eq : q = a
        · exact Or.inl (eq ▸ k)
        exact Or.inl (extendB T D rev zero h o eq)
      · by_cases eq : q = b
        · exact (last ..).2 (Or.inl (eq ▸ h))
        exact (last ..).2 (Or.inl (extendB T D rev zero k o eq))
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb
    · exact pos ha hb
    · exact (last ..).2 (Or.inl (through T D rev zero (back T D hb) ha))
    · exact Or.inr (Or.inr (outerB T D rev zero hb ha pq))
    · exact Or.inl (through T D rev zero (back T D ha) hb)
    · rcases compare_inside T D conn (back T D ha) (back T D hb) with h|h
      · exact Or.inl h
      · exact (last ..).2 (Or.inl h)
    · exact Or.inr (Or.inr (innerB T D hb (back T D ha)))
    · exact (last ..).2 (Or.inr (Or.inr (outerB T D rev zero ha hb pq)))
    · exact (last ..).2 (Or.inr (Or.inr (innerB T D ha (back T D hb))))
    · rcases conn _ _ _ _ pq.symm (back T D ha) (back T D hb) with h|h
      · exact Or.inl h
      · exact (last ..).2 (Or.inl h)
  let S (a b : X) : Set X := {x | col a b x}
  have exchange {p q a : X} (pq : p ≠ q) (pa : p ≠ a) (h : a ∈ S p q) : S p q = S p a := by
    ext x; exact ⟨gen _ _ _ _ pq h,gen _ _ _ _ pa ((last ..).1 h)⟩
  have symmetry (p q : X) : S p q = S q p := Set.ext (fun x => swap p q x)
  have rebase {p q a b : X} (pq : p ≠ q) (ab : a ≠ b) (ha : a ∈ S p q) (hb : b ∈ S p q) : S p q = S a b := by
    by_cases pa : p = a
    · subst a; exact exchange pq ab hb
    have eq := (exchange pq pa ha).trans (symmetry p a)
    exact eq.trans (exchange (Ne.symm pa) ab (eq ▸ hb))
  let lines : Set (Set X) := {s | ∃ p q, p ≠ q ∧ s = S p q}
  have seteq {s : Set X} (hs : s ∈ lines) {a b : X} (ne : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : s = S a b := by
    obtain ⟨p,q,pq,rfl⟩ := hs; exact rebase pq ne ha hb
  have triple {s : Set X} (hs : s ∈ lines) {a b c : X} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : col a b c := by
    by_cases ab : a = b
    · subst b; exact Or.inl (startbet T D ..)
    change c ∈ S a b
    rwa [← seteq hs ab ha hb]
  refine ⟨lines, ?_, ?_, ?_, fun _ hs _ ha _ hb _ hc => triple hs ha hb hc, ?_, ?_⟩
  · intro a b; by_cases ab : a = b
    · subst b; obtain ⟨v,_,nv⟩ := neGrow T D a a
      exact ⟨S a v,⟨a,v,nv,rfl⟩,tr₁ ..,tr₁ ..⟩
    exact ⟨S a b,⟨a,b,ab,rfl⟩,tr₁ ..,tr₂ ..⟩
  · intro s hs t ht ne a ha b hb
    by_contra ab; exact ne ((seteq hs ab ha.1 hb.1).trans (seteq ht ab ha.2 hb.2).symm)
  · intro s hs; by_contra! h
    obtain ⟨a,b,c,ha,hb,hc⟩ := T.lower_dim
    exact (triple hs (h a) (h b) (h c)).elim ha (fun h' => h'.elim hb hc)
  · intro s hs a x b ha hb h
    by_cases ab : a = b
    · subst b; exact T.between_identity _ _ h ▸ ha
    rw [seteq hs ab ha hb]; exact (last ..).2 (Or.inl h)
  · intro s hs a x b ha hx h
    by_cases ax : a = x
    · subst x; exact nullseg T D ((D ..).1 h.2).symm ▸ ha
    rw [seteq hs ax ha hx]; exact Or.inl h.1

-- If two different points of a bisector are available, A9 totally orders
-- lengths laid off on their ray. The five-segment axiom then transports this
-- comparison to any ray, even before general line incidence is available.
private theorem from_bisector {X L : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop} {d : X → X → L}
    (T : IsTarskiPlane B C) (D : ∀ a b c e, C a b c e ↔ d a b = d c e)
    (rev : ∀ a b, d a b = d b a) (zero : ∀ a b, d a a = d b b)
    {i j p q : X} (ij : i ≠ j) (pq : p ≠ q) (hi : d i p = d i q) (hj : d j p = d j q)
    {a b c e : X} (ab : a ≠ b) (hc : B a b c) (he : B a b e) : B b c e ∨ B b e c := by
  obtain ⟨u,hu,lu⟩ := grow T D i j b c
  obtain ⟨v,hv,lv⟩ := grow T D i j b e
  have up := five T D ij hu hu rfl rfl hi hj
  have vp := five T D ij hv hv rfl rfl hi hj
  have order : B j u v ∨ B j v u := by
    rcases T.upper_dim i u v p q ((D ..).2 hi) ((D ..).2 up) ((D ..).2 vp) pq with h|h|h
    · exact Or.inl (backwards T D hu h)
    · exact Or.inr (backwards T D hv (back T D h))
    · have t := backwards T D (back T D hv) h
      obtain ⟨x,hx,kx⟩ := T.inner_pasch j i u i j t hu
      exact (ij ((T.between_identity _ _ hx).trans (T.between_identity _ _ kx).symm)).elim
  have transfer {c e u v : X} (hc : B a b c) (he : B a b e) (lu : d j u = d b c) (lv : d j v = d b e) (h : B j u v) : B b c e := by
    obtain ⟨t,ht,lt⟩ := grow T D a c u v
    have k := backwards T D hc ht
    have bt := glue T D rev zero k h lu.symm lt
    have z := enduniq T D rev zero ab (through T D rev zero hc ht) he (bt.trans lv)
    rwa [z] at k
  exact order.imp (transfer hc he lu lv) (transfer he hc lv lu)

private theorem ray_connected {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (a b c e : X) (ab : a ≠ b) (hc : B a b c) (he : B a b e) : B b c e ∨ B b e c := by
  obtain ⟨L,d,D,rev,zero,_⟩ := segment_quotient T
  by_cases bc : b = c
  · subst c; exact Or.inl (startbet T D ..)
  by_cases beq : b = e
  · subst e; exact Or.inr (startbet T D ..)
  by_cases ce : c = e
  · subst e; exact Or.inl (endbet T D ..)
  obtain ⟨u,hu,lu⟩ := grow T D a e c e
  obtain ⟨v,hv,lv⟩ := grow T D a c c e
  obtain ⟨w,hw,lw⟩ := grow T D a u c b
  obtain ⟨z,hz,lz⟩ := grow T D a v e b
  have aub := through T D rev zero he hu; have avb := through T D rev zero hc hv
  have eu := backwards T D he hu; have cv := backwards T D hc hv
  have uw := backwards T D aub hw; have vz := backwards T D avb hz
  have cu := backwards T D hu hw; have ev := backwards T D hv hz
  have bv' := through T D rev zero cv vz
  have la := glue T D rev zero eu (back T D ev) (by grind) (by grind)
  have lb := glue T D rev zero uw (back T D bv') la (by grind)
  have zw := enduniq T D rev zero ab (through T D rev zero aub hw) (through T D rev zero avb hz) (by grind)
  subst z
  have diag := five T D (p := u) (Q := c) bc cv (back T D cu) (by grind) (by grind) la (rev ..)
  by_cases cu' : c = u
  · exact Or.inr (cu' ▸ eu)
  by_cases ev' : e = v
  · exact Or.inl (ev' ▸ cv)
  exact from_bisector T D rev zero (i:=e) (j:=v) (p:=c) (q:=u) ev' cu' (by grind) (by grind) ab hc he

-- A base with an equidistant apex can be bisected using Pasch twice. This
-- lemma precedes general midpoint existence; see SST 7.25 (Gupta).
private theorem isosceles_mid {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) {a b w : X} (equ : C w a w b) : ∃ x, Mid B C a x b := by
  obtain ⟨L,d,D,rev,zero,surj⟩ := segment_quotient T
  have conn := ray_connected T
  obtain ⟨g,o,ord,nn,zl,add⟩ := length_arithmetic T D rev zero surj conn
  letI := g; letI := o; letI := ord
  have eq := (D ..).1 equ
  have triv (a : X) : Mid B C a a a := ⟨endbet T D ..,(D ..).2 rfl⟩
  by_cases ab : a = b
  · subst b; exact ⟨a,triv a⟩
  by_cases col : B a b w ∨ B b w a ∨ B w a b
  · rcases col with h|h|h
    · have k := add _ _ _ h
      exact (ab (nullseg T D (c:=a) (by rw [zl]; have := rev a w; have := rev b w; grind only))).elim
    · exact ⟨w,back T D h,(D ..).2 ((rev ..).trans eq)⟩
    · have k := add _ _ _ h
      exact (ab (nullseg T D (c:=a) (by rw [zl]; grind only))).elim
  obtain ⟨p,hp⟩ := reflect_exists T D rev zero w a
  obtain ⟨q,hq⟩ := reflect_exists T D rev zero w b
  have ap := (D ..).1 hp.2; have bq := (D ..).1 hq.2
  have wa : w ≠ a := by rintro rfl; exact col (Or.inr (Or.inr (startbet T D ..)))
  have diag := five T D (p:=b) (Q:=a) wa hp.1 hq.1 eq (by grind) eq.symm (rev ..)
  obtain ⟨r,hr1,hr2⟩ := T.inner_pasch p q w a b (back T D hp.1) (back T D hq.1)
  obtain ⟨r',k,lo,hi⟩ := split_segment T D rev zero hr2 (show d b p = d a q by grind)
  have ra := innerFive T D rev zero (p:=a) (Q:=b) hr2 k (by grind) hi (rev ..) (by grind)
  have rq := innerFive T D rev zero (p:=q) (Q:=p) hr2 k (by grind) hi (by grind) (rev ..)
  have hr' := congr_bet T D rev zero (A:=b) (E:=r') (F:=p) hr1 (by grind) rq (by grind)
  obtain ⟨lines,join,meet,_,coll,inside,extend⟩ := neutral_lines T conn
  obtain ⟨s,hs,as',qs⟩ := join a q
  obtain ⟨l,hl,bl,pl⟩ := join b p
  have ne : s ≠ l := by
    rintro rfl
    have ws := extend _ hs _ _ _ pl as' (revmid T D rev zero hp)
    exact col (coll _ hs _ as' _ bl _ ws)
  have same : r = r' := meet _ hs _ hl ne ⟨inside _ hs _ _ _ as' qs hr1,inside _ hl _ _ _ bl pl hr2⟩
    ⟨inside _ hs _ _ _ as' qs k,inside _ hl _ _ _ bl pl hr'⟩
  subst r'
  obtain ⟨z,hz,hz'⟩ := T.inner_pasch w b p a r hp.1 hr2
  have zc := innerFive T D rev zero hz' hz' rfl rfl ra eq
  exact ⟨z,hz,(D ..).2 ((rev ..).trans zc)⟩

-- Propagate equality of two endpoint distances along their whole line.
private theorem bisector_col {X L : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop} {d : X → X → L}
    (T : IsTarskiPlane B C) (D : ∀ a b c e, C a b c e ↔ d a b = d c e)
    (rev : ∀ a b, d a b = d b a) (zero : ∀ a b, d a a = d b b)
    {i j v p q : X} (ne : i ≠ j) (col : B i j v ∨ B j v i ∨ B v i j)
    (hi : d i p = d i q) (hj : d j p = d j q) : d v p = d v q := by
  rcases col with h|h|h
  · exact five T D ne h h rfl rfl hi hj
  · exact innerFive T D rev zero h h rfl rfl hj hi
  · exact five T D ne.symm (back T D h) (back T D h) rfl rfl hj hi

-- ML supplies arbitrary bisection from the much more elementary isosceles
-- construction. Lay off equal radii on two perpendicular axes. The equal
-- halves of two adjacent equal chords produce a bisectible middle line of
-- exactly the requested length. No use of general midpoint existence occurs.
private theorem midpoints_of_ml {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (ml : ML B C) (s t : X) : ∃ u, Mid B C s u t := by
  obtain ⟨L,d,D,rev,zero,_⟩ := segment_quotient T
  by_cases st : s = t
  · subst t; exact ⟨s,endbet T D ..,(D ..).2 rfl⟩
  obtain ⟨w,i,j,c₁,c₂,c₃⟩ := T.lower_dim
  obtain ⟨u,hu,lu⟩ := grow T D w i w j
  obtain ⟨v,hv,lv⟩ := grow T D w j w i
  have radius : d w u = d w v := by
    have := glue T D rev zero (back T D hu) hv (by grind) (by grind); grind
  obtain ⟨o,mo⟩ := isosceles_mid T ((D ..).2 radius)
  obtain ⟨lines,join,_,_,coll,inside,_⟩ := neutral_lines T (ray_connected T)
  have offline (l : Set X) (hl : l ∈ lines) (wl : w ∈ l) (ul : u ∈ l) (vl : v ∈ l) : False :=
    (coll _ hl _ wl _ (inside _ hl _ _ _ wl ul hu) _ (inside _ hl _ _ _ wl vl hv)).elim c₁ (fun h => h.elim c₂ c₃)
  have uv : u ≠ v := by
    rintro rfl; obtain ⟨l,hl,wl,ul⟩ := join w u; exact offline _ hl wl ul ul
  have wo : w ≠ o := by
    rintro rfl; obtain ⟨l,hl,ul,vl⟩ := join u v; exact offline _ hl (inside _ hl _ _ _ ul vl mo.1) ul vl
  have uo : u ≠ o := by
    rintro rfl; exact uv (nullseg T D ((D ..).1 mo.2).symm)
  obtain ⟨a,ha,la⟩ := grow T D u o s t
  obtain ⟨b,hb,lb⟩ := grow T D w o s t
  obtain ⟨a',ma⟩ := reflect_exists T D rev zero a o
  obtain ⟨b',mb⟩ := reflect_exists T D rev zero b o
  have halfu := (D ..).1 mo.2
  have halfa := (D ..).1 ma.2
  have halfb := (D ..).1 mb.2
  have ub := five T D (p:=u) (Q:=v) wo hb hb rfl rfl radius (by grind)
  have vb := halfturn_iso T D rev zero (revmid T D rev zero mo) mb
  have ab := five T D (p:=b) (Q:=b') uo ha ha rfl rfl (by grind) (by grind)
  have a'b := halfturn_iso T D rev zero ma (revmid T D rev zero mb)
  obtain ⟨m,hm⟩ := isosceles_mid T (a:=a) (b:=b) ((D o a o b).2 (by grind))
  obtain ⟨n,hn⟩ := isosceles_mid T (a:=b) (b:=a') ((D o b o a').2 (by grind))
  have side := ml a b a' m n o hm hn (revmid T D rev zero ma)
  have halves := half_cong T D rev zero (revmid T D rev zero hm) hn (by grind)
  obtain ⟨k,hk⟩ := isosceles_mid T ((D ..).2 halves)
  obtain ⟨x,hx,lx,rx⟩ := split_segment T D rev zero (A:=s) (F:=t) hk.1 (by have := (D ..).1 side; grind)
  exact ⟨x,hx,(D ..).2 (lx.symm.trans (((D ..).1 hk.2).trans rx))⟩


private theorem eqcong {X : Type*} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) :
    (∀ a b, C a b a b) ∧ (∀ a b c d, C a b c d → C c d a b) ∧
    (∀ a b c d e f, C a b c d → C c d e f → C a b e f) ∧
    (∀ a b c d, C a b c d → C b a c d) := by
  have refl' (a b : X) : C a b a b := T.cong_inner_trans b a a b a b (T.cong_pseudo_refl b a) (T.cong_pseudo_refl b a)
  have sym' (a b c d : X) (h : C a b c d) : C c d a b := T.cong_inner_trans a b c d a b h (refl' a b)
  have trans' (a b c d e f : X) (h : C a b c d) (k : C c d e f) : C a b e f := T.cong_inner_trans c d a b e f (sym' _ _ _ _ h) k
  exact ⟨refl', sym', trans', fun a b c d h => trans' _ _ _ _ _ _ (T.cong_pseudo_refl b a) h⟩


/- Commutative Moufang translations. Joint algebraic groundwork by the preflight scout. -/
theorem assoc_of_midpoint_loop {X : Type*} (e : X) (L : X → Equiv.Perm X) (neg : X → X)
    (he : L e = 1) (hc : ∀ x y, L x y = L y x)
    (hneg : ∀ x, L x (neg x) = e)
    (negMap : ∀ x y, neg (L x y) = L (neg x) (neg y))
    (hm : ∀ x y z, L (L x x) (L y z) = L (L x y) (L x z))
    (tripInj : Function.Injective (fun x => L x (L x x))) :
    ∀ x y z, L (L x y) z = L x (L y z) := by
  have unit (x : X) : L x e = x := by rw [hc, he]; rfl
  have dup (x : X) : L (L x x) = L x * L x := by
    ext z
    have h := hm x e z
    rw [he, unit] at h
    exact h
  have formula (x y : X) : L (L x y) = (L x * L x) * L y * (L x)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).2
    ext z
    simpa only [dup, Equiv.Perm.mul_apply] using (hm x y z).symm
  have invL (x : X) : L (neg x) = (L x)⁻¹ := by
    have h := formula x (neg x)
    rw [hneg, he] at h
    calc
      L (neg x) = (L x)⁻¹ * (L x)⁻¹ * ((L x * L x) * L (neg x) * (L x)⁻¹) * L x := by group
      _ = (L x)⁻¹ := by rw [← h]; group
  have comm3 (x y : X) : Commute ((L x)^3) (L y) := by
    have h := invL (L x y)
    rw [negMap, formula, invL, invL, formula] at h
    have h' : ((L x)^3) * (L y)⁻¹ = (L y)⁻¹ * ((L x)^3) := by
      calc
        _ = (L x)^2 * (((L x * L x) * L y * (L x)⁻¹)⁻¹) * (L x)^2 := by group
        _ = _ := by rw [← h]; group
    exact (Commute.inv_right_iff).1 h'
  let t (x : X) := L x (L x x)
  have tL (x : X) : L (t x) = (L x)^3 := by
    dsimp [t]; rw [formula, dup]; group; simp [pow_succ]
  have central (x y : X) : L (L (t x) y) = L (t x) * L y := by
    rw [formula, tL]
    let A := (L x)^3
    change A * A * L y * A⁻¹ = A * L y
    calc
      _ = A * (A * L y) * A⁻¹ := by rw [mul_assoc A A]
      _ = A * (L y * A) * A⁻¹ := by rw [(comm3 x y).eq]
      _ = _ := by group
  have dist (x y : X) : t (L x y) = L (t x) (t y) := by
    have two : L (L x y) (L x y) = L (L x x) (L y y) := (hm x y y).symm
    calc
      t (L x y) = L (L x y) (L (L x x) (L y y)) := by rw [← two]
      _ = (L x) ((L x) (L y (L x (L y y)))) := by rw [formula, dup]; simp [Equiv.Perm.mul_apply]
      _ = (L x) ((L x) (((L y)^3) x)) := by rw [hc x (L y y), dup]; simp [pow_succ, Equiv.Perm.mul_apply]
      _ = ((L x * L x) * (L y)^3 * L x) e := by simp [Equiv.Perm.mul_apply, unit]
      _ = ((L x)^3 * (L y)^3) e := by rw [mul_assoc, (comm3 y x).eq, ← mul_assoc, pow_succ (L x) 2, pow_two]
      _ = L (t x) (t y) := by rw [← tL, ← tL]; simp [Equiv.Perm.mul_apply, unit]
  intro x y z
  apply tripInj
  change t (L (L x y) z) = t (L x (L y z))
  simp only [dist, central, Equiv.Perm.mul_apply]


private theorem group_at {X : Type u} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (ml : ML B C) (o : X) :
    ∃ g : AddCommGroup X, letI := g; (0 : X) = o ∧
      ∀ a x b, Mid B C a x b ↔ x + x = a + b := by
  classical
  obtain ⟨m, r, mid, comm, idem, inv, rm, _, half, rigid⟩ := midpoint_calculus T (midpoints_of_ml T ml)
  obtain ⟨_, unique, _⟩ := oneline T (ray_connected T)
  obtain ⟨_, sym, trans, _⟩ := eqcong T
  have ms (a b : X) : Mid B C a (m a b) b := (mid ..).2 rfl
  have halfDist (a b c : X) : C (m a b) (m a c) b (m b c) :=
    ml b a c _ _ _ ((mid ..).2 (comm ..)) (ms ..) ((mid ..).2 (comm ..))
  have distM (a b c : X) : m a (m b c) = m (m a b) (m a c) := by
    have aux (b c : X) : C (m a b) (m a (m b c)) (m a b) (m (m a b) (m a c)) :=
      trans _ _ _ _ _ _ (halfDist a b (m b c)) (sym _ _ _ _ (half _ _ _ _ (halfDist a b c)))
    apply rigid _ _ _ (aux b c)
    simpa only [comm c b, comm (m a c) (m a b)] using aux c b
  have mi (a b : X) : m a (r b a) = b := (inv ..).2 rfl
  have ri (a x : X) : r (m a x) a = x := ((inv ..).1 rfl).symm
  have mbij (a : X) : Function.Bijective (m a) := ⟨fun x y h => by rw [← ri a x, h, ri], fun b => ⟨r b a, mi ..⟩⟩
  let D (x : X) := r x o
  let neg (x : X) := r o x
  have hD (x : X) : m o (D x) = x := mi ..
  have Dh (x : X) : D (m o x) = x := ri ..
  have Dinj : Function.Injective D := fun a b h => by rw [← hD a, h, hD]
  have Dbij : Function.Bijective D := ⟨Dinj, fun x => ⟨m o x, Dh x⟩⟩
  have Dm (x y : X) : D (m x y) = m (D x) (D y) := by
    apply (mbij o).1
    rw [hD, distM, hD, hD]
  have Do : D o = o := by rw [← idem o, Dh]; rw [idem]
  have no : neg o = o := Do
  have negD (x : X) : neg (D x) = D (neg x) := by
    apply (mbij o).1
    have h := rm o o (D x)
    change neg (m o (D x)) = m (neg o) (neg (D x)) at h
    rw [no, hD] at h
    rw [← h, hD]
  let L (x : X) : Equiv.Perm X := Equiv.ofBijective (fun y => D (m x y)) (Dbij.comp (mbij x))
  have Lval (x y : X) : L x y = D (m x y) := rfl
  have he : L o = 1 := by ext x; exact Dh x
  have hc (x y : X) : L x y = L y x := by rw [Lval, Lval, comm]
  have hneg (x : X) : L x (neg x) = o := by rw [Lval, show m x (neg x) = o from mi .., Do]
  have negMap (x y : X) : neg (L x y) = L (neg x) (neg y) := by rw [Lval, negD, Lval]; exact congrArg D (rm ..)
  have double (x : X) : L x x = D x := by rw [Lval, idem]
  have hm (x y z : X) : L (L x x) (L y z) = L (L x y) (L x z) := by
    simp only [Lval, idem, ← Dm]
    rw [distM x y z]
  have diag (x z : X) : L (L x x) z = L x (L x z) := by
    have h := hm x o z
    rw [hc x o, he] at h
    exact h
  have tri (x : X) : Mid B C o x (L x x) ∧ Mid B C x (L x x) (L x (L x x)) := by
    refine ⟨(mid ..).2 (by rw [double, hD]), (mid ..).2 ?_⟩
    apply Dinj
    change D (L x x) = L x (L x (L x x))
    rw [← diag, double (L x x)]
  have tripInj : Function.Injective (fun x => L x (L x x)) := by
    intro x y h
    change L x (L x x) = L y (L y y) at h
    exact unique _ _ _ _ _ _ (tri x).1 (tri x).2 (tri y).1 (by rw [h]; exact (tri y).2)
  have asso := assoc_of_midpoint_loop o L neg he hc hneg negMap hm tripInj
  letI : Add X := ⟨fun x y => L x y⟩
  letI : Neg X := ⟨neg⟩
  letI : Zero X := ⟨o⟩
  letI : AddGroup X := AddGroup.ofLeftAxioms asso (fun x => by change L o x = x; rw [he]; rfl)
    (fun x => (hc _ _).trans (hneg x))
  let g : AddCommGroup X := { add_comm := hc }
  refine ⟨g, rfl, fun a x b => ?_⟩
  change Mid B C a x b ↔ L x x = L a b
  rw [mid, double, Lval, Dinj.eq_iff]

private theorem middle_of_centroid {X : Type u} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (ce : CE B C) : ML B C := by
  obtain ⟨m, r, mid, comm, idem, inv, rm, iso, half, _⟩ := midpoint_calculus T (fun a b => by obtain ⟨p,_,_,_,hp,_⟩ := ce a a b; exact ⟨p,hp⟩)
  obtain ⟨chain, unique, flat⟩ := oneline T (ray_connected T)
  obtain ⟨lines, join, meet, _, col, inside, extend⟩ := neutral_lines T (ray_connected T)
  obtain ⟨_, _, trans, flip⟩ := eqcong T
  intro a b c o q z ho hq hz
  by_cases aligned : B a b c ∨ B b c a ∨ B c a b
  · exact flat _ _ _ _ _ _ aligned ho hq hz
  have ms (a b : X) : Mid B C a (m a b) b := (mid ..).2 rfl
  have rev (a x b : X) (h : Mid B C a x b) : Mid B C b x a :=
    (mid ..).2 (((mid ..).1 h).trans (comm ..))
  let p := m o a
  let t := r p c
  let w := m o b
  have hp : Mid B C o p a := ms ..
  have htc : Mid B C t p c := rev _ _ _ ((mid ..).2 ((inv c t p).2 rfl).symm)
  have hwb : Mid B C o w b := ms ..
  have ha : r o a = b := ((inv ..).1 ((mid ..).1 ho).symm).symm
  have hoo : r o o = o := ((inv ..).1 (idem o)).symm
  have hpw : Mid B C p o w := by
    apply (mid ..).2
    symm
    apply (inv ..).2
    change m o b = r o (m o a)
    rw [rm, hoo, ha]
  obtain ⟨p₁,q₁,x₁,y₁,hp₁,hq₁,hbet₁,hx₁,hy₁⟩ := ce t b c
  have ep₁ : p₁ = p := ((mid ..).1 hp₁).trans ((mid ..).1 htc).symm
  have eq₁ : q₁ = q := ((mid ..).1 hq₁).trans ((mid ..).1 hq).symm
  subst p₁; subst q₁
  have eo : x₁ = o := unique _ _ _ _ _ _ hx₁ hy₁ hpw hwb
  subst x₁
  obtain ⟨q₂,p₂,x,y,hq₂,hp₂,hbet₂,hx,hy⟩ := ce b t c
  have ep₂ : p₂ = p := ((mid ..).1 hp₂).trans ((mid ..).1 htc).symm
  have eq₂ : q₂ = q := ((mid ..).1 hq₂).trans ((mid ..).1 hq).symm
  subst p₂; subst q₂
  obtain ⟨s,hs,bs,ps⟩ := join b p
  obtain ⟨l,hl,tl,ql⟩ := join t q
  have os : o ∈ s := inside s hs _ _ _ ps bs (chain _ _ _ _ hpw hwb).1
  have ol : o ∈ l := inside l hl _ _ _ tl ql hbet₁
  have xs : x ∈ s := inside s hs _ _ _ bs ps hbet₂
  have xl : x ∈ l := inside l hl _ _ _ ql tl (chain _ _ _ _ hx hy).1
  have sl : s ≠ l := by
    rintro rfl
    have cs := extend _ hs _ _ _ tl ps htc
    have aas := extend _ hs _ _ _ bs os (rev _ _ _ ho)
    exact aligned (col _ hs _ aas _ bs _ cs)
  have xo : x = o := meet _ hs _ hl sl ⟨xs,xl⟩ ⟨os,ol⟩
  subst x
  have roa : r p a = o := ((inv ..).1 ((mid ..).1 (rev _ _ _ hp)).symm).symm
  have ot : C o t a c := by simpa only [roa] using iso p a c
  have oy : C o y a z := by
    rw [(mid ..).1 hy, (mid ..).1 hz, comm c a]
    exact half _ _ _ _ ot
  exact trans _ _ _ _ _ _ (flip _ _ _ _ hx.2) oy

private theorem centroid_of_middle {X : Type u} {B : X → X → X → Prop} {C : X → X → X → X → Prop}
    (T : IsTarskiPlane B C) (ml : ML B C) : CE B C := by
  classical
  obtain ⟨m,r,mid,comm,idem,inv,_⟩ := midpoint_calculus T (midpoints_of_ml T ml)
  obtain ⟨chain, _, _⟩ := oneline T (ray_connected T)
  obtain ⟨lines,join,meet,outside,_,inside,extend⟩ := neutral_lines T (ray_connected T)
  have ms (a b : X) : Mid B C a (m a b) b := (mid ..).2 rfl
  have self (a : X) : Mid B C a a a := (mid ..).2 (idem a).symm
  have trisect (p b : X) : ∃ x y, Mid B C p x y ∧ Mid B C x y b := by
    by_cases pb : p = b
    · subst b; exact ⟨p,p,self p,self p⟩
    obtain ⟨s,hs,ps,bs⟩ := join p b
    obtain ⟨a,ha⟩ := outside s hs
    let c := r p a
    have hp : Mid B C a p c := (mid ..).2 ((inv a c p).2 rfl).symm
    let q := m b c
    have hq : Mid B C b q c := ms ..
    obtain ⟨l,hl,al,ql⟩ := join a q
    have sl : s ≠ l := fun h => ha (h ▸ al)
    obtain ⟨x,xs',xl'⟩ := T.inner_pasch a b c p q hp.1 hq.1
    have xs : x ∈ s := inside _ hs _ _ _ ps bs xs'
    have xl : x ∈ l := inside _ hl _ _ _ ql al xl'
    obtain ⟨g,zx,coord⟩ := group_at T ml x
    letI := g
    subst x
    have plus {j : Set X} (hj : j ∈ lines) (zj : (0:X) ∈ j) {u v : X} (uj : u ∈ j) (vj : v ∈ j) : u + v ∈ j := by
      have wj := inside _ hj _ _ _ uj vj (ms u v).1
      apply extend _ hj _ _ _ zj wj
      exact (coord ..).2 (by rw [zero_add]; exact (coord ..).1 (ms u v))
    have eqs : a + (q+q) = b + (p+p) := by rw [(coord ..).1 hp, (coord ..).1 hq]; abel
    have both : b + (p+p) ∈ s ∩ l := ⟨plus hs xs bs (plus hs xs ps ps), eqs ▸ plus hl xl al (plus hl xl ql ql)⟩
    have cancel : b + (p+p) = 0 := meet _ hs _ hl sl both ⟨xs,xl⟩
    have hb : b = -(p+p) := eq_neg_of_add_eq_zero_left cancel
    refine ⟨0,-p,(coord ..).2 (by abel),(coord ..).2 ?_⟩
    rw [hb]; abel
  intro a b c
  let p := m a c
  let q := m b c
  have hp : Mid B C a p c := ms ..
  have hq : Mid B C b q c := ms ..
  obtain ⟨x,y,hx,hy⟩ := trisect p b
  obtain ⟨g,zx,coord⟩ := group_at T ml x
  letI := g
  subst x
  have yp : y = -p := eq_neg_of_add_eq_zero_right (by simpa only [zero_add] using ((coord ..).1 hx).symm)
  have bb : y+y = b := by simpa only [zero_add] using (coord ..).1 hy
  have eqs : a + (q+q) = b + (p+p) := by rw [(coord ..).1 hp, (coord ..).1 hq]; abel
  have acancel : a + (q+q) = 0 := by rw [eqs, ← bb, yp]; abel
  have ha : a = -(q+q) := eq_neg_of_add_eq_zero_left acancel
  have m1 : Mid B C a (-q) 0 := (coord ..).2 (by rw [ha]; abel)
  have m2 : Mid B C (-q) 0 q := (coord ..).2 (by abel)
  exact ⟨p,q,0,y,hp,hq,(chain _ _ _ _ m1 m2).2,hx,hy⟩


end OMA.Tarski437949

theorem OMA.solution : type_of% @OMA.S_mo_437949.main := by
  intro X B C T
  exact ⟨Tarski437949.centroid_of_middle T, Tarski437949.middle_of_centroid T⟩
