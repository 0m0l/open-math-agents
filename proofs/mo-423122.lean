import OMAStatements.S_mo_423122

/-!
# No sporadic overgroup fuses the two PGL₂(11)'s
Source: https://mathoverflow.net/questions/423122/fusing-the-mathrmpgl2-11-conjugacy-classes-of-mathrmautm-12
Credit: @Cameron-Lyons

The source and target tables are ordinary ATLAS data. The argument
does not ask for a class fusion from Aut M₁₂ into the ambient group.
Instead it treats the two power configurations separately and tests
whether the resulting traces can be those of a representation.

Here is how to instantiate the data in the statement. References:
Conway, Curtis, Norton, Parker and Wilson, ATLAS of Finite Groups,
the GAP Character Table Library, version 1.3.11, ordinary tables and
stored maximal subgroup fusions (the script below uses their exact
names), and for completeness of the maximal list of M, Dietrich,
Lee and Popiel, The maximal subgroups of the Monster,
https://arxiv.org/abs/2304.14646 .
These are external data, including the identification of the tables,
the source subgroups and the maximal subgroup lists. The script is
for reproducing those inputs. None of its computations are invoked
by Lean.

Write B = M₁₂, A = Aut B. The centralizer of the simple socle in A
is trivial. The corresponding bound on normal subgroups is proved
in the file using only simplicity and faithful conjugation. In the
table M12.2 take P from maximal subgroup 3 and Q from 2. They are
distinct maximal subgroups of type L₂(11).2. Their elements of order
six meet classes 6A and 6B respectively. The classes i,h,j,k,n of
the theorem are 6A,6B,8AB,10A,11AB. In each PGL the Sylow 11 group
has normalizer 11:10 (the affine maps). Align the Sylow groups inside
A. The whole normalizer in A has order 110 and is therefore common.
Choose a generator x and a multiplier y acting by squaring. In Q the
centralizer of x has order 11 and all elevens are conjugate. This
gives the source hypotheses, the character identity being just a
sum grouped by A-classes on B. The displayed integer weights add
the contributions from both classes whenever two B-classes join.

For the target put G = Aut S, S a larger sporadic simple group.
Discard ambient orders not divisible by 190080. For J₄ the only
maximal subgroups left by this test are 2^11:M₂₄ and the involution
centralizer with quotient M₂₂.2. Projection in the latter would be
injective by the kernel bound but 190080 does not divide 887040.
The first has all its elements of order eleven in 11B. The Lean proof deals with J₄
directly, without a character calculation.

For the first eleven cases use H = G. For B (Baby Monster), Fi₂₄
(the full automorphism group) and M (Monster), take a maximal
overgroup H, using the size rule for orders not divisible by 190080. In the simple index two
subgroup of Fi₂₄ take another maximal overgroup, as the image is
proper there. Two cases for M, 2.B and 3.Fi₂₄, are handled by first
projecting to B or Fi₂₄. The kernel bound again gives injectivity.
Use the corresponding B or Fi₂₄ cases. Thus no sample for cases
31 or 33 is required.

For an element of order six in H use its ambient class number as
label. In the B cases use the B-class of its square. In the Fi₂₄
cases label according as its cube has Fi₂₄-class in {2A,2C} or
{2B,2D}. These labels still agree under Monster conjugacy of the
lifts. In 2.B, order-three lifts are distinguished by their M-class,
and in 3.Fi₂₄ the two sets of involutions lift to M-classes 2A
and 2B respectively. Values away from order six may be arbitrary.

The two sides of each sample are computed independently in H.
The only data read are power maps, orders, centralizer sizes, the
ambient label rule and character columns. A tag with an empty side
needs no sample. For a common tag take the rows specified by pick.
Each pair is (index into Irr(H), index into Irr(M12)), starting at
one. Output consists of the source weights, then for each sample
the case, label, row indices and two arrays of raw character values
in the order of leftWord and rightWord. The last number is a second
check of the arithmetic in catalogue_verified. The Lean certificate
uses ordinary kernel reduction with no external decision procedure.

Reproduction in GAP 4.16.1 with CTblLib 1.3.11:

# GAP 4.16.1 and CTblLib 1.3.11.  No network access required.
# The output is a list of the source weight pairs, the 82 raw samples
# and the number of pairs independently checked in GAP.
LoadPackage("ctbllib");;
a:=CharacterTable("M12.2");; b:=CharacterTable("M12");;
expect:=function(flag)
  if not flag then Error("table check failed"); fi;
end;;
positions:=function(t,r) return Positions(OrdersClassRepresentatives(t),r); end;;
checksource:=function()
  local t,f,c,p,j,m,s,g,k,d,r,targets,sp,via,tops,u,ten,cm,cl;
  expect(Size(a)=190080 and Size(b)=95040);
  expect(SizesCentralizers(a)=[190080,480,384,108,72,32,20,24,12,
    8,20,11,240,48,24,12,20,20,12,12,12]);
  expect(GetFusionMap(b,a)=[1,2,3,4,5,6,6,7,8,9,10,10,11,12,12]);
  expect(OrdersClassRepresentatives(a){[8,9,10,11,12]}=[6,6,8,10,11]);
  expect(PowerMap(a,2){[8,9,10,11,12]}=[5,4,6,7,12]);
  expect(PowerMap(a,3){[8,9,10,11]}=[2,3,10,11]);
  expect(PowerMap(a,5){[8,9,10,11]}=[8,9,10,2]);
  expect(PowerMap(a,4)[10]=3);
  for p in [["M12.2M3",8],["L2(11).2",9]] do
    t:=CharacterTable(p[1]); f:=GetFusionMap(t,a);
    expect(f{positions(t,6)}=[p[2]]);
    expect(Size(t)=1320 and SizesCentralizers(t){positions(t,11)}=[11]);
  od;
  sp:=["M11","M12.2","M22.2","M23","M24","J1","J2.2","J3.2","J4",
    "HS.2","McL.2","O'N.2","Ly","Ru","Suz.2","He.2","Co1","Co2",
    "Co3","Fi22.2","Fi23","F3+.2","HN.2","Th","B","M"];
  expect(Filtered(sp,g->Size(CharacterTable(g)) mod Size(a)=0)=
    ["M12.2","M24","J4","McL.2","O'N.2","Ly","Suz.2","Co1","Co2",
     "Co3","Fi22.2","Fi23","F3+.2","HN.2","B","M"]);
  j:=CharacterTable("J4"); c:=SizesCentralizers(j);
  expect(Filtered(Maxes(j),g->Size(CharacterTable(g)) mod Size(a)=0)=
    ["mx1j4","c2aj4"]);
  s:=CharacterTable("mx1j4"); f:=GetFusionMap(s,j);
  expect(Set(c{f{positions(s,11)}})=[242]);
  expect(Set(c{positions(j,10)})=[80,960]);
  expect(Size(CharacterTable("c2aj4"))=24576*Size(CharacterTable("M22.2")));
  expect(Size(CharacterTable("M22.2")) mod Size(a)<>0);
  m:=CharacterTable("M");
  for r in [["2.B","B",3],["3.F3+.2","F3+.2",2]] do
    t:=CharacterTable(r[1]); g:=CharacterTable(r[2]); u:=positions(t,r[3]);
    via:=AtlasClassNames(g){GetFusionMap(t,g){u}};
    tops:=AtlasClassNames(m){GetFusionMap(t,m){u}};
    if r[3]=3 then expect(via=tops and Set(via)=["3A","3B"]);
    else
      expect(Set(via)=["2A","2B","2C","2D"]);
      for k in [1..Length(via)] do
        expect((via[k] in ["2A","2C"])=(tops[k]="2A"));
      od;
    fi;
  od;
end;;
checksource();;
cases:=function()
  local g,t,s,h,f,k,r,l;
  l:=[];
  for g in ["M24","McL.2","O'N.2","Ly","Suz.2","Co1","Co2","Co3",
      "Fi22.2","Fi23","HN.2"] do
    t:=CharacterTable(g); Add(l,[g,t,[1..Length(Irr(t))]]);
  od;
  for g in ["B","F3+.2","M"] do
    t:=CharacterTable(g);
    for h in Maxes(t) do
      s:=CharacterTable(h);
      if Size(s) mod Size(a)<>0 then continue; fi;
      f:=GetFusionMap(s,t);
      if h="F3+" then
        for k in Maxes(s) do
          r:=CharacterTable(k);
          if Size(r) mod Size(a)=0 then Add(l,[g,r,f{GetFusionMap(r,s)}]); fi;
        od;
      else Add(l,[g,s,f]); fi;
    od;
  od;
  expect(Length(l)=41 and Identifier(l[31][2])="2.B" and
    Identifier(l[33][2])="3.F3+.2");
  return l;
end;;

# The two lists use only local order, power and centralizer data.
sides:=function(entry)
  local t,f,c,g,label,l,r,i,k,n,j,s,u,v;
  g:=entry[1]; t:=entry[2]; f:=entry[3]; c:=SizesCentralizers(t);
  s:=PowerMap(t,2); u:=PowerMap(t,3); v:=PowerMap(t,5);
  label:=function(x)
    if g="B" then return f[s[x]]; fi;
    if g="F3+.2" then
      if AtlasClassNames(CharacterTable(g))[f[u[x]]] in ["2A","2C"]
      then return 1; else return 2; fi;
    fi;
    return f[x];
  end;
  l:=[]; r:=[];
  for i in positions(t,6) do
    if v[i]<>i then continue; fi;
    if c[i] mod 24=0 and c[u[i]] mod 480=0 and c[s[i]] mod 72=0 then
      for k in positions(t,10) do
        if u[k]<>k or v[k]<>u[i] or c[k] mod 20<>0 or c[s[k]] mod 20<>0
        then continue; fi;
        for n in positions(t,11) do
          if s[n]=n then Add(l,[label(i),[1,u[i],s[i],s[k],i,k,n]]); fi;
        od;
      od;
    fi;
    if c[i] mod 12=0 and c[u[i]] mod 384=0 and c[s[i]] mod 108=0 then
      for j in positions(t,8) do
        if u[j]=j and v[j]=j and s[s[j]]=u[i] and c[j] mod 8=0 and
          c[s[j]] mod 32=0 then Add(r,[label(i),[u[i],s[i],s[j],i,j]]); fi;
      od;
    fi;
  od;
  return [l,r];
end;;
# [case, label, [[target character, source character], ...]]
pick:=[
[3,7,[[26,2]]],
[5,13,[[3,14]]],
[5,14,[[3,2]]],
[5,15,[[3,14]]],
[6,18,[[2,1]]],
[6,20,[[2,1]]],
[6,21,[[6,9]]],
[6,22,[[2,1]]],
[6,23,[[3,13]]],
[7,16,[[2,1]]],
[7,17,[[3,15]]],
[7,18,[[2,1]]],
[7,19,[[2,1]]],
[7,20,[[2,1]]],
[9,17,[[3,6]]],
[9,18,[[3,1]]],
[9,23,[[3,1]]],
[10,19,[[2,14]]],
[10,20,[[2,15]]],
[10,21,[[2,14]]],
[10,22,[[3,14]]],
[10,25,[[2,14]]],
[10,26,[[2,14]]],
[10,27,[[2,1]]],
[10,28,[[2,8],[4,7]]],
[11,13,[[3,1]]],
[11,14,[[3,1]]],
[11,15,[[3,12]]],
[12,6,[[9,1]]],
[12,7,[[28,1],[3,9]]],
[13,6,[[2,1]]],
[13,7,[[3,15]]],
[14,6,[[9,1],[3,15],[4,7],[2,2]]],
[14,7,[[2,14],[8,1],[4,7]]],
[15,6,[[3,15]]],
[15,7,[[3,1]]],
[16,6,[[5,15]]],
[16,7,[[232,1],[5,14]]],
[17,6,[[3,1]]],
[17,7,[[3,12]]],
[18,6,[[3,2]]],
[18,7,[[3,1]]],
[19,2,[[53,1],[4,7]]],
[20,2,[[137,1],[113,14]]],
[23,2,[[2,9]]],
[24,2,[[7,15]]],
[25,2,[[151,1],[4,7]]],
[26,2,[[145,1],[226,7]]],
[27,2,[[12,9]]],
[28,2,[[5,1]]],
[29,2,[[110,1],[70,1]]],
[30,2,[[7,15]]],
[32,13,[[2,1]]],
[32,14,[[6,9]]],
[32,15,[[2,1]]],
[32,16,[[6,9],[2,2]]],
[32,17,[[286,1],[2,15]]],
[32,18,[[2,1]]],
[34,14,[[3,1]]],
[34,15,[[15,9]]],
[34,17,[[39,1],[4,9]]],
[34,18,[[3,1]]],
[35,13,[[2,15]]],
[35,14,[[2,1]]],
[35,15,[[2,15]]],
[35,16,[[2,1]]],
[35,17,[[2,1]]],
[35,18,[[2,1]]],
[36,13,[[3,14]]],
[36,14,[[3,15]]],
[36,15,[[71,7]]],
[36,16,[[3,14]]],
[36,17,[[71,7]]],
[36,18,[[5,9]]],
[37,13,[[3,1]]],
[37,14,[[3,12]]],
[37,15,[[3,1]]],
[39,14,[[3,1]]],
[39,15,[[4,1]]],
[39,17,[[3,1]]],
[40,15,[[3,15]]],
[40,17,[[22,1]]]
];;

run:=function()
  local l,pre,wt,i,j,c,w,s,lab,common,r,tests,table,p,q,d,values,sets,
    check,count,z,n,source,raw,x,y;
  l:=cases(); pre:=GetFusionMap(b,a);
  wt:=function(j)
    local m,f;
    f:=Irr(b)[j];
    m:=List([1..12],i->Sum(Positions(pre,i),k->
      ComplexConjugate(f[k])*SizesConjugacyClasses(b)[k]));
    return [m{[1,2,5,7,8,11,12]},m{[3,4,6,9,10]}];
  end;
  count:=0; source:=[]; raw:=[];
  for i in [1..Length(l)] do
    if i in [31,33] then continue; fi;
    s:=sides(l[i]); c:=Irr(l[i][2]);
    common:=Intersection(List(s[1],x->x[1]),List(s[2],x->x[1]));
    for lab in common do
      tests:=First(pick,r->r[1]=i and r[2]=lab)[3];
      for p in tests do AddSet(source,[p[2],wt(p[2])]); od;
      values:=function(side)
        return Set(Filtered(side,x->x[1]=lab),x->List(tests,p->c[p[1]]{x[2]}));
      end;
      sets:=List(s,values);
      expect(ForAll(Flat(sets),IsInt));
      Add(raw,[i,lab,tests,sets[1],sets[2]]);
      w:=List(tests,p->wt(p[2]));
      for x in sets[1] do for y in sets[2] do
        check:=false; count:=count+1;
        for n in [1..Length(w)] do
          z:=x[n]*w[n][1]+y[n]*w[n][2];
          if z<0 or z mod 95040<>0 then check:=true; break; fi;
        od;
        expect(check);
      od; od;
    od;
  od;
  expect(Length(raw)=Length(pick));
  return [source,raw,count];
end;;
Print(run(),"\n");
QUIT;
-/

namespace OMA.S_mo_423122

open Function Set Subgroup
open scoped Classical BigOperators

noncomputable section

/-! ## A negative numerator or a failure of divisibility excludes a pair -/

def dotZ (c z : Row) : ℤ := (List.zipWith (· * ·) c z).sum

def fits (z : ℤ) : Bool := decide (0 ≤ z) && (z % 95040 == 0)

def conflict : List (ℕ × ℕ) → Readings → Readings → Bool
  | (_,b) :: ts, u :: us, v :: vs =>
    let c := weights b
    !(fits (dotZ c.1 u + dotZ c.2 v)) || conflict ts us vs
  | _, _, _ => false

def clearTable (p : Sample) : Bool :=
  p.lhs.all fun u => p.rhs.all fun v => conflict p.rows u v

/-! ## The kernel checks all 7537 pairs of raw trace arrays -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
lemma catalogue_verified : catalogue.all clearTable = true := by
  decide +kernel

lemma incompatible {p : Sample} (hp : p ∈ catalogue) {u v : Readings}
    (hu : u ∈ p.lhs) (hv : v ∈ p.rhs) : conflict p.rows u v = true :=
  List.all_eq_true.mp (List.all_eq_true.mp
    (show p.lhs.all (fun x => p.rhs.all (fun y => conflict p.rows x y)) = true from
      List.all_eq_true.mp catalogue_verified p hp) u hu) v hv

/-! ## Cyclic power information and centralizer divisibility pass to embeddings -/

section

lemma extendConj {A H : Type} [Group A] [Group H] (e : A →* H)
    {x y : A} (h : IsConj x y) : IsConj (e x) (e y) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨e g,by rw [map_mul,map_inv,map_mul]⟩

variable {A H : Type} [Group A] [Group H]

lemma growCent (e : A →* H) (he : Injective e) (x : A) :
    cent x ∣ cent (e x) := by
  have d := card_dvd_of_le (map_centralizer_le_centralizer_image {x} e)
  rw [card_map_of_injective he, image_singleton] at d
  exact d

lemma LeftPowers.image (e : A →* H) (he : Injective e)
    {i k n : A} (h : LeftPowers i k n) : LeftPowers (e i) (e k) (e n) := by
  refine ⟨(orderOf_injective e he i).trans h.oi, (orderOf_injective e he k).trans h.ok,
    (orderOf_injective e he n).trans h.on', ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_pow] using extendConj e h.inv
  · simpa only [map_pow] using extendConj e h.ten
  · simpa only [map_pow] using extendConj e h.eleven
  · simpa only [map_pow] using extendConj e h.meet
  · obtain ⟨v,w,r,s,t⟩ := h.sizes
    rw [← map_pow, ← map_pow, ← map_pow]
    exact ⟨v.trans (growCent e he _),w.trans (growCent e he _),
      r.trans (growCent e he _),s.trans (growCent e he _),t.trans (growCent e he _)⟩

lemma RightPowers.image (e : A →* H) (he : Injective e)
    {h j : A} (p : RightPowers h j) : RightPowers (e h) (e j) := by
  refine ⟨(orderOf_injective e he h).trans p.oh, (orderOf_injective e he j).trans p.oj,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_pow] using extendConj e p.inv
  · simpa only [map_pow] using extendConj e p.cube
  · simpa only [map_pow] using extendConj e p.fifth
  · simpa only [map_pow] using extendConj e p.meet
  · obtain ⟨v,w,r,s,t⟩ := p.sizes
    rw [← map_pow, ← map_pow, ← map_pow]
    exact ⟨v.trans (growCent e he _),w.trans (growCent e he _),
      r.trans (growCent e he _),s.trans (growCent e he _),t.trans (growCent e he _)⟩

end

/-! ## Moving between exact integers and complex characters -/

lemma value_cast (w z : Row) :
    value w (z.map fun t : ℤ => (t : ℂ)) = (dotZ w z : ℂ) := by
  induction w generalizing z with
  | nil => simp [value,dotZ]
  | cons c cs ih =>
    cases z with
    | nil => simp [value,dotZ]
    | cons x xs =>
      unfold value dotZ at *
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,Int.cast_add,Int.cast_mul,ih]

lemma fits_nat (z : ℤ) (k : ℕ) (eq : (z : ℂ) = 95040 * k) : fits z = true := by
  have e : z = 95040 * (k : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using eq
  unfold fits
  rw [e]
  have hk : (0 : ℤ) ≤ 95040 * k := by positivity
  simp [hk]

/-! ## The numerator is the group order times an intertwining dimension -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}

lemma trace_sum (d : Mathieu P Q i h j k n x y)
    (e : MulAut B →* H) (W : Probe H) (b : ℕ) :
    ∃ m : ℕ, value (weights b).1
        ((leftWord (e i) (e k) (e n)).map W.act.character) +
      value (weights b).2 ((rightWord (e h) (e j)).map W.act.character) =
        95040 * (m : ℂ) := by
  let w := W.act.character ∘ e
  obtain ⟨V,t⟩ := d.table b
  have hw : ∀ s t, IsConj s t → w s = w t := by
    intro s t st
    obtain ⟨g,ht⟩ := isConj_iff.mp (extendConj e st)
    change W.act.character (e s) = W.act.character (e t)
    rw [← ht, Representation.char_conj]
  let R : Representation ℂ B (Fin W.dim → ℂ) :=
    W.act.comp (e.comp MulAut.conj)
  have nz : (Nat.card B : ℂ) ≠ 0 := by rw [d.size]; norm_num
  let _ : Invertible (Nat.card B : ℂ) := invertibleOfNonzero nz
  have hm := Representation.card_inv_mul_sum_char_mul_char_eq_finrank V.act R
  have mul := congrArg (fun z : ℂ => (Nat.card B : ℂ) * z) hm
  rw [mul_inv_cancel_left₀ nz] at mul
  refine ⟨Module.finrank ℂ (V.act.IntertwiningMap R), ?_⟩
  have l : (leftWord (e i) (e k) (e n)).map W.act.character =
      (leftWord i k n).map w := by simp [w,leftWord]
  have r : (rightWord (e h) (e j)).map W.act.character =
      (rightWord h j).map w := by simp [w,rightWord]
  rw [l,r,← t w hw]
  rw [d.size, Nat.cast_ofNat] at mul
  exact mul

end

/-! ## Every row of an actual representation passes -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}

lemma compatible (d : Mathieu P Q i h j k n x y)
    (e : MulAut B →* H) (U : ℕ → Probe H) (ts : List (ℕ × ℕ))
    (L R : Readings) (a : readAt U (leftWord (e i) (e k) (e n)) ts L)
    (b : readAt U (rightWord (e h) (e j)) ts R) :
    conflict ts L R = false := by
  induction ts generalizing L R with
  | nil => rfl
  | cons s ts ih =>
    rcases s with ⟨r,c⟩
    cases L with
    | nil => simp [conflict]
    | cons u us =>
      cases R with
      | nil => simp [conflict]
      | cons v vs =>
        rw [readAt] at a b
        obtain ⟨ul,ua⟩ := a
        obtain ⟨vr,va⟩ := b
        obtain ⟨m,eq⟩ := trace_sum d e (U r) c
        rw [ul,vr,value_cast,value_cast,← Int.cast_add] at eq
        simp only [conflict,fits_nat _ m eq,ih us vs ua va, Bool.not_true,
          Bool.false_or]

end

/-! ## Equal labels contradict the table calculation -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}

lemma separate (d : Mathieu P Q i h j k n x y) (e : MulAut B →* H)
    (inj : Injective e) (label : H → ℕ) (tab : Tables label) :
    label (e i) ≠ label (e h) := by
  intro he
  have p := d.left.image e inj
  have q := d.right.image e inj
  obtain ⟨s,hs,U,u,v⟩ := tab (label (e i)) ⟨_,_,_,p,rfl⟩ ⟨_,_,q,he.symm⟩
  obtain ⟨L,hL,l⟩ := u _ _ _ p rfl
  obtain ⟨R,hR,r⟩ := v _ _ q he.symm
  have yes := incompatible hs hL hR
  rw [compatible d e U s.rows L R l r] at yes
  contradiction

end

/-! ## Moving between the subgroups and adjusting a transporter -/

section

variable {A G : Type} [Group A] [Group G] {P Q : Subgroup A}
variable {f : A →* G} {g : G}

def Carries (f : A →* G) (P Q : Subgroup A) (g : G) :=
  ∀ z : G, z ∈ P.map f ↔ g * z * g⁻¹ ∈ Q.map f

lemma Fused.transporter (d : Fused f P Q) :
    ∃ t, Carries f P Q t := by
  obtain ⟨t,e⟩ := d
  refine ⟨t,fun z => ?_⟩
  rw [← e, mem_map_equiv]
  change _ ↔ (MulAut.conj t).symm (MulAut.conj t z) ∈ P.map f
  rw [MulEquiv.symm_apply_apply]

lemma Carries.move (c : Carries f P Q g) {a : A} (ha : a ∈ P) :
    ∃ b ∈ Q, g * f a * g⁻¹ = f b := by
  obtain ⟨b,hb,e⟩ := (c (f a)).mp (mem_map.mpr ⟨a,ha,rfl⟩)
  exact ⟨b,hb,e.symm⟩

lemma Carries.adjust (c : Carries f P Q g) {v : A} (hv : v ∈ Q) :
    Carries f P Q (f v * g) := by
  have ht : f v ∈ Q.map f := mem_map.mpr ⟨_,hv,rfl⟩
  intro z
  rw [c z, show f v * g * z * (f v * g)⁻¹ = f v * (g * z * g⁻¹) * (f v)⁻¹ by group]
  constructor
  · intro h
    exact (Q.map f).mul_mem ((Q.map f).mul_mem ht h) ((Q.map f).inv_mem ht)
  · intro h
    have l := (Q.map f).mul_mem ((Q.map f).mul_mem ((Q.map f).inv_mem ht) h) ht
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using l

lemma sameOrder (inj : Injective f) {a b : A}
    (e : g * f a * g⁻¹ = f b) : orderOf b = orderOf a := by
  rw [← orderOf_injective f inj b, ← e, ← MulAut.conj_apply,
    MulEquiv.orderOf_eq,orderOf_injective f inj]

end

/-! ## A transporter squaring to one normalizes the generated group -/

section

variable {A G : Type} [Group A] [Group G] {P Q : Subgroup A}
variable {f : A →* G} {g : G}

lemma Carries.swap (c : Carries f P Q g) (sq : g^2 = 1) :
    Carries f Q P g := by
  intro z
  rw [c (g * z * g⁻¹)]
  have h : g * (g * z * g⁻¹) * g⁻¹ = g^2 * z * (g^2)⁻¹ := by
    simp only [pow_two,mul_inv_rev,mul_assoc]
  rw [h,sq,inv_one,one_mul,mul_one]

lemma Carries.normalizes (c : Carries f P Q g) (sq : g^2 = 1)
    (gen : P ⊔ Q = ⊤) (a : A) :
    ∃ b, f b = g * f a * g⁻¹ := by
  let T := (⊤ : Subgroup A).map f
  let C := T.comap (MulAut.conj g).toMonoidHom
  have pc : P.map f ≤ C := fun z hz =>
    (map_mono (le_top : Q ≤ (⊤ : Subgroup A))) ((c z).mp hz)
  have qc : Q.map f ≤ C := fun z hz =>
    (map_mono (le_top : P ≤ (⊤ : Subgroup A))) ((c.swap sq z).mp hz)
  have le : T ≤ C := by
    unfold T
    rw [← gen,Subgroup.map_sup]
    exact sup_le pc qc
  obtain ⟨b,_,hb⟩ := (show g * f a * g⁻¹ ∈ T from le (mem_map.mpr ⟨a,mem_top _,rfl⟩))
  exact ⟨b,hb⟩

lemma cent_of_conj {a b : A} (h : IsConj a b) : cent a ∣ cent b := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  exact growCent (MulAut.conj u).toMonoidHom (MulAut.conj u).injective a

end

/-! ## Comparing centralizers inside the source and in the ambient group -/

section

variable {A G : Type} [Group A] [Group G] {P Q : Subgroup A}
variable {f : A →* G} {g : G}

lemma cent_dvd_of_swap (inj : Injective f) (c : Carries f P Q g) (sq : g^2 = 1)
    (gen : P ⊔ Q = ⊤) {a b : A} (h : g * f a * g⁻¹ = f b) :
    cent a ∣ cent b := by
  let θ := (MulAut.conj g).toMonoidHom
  have le : ((Subgroup.centralizer {a}).map f).map θ ≤
      (Subgroup.centralizer {b}).map f := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨w,hw⟩ := c.normalizes sq gen z
    refine mem_map.mpr ⟨w,mem_centralizer_singleton_iff.mpr (inj ?_),hw⟩
    have eq : θ (f z) = f w := hw.symm
    have eq' : θ (f a) = f b := h
    rw [map_mul,map_mul,← eq,← eq',← map_mul,← map_mul,← map_mul,← map_mul,
      mem_centralizer_singleton_iff.mp hz]
  have d := card_dvd_of_le le
  have ht : Injective θ := (MulAut.conj g).injective
  rw [card_map_of_injective ht,card_map_of_injective inj,card_map_of_injective inj] at d
  exact d

lemma cent_dvd (a b : G) (c : Commute a b) : orderOf a ∣ cent b :=
  (Subgroup.centralizer {b}).orderOf_dvd_natCard
    (mem_centralizer_singleton_iff.mpr c.eq)

end

/-! ## Adjust the transporter to centralize the common element of order eleven -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}
variable {f : MulAut B →* G} {g : G}

lemma correct_eleven (d : Mathieu P Q i h j k n x y) (inj : Injective f)
    (c : Carries f P Q g) :
    ∃ t, Carries f P Q t ∧ Commute t (f x) := by
  obtain ⟨a,ha,eq⟩ := c.move d.common.1
  obtain ⟨b,hb,con⟩ := d.trans a ha ((sameOrder inj eq).trans d.orders.1)
  refine ⟨f b * g,c.adjust hb,?_⟩
  show f b * g * f x = f x * (f b * g)
  have e : f b * f a * (f b)⁻¹ = f x := by
    simpa only [map_mul,map_inv] using congrArg f con
  rw [← eq] at e
  calc
    _ = f b * (g * f x * g⁻¹) * (f b)⁻¹ * (f b * g) := by group
    _ = _ := by rw [e]

lemma move_action {u : MulAut B} (d : Mathieu P Q i h j k n x y)
    (inj : Injective f) (cx : Commute g (f x)) (cy : g * f y * g⁻¹ = f u) :
    u * x * u⁻¹ = x^2 := by
  have a := d.action x d.common.2.1 (Commute.refl x)
  have e : g * f x * g⁻¹ = f x := by rw [cx.eq,mul_inv_cancel_right]
  have q := congrArg (fun z => MulAut.conj g (f z)) a
  simp only [map_mul,map_inv,map_pow,MulAut.conj_apply,e,cy] at q
  apply inj
  rw [map_mul,map_mul,map_inv,map_pow]
  exact q

end

/-! ## Use the squaring action to fix the element of order ten as well -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}
variable {f : MulAut B →* G} {g : G}

lemma correct_ten (d : Mathieu P Q i h j k n x y) (inj : Injective f)
    (c : Carries f P Q g) (cx : Commute g (f x)) :
    ∃ t, Carries f P Q t ∧ Commute t (f x) ∧ Commute t (f y) := by
  obtain ⟨u,hu,eq⟩ := c.move d.common.2.2.1
  have a := d.action x d.common.2.1 (Commute.refl x)
  have b := move_action d inj cx eq
  let z := y⁻¹ * u
  have dz : z ∈ Q := Q.mul_mem (Q.inv_mem d.common.2.2.2) hu
  have cz : Commute z x := by
    show y⁻¹ * u * x = x * (y⁻¹ * u)
    calc
      _ = y⁻¹ * (u * x * u⁻¹) * u := by group
      _ = _ := by rw [b,← a]; group
  have dz2 := d.action z dz cz
  refine ⟨f (z^2) * g, c.adjust (Q.pow_mem dz 2), ?_, ?_⟩
  · exact ((cz.pow_left 2).map f).mul_left cx
  · show f (z^2) * g * f y = f y * (f (z^2) * g)
    have hzy : z^2 * u = y * z^2 := by
      calc
        _ = y * z * y⁻¹ * u := by rw [dz2]
        _ = _ := by unfold z; rw [pow_two]; group
    calc
      _ = f (z^2) * (g * f y * g⁻¹) * g := by group
      _ = _ := by rw [eq,← map_mul,hzy,map_mul,mul_assoc]

end

/-! ## Coprime odd parts force the square to be one -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}
variable {f : MulAut B →* G} {g : G}

lemma square_one (d : Mathieu P Q i h j k n x y)
    (j4 : JankoData f) (cx : Commute g (f x)) (cy : Commute g (f y)) :
    g^2 = 1 := by
  have c11 := j4.1 x d.orders.1
  have c10 := j4.2 y d.orders.2
  have u := cent_dvd _ _ cx
  have v := cent_dvd _ _ cy
  have a := Nat.dvd_gcd u v
  rw [c11] at a
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases c10 with e | e
  · rw [e] at a
    exact a
  · rw [e] at a
    exact a

lemma janko_exclusion (d : Mathieu P Q i h j k n x y) (inj : Injective f)
    (c : Carries f P Q g) (j4 : JankoData f) : False := by
  obtain ⟨u,cu,c11⟩ := correct_eleven d inj c
  obtain ⟨v,cv,cx,cy⟩ := correct_ten d inj cu c11
  have sq := square_one d j4 cx cy
  obtain ⟨t,ht,eq⟩ := cv.move d.first
  have con := d.second t ht ((sameOrder inj eq).trans d.left.oi)
  have dvd := (cent_dvd_of_swap inj cv sq d.gen eq).trans (cent_of_conj con)
  rw [d.ci,d.ch] at dvd
  exact (by decide : ¬ (24 : ℕ) ∣ 12) dvd

end

/-! ## Faithful projection past a small normal kernel -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}

omit [Fintype B] in
lemma conjugation_identity (s : MulAut B) (b : B) :
    s * MulAut.conj b * s⁻¹ = MulAut.conj (s b) := by
  ext u
  simp [MulAut.mul_apply, MulAut.conj_apply]

lemma small_normal (d : Mathieu P Q i h j k n x y) (K : Subgroup (MulAut B))
    (nk : K.Normal) (hK : Nat.card K < 95040) : K = ⊥ := by
  have _ : IsSimpleGroup B := d.simple
  rcases (nk.comap MulAut.conj).eq_bot_or_eq_top with e|e
  · apply eq_bot_iff.mpr
    intro s hs
    change s = 1
    ext b
    have c := K.mul_mem hs (nk.conj_mem s⁻¹ (K.inv_mem hs) (MulAut.conj b))
    rw [← mul_assoc, ← mul_assoc, conjugation_identity, ← map_inv, ← map_mul] at c
    have t : s b * b⁻¹ ∈ K.comap MulAut.conj := c
    rw [e,mem_bot] at t
    exact mul_inv_eq_one.mp t
  · have dvd := card_comap_dvd_of_injective K _ d.faithful
    rw [e,card_top,d.size] at dvd
    exact False.elim (hK.not_ge (Nat.le_of_dvd Nat.card_pos dvd))

lemma project_injective [Finite G] (d : Mathieu P Q i h j k n x y)
    (f : MulAut B →* G) (hf : Injective f) (π : G →* H)
    (bound : Nat.card π.ker < 95040) : Injective (π.comp f) := by
  apply (π.comp f).ker_eq_bot_iff.mp
  apply small_normal d _ (MonoidHom.normal_ker _)
  rw [← MonoidHom.comap_ker]
  exact lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos
    (card_comap_dvd_of_injective _ f hf)) bound

end

/-! ## From the maximal subgroup lists to an exclusion for every embedding -/

section

variable {B G H : Type} [Group B] [Group G] [Group H] [Fintype B]
variable {P Q : Subgroup (MulAut B)} {i h j k n x y : MulAut B}

lemma maximal_overgroup [Finite G] (d : Mathieu P Q i h j k n x y)
    (big : 190080 < Nat.card G) (f : MulAut B →* G) (inj : Injective f) :
    ∃ K : Subgroup G, IsCoatom K ∧ ∃ v : MulAut B →* K, Injective v ∧
      ∀ z, K.subtype (v z) = f z := by
  rcases eq_top_or_exists_le_coatom f.range with h|⟨K,hK,sub⟩
  · have card := Nat.card_congr (Equiv.ofBijective f ⟨inj, MonoidHom.range_eq_top.mp h⟩)
    rw [d.autoSize] at card
    exact False.elim (big.ne card)
  · let v := f.codRestrict K fun z => sub (MonoidHom.mem_range.mpr ⟨z,rfl⟩)
    refine ⟨K,hK,v,?_,fun z => rfl⟩
    intro u w e
    exact inj (congrArg K.subtype e)

lemma Covered.excludes (d : Mathieu P Q i h j k n x y)
    {lab : H → ℕ} (cover : Covered lab) :
    ∀ f : MulAut B →* H, Injective f → lab (f i) ≠ lab (f h) := by
  induction cover with
  | size key small =>
    intro f inj
    have dvd := card_dvd_of_injective f inj
    rw [d.autoSize] at dvd
    exact False.elim (small dvd)
  | sample key cols =>
    intro f inj
    exact separate d f inj key cols
  | maximal key big _ ih =>
    intro f inj eq
    obtain ⟨K,hK,v,hv,e⟩ := maximal_overgroup d big f inj
    apply ih K hK v hv
    simpa only [comp_apply,e] using eq
  | project key nextKey π kernel respects _ ih =>
    intro f inj eq
    have a := project_injective d f inj π kernel
    apply ih (π.comp f) a
    exact respects _ _ ((orderOf_injective f inj i).trans d.left.oi)
      ((orderOf_injective f inj h).trans d.right.oh)
      ((orderOf_injective (π.comp f) a i).trans d.left.oi)
      ((orderOf_injective (π.comp f) a h).trans d.right.oh) eq

end

end

end OMA.S_mo_423122

open OMA.S_mo_423122

theorem OMA.solution : type_of% @OMA.S_mo_423122.main := by
  intro B S _ _ _ _ P Q i h j k n x y d atlas
  rintro ⟨f,inj,fused⟩
  obtain ⟨g,c⟩ := fused.transporter
  obtain ⟨u,hu,eq⟩ := c.move d.first
  have conj := d.second u hu ((sameOrder inj eq).trans d.left.oi)
  have a : IsConj (f i) (f u) := isConj_iff.mpr ⟨g,eq⟩
  obtain ⟨key,congr,cover⟩ := atlas
  have same := congr (f i) (f h) ((orderOf_injective f inj i).trans d.left.oi)
    ((orderOf_injective f inj h).trans d.right.oh) (a.trans (extendConj f conj))
  rcases cover with top | ⟨big,pieces⟩
  · exact top.excludes d f inj same
  obtain ⟨K,hK,v,hv,e⟩ := maximal_overgroup d big f inj
  rcases pieces K hK with jk|cols
  · apply janko_exclusion d inj c
    constructor
    · intro s hs
      rw [← e]
      exact jk.1 (v s) ((orderOf_injective v hv s).trans hs)
    · intro s hs
      rw [← e]
      exact jk.2 (v s) ((orderOf_injective v hv s).trans hs)
  · apply cols.excludes d v hv
    simpa only [Function.comp_apply,e] using same
