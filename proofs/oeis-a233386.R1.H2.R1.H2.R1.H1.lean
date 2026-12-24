import OMAReductions.R_oeis_a233386_R1_H2_R1_H2_R1

-- Credit: @Cameron-Lyons with OpenAI Codex.
-- Sun's conjecture on products of totients, OEIS A233386.
-- The statement is the first step of @Hallfred's reduction.
-- We use the scaling, indexing and large binary block lemmas from
-- @i-qedaudit's reduction oeis-a233386.R1.H2.R1.

/-
If d*p divides n, d ≤ 100k < d*p and p+k ≤ d+1, the desired tuple
exists for every k ≥ 3 and positive n. The argument also works for
composite p. We use the divisor d when possible and d*p otherwise.

For k ≥ 12 every positive multiple of every integer from 4k+4
through (4k+3)(3k+4) works. For k ≥ 13 four overlapping intervals
with a prescribed average exponent grow by appending four powers of
two. Beyond these intervals we apply the binary block lemma.

The small cases and the starts of the four intervals use an exact
sumset calculation. The bit positions encode a sum and two exponents.
All range computations use decide +kernel, after a proof that each
occupied position yields a list of positive parts of the right length
with two different values and the specified product of totients.
-/

/-! We represent n = c*m by writing m as a sum of small parts y.  The
multiplier c is arbitrary.  Each part contributes a factor 2^e * 3^f
relative to φ(c), and we keep track of the two exponent sums. -/

namespace TotientBlocks

open OMA.R_oeis_a233386_R1_H2_R1

def Sol (k n : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

def Atom (c y e f : ℕ) : Prop :=
  0 < y ∧ (c*y).totient = c.totient * (2^e * 3^f)

def Pieces (c k m e f : ℕ) : Prop :=
  ∃ l : List ℕ, l.length=k ∧ l.sum=m ∧ (∀ y ∈ l, 0 < y) ∧
    (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧
    (l.map (fun y => (c*y).totient)).prod=c.totient^k * (2^e * 3^f)

lemma pair {c x y e f g h : ℕ} (hx : Atom c x e f) (hy : Atom c y g h) (hn : x ≠ y) :
    Pieces c 2 (x+y) (e+g) (f+h) := by
  refine ⟨[x,y],rfl,by simp,?_,⟨x,by simp,y,by simp,hn⟩,?_⟩
  · simp [hx.1,hy.1]
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hx.2,hy.2,pow_add]
    ring

lemma push {c k m x e f g h : ℕ} (hx : Atom c x e f) (hl : Pieces c k m g h) :
    Pieces c (k+1) (x+m) (e+g) (f+h) := by
  obtain ⟨l,len,s,pos,⟨a,ha,b,hb,ne⟩,p⟩ := hl
  refine ⟨x::l,by simp [len],by simp [s],?_,
    ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,ne⟩,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.1
    · exact pos _ hy
  · rw [List.map_cons,List.prod_cons,hx.2,p,pow_succ,pow_add,pow_add]
    ring

lemma finish {c k m e f : ℕ} (hc : 0 < c) (hl : Pieces c k m (k*e) (k*f)) :
    Sol k (c*m) := by
  obtain ⟨l,len,s,pos,⟨a,ha,b,hb,ne⟩,p⟩ := hl
  apply index_parts (l.map (fun y => c*y)) (by simp [len]) (by rw [scaled_sum,s])
    (a:=c*a) (b:=c*b) (t:=c.totient*(2^e*3^f))
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
    exact Nat.mul_pos hc (pos _ hy)
  · exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · exact List.mem_map.mpr ⟨b,hb,rfl⟩
  · exact fun h => ne (Nat.eq_of_mul_eq_mul_left hc h)
  · simp only [List.map_map,Function.comp_def,p,mul_pow,← pow_mul,
      Nat.mul_comm k e,Nat.mul_comm k f]

/-- δ records the ratio φ(2c)/φ(c). -/
def Double (c δ : ℕ) : Prop := (2*c).totient=c.totient*2^δ

def twos (δ a : ℕ) := a-1 + if a=0 then 0 else δ

lemma binaryAtom {c δ : ℕ} (hd : Double c δ) (a : ℕ) :
    Atom c (2^a) (twos δ a) 0 := by
  refine ⟨by positivity,?_⟩
  cases a with
  | zero => simp [twos]
  | succ a =>
    unfold Double at hd
    rw [phi_scaled_power,hd]
    simp [twos,pow_add]
    ring

def extra (β : Bool) (b : ℕ) := if b=0 ∨ β=true then 0 else 1
def threes (β : Bool) (b : ℕ) := if β then b else b-1

lemma byThree {v : ℕ} {β : Bool} (hb : β=true ↔ 3 ∣ v) (b : ℕ) :
    (v*3^b).totient=v.totient * (2^extra β b * 3^threes β b) := by
  induction b with
  | zero => cases β <;> simp [extra,threes]
  | succ b ih =>
    cases b with
    | zero =>
      cases β with
      | true =>
        have h := Nat.totient_mul_of_prime_of_dvd Nat.prime_three (hb.mp rfl)
        rw [pow_one,Nat.mul_comm v 3,h]
        simp [extra,threes,Nat.mul_comm]
      | false =>
        have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr (by simp at hb; exact hb)).symm
        simp [extra,threes,Nat.totient_mul hc,Nat.totient_prime Nat.prime_three]
    | succ b =>
      have dv : 3 ∣ v*3^(b+1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      rw [pow_succ 3 (b+1),← Nat.mul_assoc,Nat.mul_comm _ 3,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three dv, ih]
      cases β <;> simp [extra,threes,pow_succ] <;> ring

abbrev Tile := ℕ × ℕ × ℕ

def Allowed (c : ℕ) (qs : List Tile) : Prop :=
  ∀ q ∈ qs, 0 < q.1 ∧ c.Coprime q.1 ∧ Nat.Coprime 6 q.1 ∧
    q.1.totient=2^q.2.1*3^q.2.2

def choices (δ : ℕ) (β : Bool) (h b : ℕ) (qs : List Tile) : List Tile :=
  (List.range (h+1)).flatMap fun i =>
    (List.range (b+1)).flatMap fun j =>
      qs.map fun q => (2^i*3^j*q.1,twos δ i+extra β j+q.2.1,threes β j+q.2.2)

lemma choices_ok {c δ : ℕ} {β : Bool} {qs : List Tile}
    (hd : Double c δ) (hb : β=true ↔ 3 ∣ c) (hq : Allowed c qs)
    (h b : ℕ) (t : Tile) (ht : t ∈ choices δ β h b qs) :
    Atom c t.1 t.2.1 t.2.2 := by
  obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,_,ht⟩ := List.mem_flatMap.mp hj
  obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp,hc,hs,he⟩ := hq _ hmem
  have h2 : Nat.Coprime 2 q.1 := hs.of_dvd_left (by decide)
  have h3 : Nat.Coprime 3 q.1 := hs.of_dvd_left (by decide)
  have cop := (hc.mul_left (h2.pow_left i)).mul_left (h3.pow_left j)
  have iff3 : β=true ↔ 3 ∣ c*2^i := by
    rw [hb,Nat.prime_three.dvd_mul]
    have hno : ¬3 ∣ 2^i :=
      Nat.prime_three.coprime_iff_not_dvd.mp ((show Nat.Coprime 3 2 by decide).pow_right _)
    simp [hno]
  change Atom c (2^i*3^j*q.1) (twos δ i+extra β j+q.2.1) (threes β j+q.2.2)
  refine ⟨by positivity,?_⟩
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.totient_mul cop,he,byThree iff3 j,
    (binaryAtom hd i).2]
  simp only [pow_add]
  ring

end TotientBlocks

namespace TotientBlocks

/- A bit at y + B*(e + A*f) represents a sum and the two total exponents.
The first step uses only pairs of different values. All computations
are reductions of natural number operations by the Lean kernel. -/

def pack (B A y e f : ℕ) := y+B*(e+A*f)

lemma modPack {B A y e f : ℕ} (hy : y < B) : pack B A y e f % B = y := by
  rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

lemma packEq {B A x e f y g h : ℕ} (hx : x < B) (hy : y < B)
    (he : e < A) (hg : g < A) (eq : pack B A x e f=pack B A y g h) :
    x=y ∧ e=g ∧ f=h := by
  have xy := congrArg (fun n => n % B) eq
  change pack B A x e f % B=pack B A y g h % B at xy
  rw [modPack hx,modPack hy] at xy
  subst y
  unfold pack at eq
  have p := Nat.eq_of_mul_eq_mul_left (show 0<B by omega) (Nat.add_left_cancel eq)
  have eg : (e+A*f)%A=(g+A*h)%A := congrArg (fun n => n%A) p
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,
    Nat.mod_eq_of_lt hg] at eg
  subst g
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel p)⟩

lemma addPack (B A x e f y g h : ℕ) :
    pack B A x e f + pack B A y g h = pack B A (x+y) (e+g) (f+h) := by
  unfold pack
  ring

def unions {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (f x) ||| unions f xs

lemma fromUnion {α : Type} {f : α → ℕ} {w : List α} {i : ℕ}
    (hi : (unions f w).testBit i=true) : ∃ x ∈ w, (f x).testBit i=true := by
  induction w with
  | nil => simp [unions] at hi
  | cons a w ih =>
    rw [unions,Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨x,hx,h⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

def start (B : ℕ) (w : List ℕ) : ℕ :=
  unions (fun x => unions (fun y => if y%B < x%B then (1 : ℕ) <<< (x + y) else 0) w) w

def grow (B : ℕ) (w : List ℕ) : ℕ → ℕ
  | 0 => start B w
  | r + 1 => unions (fun x => grow B w r <<< x) w

def Valid (c M V B A : ℕ) (w : List ℕ) : Prop :=
  ∀ i ∈ w, ∃ y e f, y ≤ M ∧ e ≤ V ∧ Atom c y e f ∧ i=pack B A y e f

def Realized (c M V B A k i : ℕ) : Prop :=
  ∃ m e f, m ≤ k*M ∧ e ≤ k*V ∧ Pieces c k m e f ∧ i=pack B A m e f

lemma grow_ok {c M V B A : ℕ} {w : List ℕ} (hM : M < B) (hw : Valid c M V B A w)
    {r i : ℕ} (hi : (grow B w r).testBit i=true) : Realized c M V B A (r+2) i := by
  induction r generalizing i with
  | zero =>
    rw [grow,start] at hi
    obtain ⟨u,hu,hi⟩ := fromUnion hi
    obtain ⟨v,hv,hi⟩ := fromUnion hi
    obtain ⟨x,e,f,hx,he,hp,rfl⟩ := hw u hu
    obtain ⟨y,g,h,hy,hg,hq,rfl⟩ := hw v hv
    simp only [modPack (hx.trans_lt hM),modPack (hy.trans_lt hM)] at hi
    split at hi
    next hlt =>
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hi
      exact ⟨x+y,e+g,f+h,by omega,by omega,pair hp hq (by omega),hi.symm.trans (addPack ..)⟩
    next => simp at hi
  | succ r ih =>
    rw [grow] at hi
    obtain ⟨u,hu,hi⟩ := fromUnion hi
    obtain ⟨x,e,f,hx,he,hp,eu⟩ := hw u hu
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨m,g,h,hm,hg,hl,eq⟩ := ih hi.2
    refine ⟨x+m,e+g,f+h,?_,?_,push hp hl,?_⟩
    · rw [show r.succ+2=r+2+1 by omega, Nat.succ_mul]; omega
    · rw [show r.succ+2=r+2+1 by omega, Nat.succ_mul]; omega
    · calc
        i = u + (i-u) := (Nat.add_sub_of_le hi.1).symm
        _ = _ := by rw [eq,eu,addPack]

def Full (z lo hi : ℕ) : Prop :=
  let m := 2^(hi+1-lo)-1
  (z >>> lo) &&& m = m

instance (z lo hi : ℕ) : Decidable (Full z lo hi) :=
  inferInstanceAs (Decidable (_ = (_ : ℕ)))

lemma bitOfFull {z lo hi i : ℕ} (h : Full z lo hi) (hl : lo ≤ i) (hu : i ≤ hi) :
    z.testBit i=true := by
  have eq := congrArg (fun n : ℕ => n.testBit (i-lo)) h
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl,show i-lo<hi+1-lo by omega,decide_true,Bool.and_true] at eq
  exact eq

def weights (M V B A : ℕ) (ts : List Tile) : List ℕ :=
  (ts.filter fun t => decide (t.1 ≤ M ∧ t.2.1 ≤ V)).map
    fun t => pack B A t.1 t.2.1 t.2.2

lemma weights_ok {c δ : ℕ} {β : Bool} {qs : List Tile}
    (hd : Double c δ) (hb : β=true ↔ 3 ∣ c) (hq : Allowed c qs)
    (h b M V B A : ℕ) :
    Valid c M V B A (weights M V B A (choices δ β h b qs)) := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm,he⟩ := List.mem_filter.mp ht
  exact ⟨_,_,_,(of_decide_eq_true he).1,(of_decide_eq_true he).2,
    choices_ok hd hb hq h b t hm,rfl⟩

def table (k δ : ℕ) (β : Bool) (h b M V : ℕ) (qs : List Tile) : ℕ :=
  let B := k*M+1
  let A := k*V+1
  grow B (weights M V B A (choices δ β h b qs)) (k-2)

lemma readTable {c k δ h b M V m E F : ℕ} {β : Bool} {qs : List Tile}
    (hd : Double c δ) (hb : β=true ↔ 3 ∣ c) (hq : Allowed c qs)
    (hk : 2 ≤ k) (hm : m ≤ k*M) (he : E ≤ V)
    (hi : (table k δ β h b M V qs).testBit (pack (k*M+1) (k*V+1) m (k*E) (k*F))=true) :
    Pieces c k m (k*E) (k*F) := by
  have hM : M < k*M+1 := by have := Nat.mul_le_mul_right M hk; omega
  have hw := weights_ok hd hb hq h b M V (k*M+1) (k*V+1)
  have ht := grow_ok hM hw (r:=k-2) hi
  rw [Nat.sub_add_cancel hk] at ht
  obtain ⟨x,e,f,hx,hv,hp,eq⟩ := ht
  obtain ⟨rfl,rfl,rfl⟩ := packEq (Nat.lt_succ_of_le hm) (Nat.lt_succ_of_le hx)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left k he)) (Nat.lt_succ_of_le hv) eq
  exact hp

end TotientBlocks

namespace TotientBlocks

def slice (z k M V E F : ℕ) := z >>> pack (k*M+1) (k*V+1) 0 (k*E) (k*F)

lemma slice_ok {c k δ h b M V m E F : ℕ} {β : Bool} {qs : List Tile}
    (hd : Double c δ) (hb : β=true ↔ 3 ∣ c) (hq : Allowed c qs)
    (hk : 2 ≤ k) (hm : m ≤ k*M) (he : E ≤ V)
    (hi : (slice (table k δ β h b M V qs) k M V E F).testBit m=true) :
    Pieces c k m (k*E) (k*F) := by
  apply readTable hd hb hq hk hm he (h:=h) (b:=b)
  rw [slice,Nat.testBit_shiftRight] at hi
  simpa only [pack,zero_add,Nat.add_comm _ m] using hi

def Covers (k δ : ℕ) (β : Bool) (h b M V : ℕ) (qs : List Tile) (lo hi : ℕ) : Prop :=
  2 ≤ k ∧ hi ≤ k*M ∧
    Full (unions (fun E => unions (slice (table k δ β h b M V qs) k M V E)
      [0,1,2]) (List.range (V+1))) lo hi

instance (k δ : ℕ) (β : Bool) (h b M V : ℕ) (qs : List Tile) (lo hi : ℕ) :
    Decidable (Covers k δ β h b M V qs lo hi) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Full _ _ _))

lemma cover {c k δ h b M V lo hi m : ℕ} {β : Bool} {qs : List Tile} (hc : 0 < c)
    (hd : Double c δ) (hb : β=true ↔ 3 ∣ c) (hq : Allowed c qs)
    (ok : Covers k δ β h b M V qs lo hi) (hl : lo ≤ m) (hu : m ≤ hi) : Sol k (c*m) := by
  obtain ⟨hk,hm,ok⟩ := ok
  obtain ⟨E,hE,h⟩ := fromUnion (bitOfFull ok hl hu)
  obtain ⟨F,_,hf⟩ := fromUnion h
  exact finish hc (slice_ok hd hb hq hk (hu.trans hm)
    (Nat.le_of_lt_succ (List.mem_range.mp hE)) hf)

def unitQ : List Tile := [(1,0,0)]
def fiveQ : List Tile := [(1,0,0),(5,2,0)]
def largeQ : List Tile := [(1,0,0),(5,2,0),(17,4,0),(85,6,0)]
def sevenQ : List Tile := [(1,0,0),(7,1,1)]

lemma unit_ok (c : ℕ) : Allowed c unitQ := by
  intro q hq
  simp [unitQ] at hq
  subst q
  simp

lemma five_ok {c : ℕ} (hc : ¬5 ∣ c) : Allowed c fiveQ := by
  have h := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hc).symm
  intro q hq
  simp [fiveQ] at hq
  rcases hq with rfl|rfl
  · simp
  · exact ⟨by decide,h,by decide,by decide +kernel⟩

lemma large_ok {c : ℕ} (h5 : ¬5 ∣ c) (h17 : ¬17 ∣ c) : Allowed c largeQ := by
  have hx := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm
  have hy := ((show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr h17).symm
  intro q hq
  simp [largeQ] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · simp
  · exact ⟨by decide,hx,by decide,by decide +kernel⟩
  · exact ⟨by decide,hy,by decide,by decide +kernel⟩
  · exact ⟨by decide,hx.mul_right hy,by decide,by decide +kernel⟩

lemma seven_ok {c : ℕ} (hc : ¬7 ∣ c) : Allowed c sevenQ := by
  have h := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hc).symm
  intro q hq
  simp [sevenQ] at hq
  rcases hq with rfl|rfl
  · simp
  · exact ⟨by decide,h,by decide,by decide +kernel⟩

lemma parity (c : ℕ) :
    (Double c 0 ∧ ¬ 2 ∣ c) ∨ (Double c 1 ∧ 2 ∣ c) := by
  rcases Nat.even_or_odd c with he|ho
  · right
    exact ⟨by rw [Double,Nat.totient_two_mul_of_even he,pow_one,Nat.mul_comm],
      even_iff_two_dvd.mp he⟩
  · left
    refine ⟨by simp [Double,Nat.totient_two_mul_of_odd ho],?_⟩
    obtain ⟨v,hv⟩ := ho
    omega

def Band (c δ k a m : ℕ) := Pieces c k m (k*(a+δ)) (k*0)

def Base (k δ a h M V L U : ℕ) : Prop :=
  2 ≤ k ∧ U ≤ k*M ∧ a+δ ≤ V ∧
    Full (slice (table k δ false h 0 M V unitQ) k M V (a+δ) 0) L U

instance (k δ a h M V L U : ℕ) : Decidable (Base k δ a h M V L U) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ Full _ _ _))

lemma base {c δ k a h M V L U m : ℕ} (hd : Double c δ)
    (ok : Base k δ a h M V L U) (hl : L ≤ m) (hu : m ≤ U) : Band c δ k a m := by
  obtain ⟨hk,hm,he,hf⟩ := ok
  have hx := bitOfFull hf hl hu
  have eq (β : Bool) : table k δ β h 0 M V unitQ=table k δ false h 0 M V unitQ := by
    cases β <;> rfl
  rw [← eq (decide (3 ∣ c))] at hx
  exact slice_ok hd (by simp) (unit_ok c) hk (hu.trans hm) he hx

end TotientBlocks

namespace TotientBlocks

/- The tables with β = true sometimes start higher.  In that case
we can move a factor of three from c to the sum. -/

def Grid (k h b M V : ℕ) (qs : List Tile) (L T U : ℕ) :=
  Covers k 0 false h b M V qs L U ∧ Covers k 1 false h b M V qs L U ∧
  Covers k 0 true h b M V qs T U ∧ Covers k 1 true h b M V qs T U

instance (k h b M V : ℕ) (qs : List Tile) (L T U : ℕ) :
    Decidable (Grid k h b M V qs L T U) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma viaGrid {k h b M V L T U m c : ℕ} {qs : List Tile}
    (ok : Grid k h b M V qs L T U) (hc : 0 < c) (hq : Allowed c qs)
    (hl : L ≤ m) (ht : 3 ∣ c → T ≤ m) (hu : m ≤ U) : Sol k (c*m) := by
  by_cases h3 : 3 ∣ c
  · have hb : true=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,_⟩|⟨hd,_⟩
    · exact cover hc hd hb hq ok.2.2.1 (ht h3) hu
    · exact cover hc hd hb hq ok.2.2.2 (ht h3) hu
  · have hb : false=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,_⟩|⟨hd,_⟩
    · exact cover hc hd hb hq ok.1 hl hu
    · exact cover hc hd hb hq ok.2.1 hl hu

lemma atParity {k δ h b M V m c : ℕ} (hc : 0 < c) (hd : Double c δ)
    (ok : Covers k δ false h b M V unitQ m m ∧ Covers k δ true h b M V unitQ m m) :
    Sol k (c*m) := by
  by_cases h3 : 3 ∣ c
  · exact cover hc hd (by simp [h3]) (unit_ok c) ok.2 le_rfl le_rfl
  · exact cover hc hd (by simp [h3]) (unit_ok c) ok.1 le_rfl le_rfl

lemma switch {k n s : ℕ} (hn : 0 < n) (hs : s ∣ n)
    (h : ∀ v : ℕ, 0 < v → Sol k (v*s)) : Sol k n := by
  obtain ⟨v,rfl⟩ := hs
  rw [Nat.mul_comm]
  exact h v (Nat.pos_of_mul_pos_left hn)

lemma atFive {c : ℕ} (hc : 0 < c) : Sol 3 (c*5) := by
  rcases parity c with ⟨hd,_⟩|⟨_,⟨v,hv⟩⟩
  · exact atParity (h:=2) (b:=0) (M:=4) (V:=2) hc hd (by decide +kernel)
  have pv : 0 < v := by omega
  rw [show c*5=v*10 by omega]
  by_cases h3 : 3 ∣ v
  · apply switch (by omega) (s:=30) (by omega)
    intro u hu
    exact viaGrid (show Grid 3 5 3 32 5 unitQ 30 30 30 by decide +kernel)
      hu (unit_ok u) le_rfl (fun _ => le_rfl) le_rfl
  rcases parity v with ⟨hd,_⟩|⟨hd,_⟩
  · exact cover pv hd (show false=true ↔ 3 ∣ v by simp [h3]) (unit_ok v)
      (show Covers 3 0 false 4 1 16 4 unitQ 10 10 by decide +kernel) le_rfl le_rfl
  · exact atParity (h:=4) (b:=0) (M:=16) (V:=4) pv hd (by decide +kernel)

lemma atTwentySeven {c : ℕ} (hc : 0 < c) (hd : Double c 1) (h2 : 2 ∣ c) (h3 : 3 ∣ c) :
    Sol 3 (c*27) := by
  by_cases h7 : 7 ∣ c
  · obtain ⟨u,hu⟩ := h7
    rw [show c*27=u*27*7 by omega]
    rcases parity (u*27) with ⟨_,ho⟩|⟨hd',_⟩
    · omega
    · exact atParity (h:=2) (b:=0) (M:=4) (V:=2) (by omega) hd' (by decide +kernel)
  · exact cover hc hd (show true=true ↔ 3 ∣ c by simp [h3]) (seven_ok h7)
      (show Covers 3 1 true 5 2 32 5 sevenQ 27 27 by decide +kernel) le_rfl le_rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma three {c m : ℕ} (hc : 0 < c) (hl : 19 ≤ m) (hu : m ≤ 300) : Sol 3 (c*m) := by
  by_cases h5 : 5 ∣ c
  · exact switch (by positivity) (dvd_mul_of_dvd_left h5 m) (fun _ => atFive)
  by_cases h17 : 17 ∣ c
  · apply switch (by positivity) (dvd_mul_of_dvd_left h17 m)
    intro v hv
    exact viaGrid (show Grid 3 5 2 32 5 unitQ 17 17 17 by decide +kernel)
      hv (unit_ok v) le_rfl (fun _ => le_rfl) le_rfl
  have hq := large_ok h5 h17
  by_cases h3 : 3 ∣ c
  · have hb : true=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,_⟩|⟨hd,h2⟩
    · exact cover hc hd hb hq (show Covers 3 0 true 8 3 300 8 largeQ 19 300
        by decide +kernel) hl hu
    · rcases lt_trichotomy m 27 with h|rfl|h
      · exact cover hc hd hb hq (show Covers 3 1 true 8 3 300 8 largeQ 19 26
          by decide +kernel) hl (by omega)
      · exact atTwentySeven hc hd h2 h3
      · exact cover hc hd hb hq (show Covers 3 1 true 8 3 300 8 largeQ 28 300
          by decide +kernel) (by omega) hu
  · have hb : false=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,_⟩|⟨hd,_⟩
    · exact cover hc hd hb hq (show Covers 3 0 false 8 1 300 8 largeQ 19 300
        by decide +kernel) hl hu
    · exact cover hc hd hb hq (show Covers 3 1 false 8 1 300 8 largeQ 19 300
        by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma four {c m : ℕ} (hc : 0 < c) (hl : 22 ≤ m) (hu : m ≤ 400) : Sol 4 (c*m) := by
  have main : Grid 4 10 4 1280 10 fiveQ 22 22 2000 := by decide +kernel
  by_cases h5 : 5 ∣ c
  · obtain ⟨v,hv⟩ := h5
    by_cases h : 5 ∣ v
    · have dv : 25 ∣ c := by omega
      apply switch (by positivity) (dvd_mul_of_dvd_left dv m)
      intro u pu
      exact viaGrid (show Grid 4 5 2 32 5 unitQ 25 25 25 by decide +kernel)
        pu (unit_ok u) le_rfl (fun _ => le_rfl) le_rfl
    · rw [show c*m=v*(5*m) by rw [hv]; ring]
      exact viaGrid main (by omega) (five_ok h) (by omega) (by omega) (by omega)
  · exact viaGrid main hc (five_ok h5) hl (fun _ => hl) (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma five {c m : ℕ} (hc : 0 < c) (hl : 25 ≤ m) (hu : m ≤ 500) (ht : 3 ∣ c → 50 ≤ m) :
    Sol 5 (c*m) := by
  by_cases h3 : 3 ∣ c
  · have hb : true=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,_⟩|⟨hd,_⟩
    · exact cover hc hd hb (unit_ok c) (show Covers 5 0 true 8 4 300 8 unitQ 50 500
        by decide +kernel) (ht h3) hu
    · exact cover hc hd hb (unit_ok c) (show Covers 5 1 true 8 4 300 8 unitQ 50 500
        by decide +kernel) (ht h3) hu
  · have hb : false=true ↔ 3 ∣ c := by simp [h3]
    rcases parity c with ⟨hd,ho⟩|⟨hd,_⟩
    · rcases lt_trichotomy m 45 with h|rfl|h
      · exact cover hc hd hb (unit_ok c) (show Covers 5 0 false 8 4 300 8 unitQ 25 44
          by decide +kernel) hl (by omega)
      · rw [show c*45=c*5*9 by omega]
        rcases parity (c*5) with ⟨hd',_⟩|⟨_,he⟩
        · exact atParity (h:=2) (b:=0) (M:=4) (V:=2) (by omega) hd' (by decide +kernel)
        · omega
      · exact cover hc hd hb (unit_ok c) (show Covers 5 0 false 8 4 300 8 unitQ 46 500
          by decide +kernel) (by omega) hu
    · exact cover hc hd hb (unit_ok c) (show Covers 5 1 false 8 4 300 8 unitQ 25 500
        by decide +kernel) hl hu

end TotientBlocks

namespace TotientBlocks

def Above (k m : ℕ) := ∀ a : ℕ, a*(a+1-k) ≤ 100*k → a < m

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid6 : Grid 6 8 3 256 8 unitQ 28 50 600 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid7 : Grid 7 8 3 256 8 unitQ 30 50 700 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid8 : Grid 8 7 2 192 7 unitQ 33 50 800 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid9 : Grid 9 7 2 192 7 unitQ 35 50 900 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid10 : Grid 10 7 2 192 7 unitQ 37 50 1000 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid11 : Grid 11 7 2 192 7 unitQ 39 50 1100 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma grid12 : Grid 12 10 0 1024 10 unitQ 52 52 2100 := by decide +kernel

lemma medium {c m k : ℕ} (hc : 0 < c) (hk : 5 ≤ k) (hk' : k ≤ 11)
    (hl : Above k m) (hu : m ≤ 100*k) (ht : 3 ∣ c → 50 ≤ m) :
    Sol k (c*m) := by
  interval_cases k
  · exact five hc (hl 24 (by decide)) hu ht
  · exact viaGrid grid6 hc (unit_ok c) (hl 27 (by decide)) ht hu
  · exact viaGrid grid7 hc (unit_ok c) (hl 29 (by decide)) ht hu
  · exact viaGrid grid8 hc (unit_ok c) (hl 32 (by decide)) ht hu
  · exact viaGrid grid9 hc (unit_ok c) (hl 34 (by decide)) ht hu
  · exact viaGrid grid10 hc (unit_ok c) (hl 36 (by decide)) ht hu
  · exact viaGrid grid11 hc (unit_ok c) (hl 38 (by decide)) ht hu

lemma small {c m k : ℕ} (hc : 0 < c) (hk : 3 ≤ k) (hk' : k ≤ 11)
    (hl : Above k m) (hu : m ≤ 100*k) : Sol k (c*m) := by
  by_cases h3 : k=3
  · subst k
    exact three hc (hl 18 (by decide)) hu
  by_cases h4 : k=4
  · subst k
    exact four hc (hl 21 (by decide)) hu
  have hk5 : 5 ≤ k := by omega
  by_cases ht : 3 ∣ c → 50 ≤ m
  · exact medium hc hk5 hk' hl hu ht
  push Not at ht
  obtain ⟨v,hv⟩ := ht.1
  have hlow : 18 < m := hl 18 (by
    have le := Nat.mul_le_mul_left 18 (show 18+1-k ≤ 14 by omega)
    omega)
  rw [show c*m=v*(3*m) by rw [hv]; ring]
  apply medium (by omega) hk5 hk' _ (by omega) (by omega)
  intro a ha
  exact lt_of_lt_of_le (hl a ha) (by omega)

end TotientBlocks

namespace TotientBlocks

/- For k ≥ 13 each parity admits four overlapping intervals with
fixed average exponent a+δ, for a=1,...,4. Four extra powers of two
preserve this average. Two choices of their sum extend the interval
in both directions, provided the resulting intervals overlap or touch. -/

def Zone (c δ k a L U : ℕ) := ∀ m : ℕ, L ≤ m → m ≤ U → Band c δ k a m

def cost (x y z w : ℕ) := 2^(x+1)+2^(y+1)+2^(z+1)+2^(w+1)

lemma extend {c δ k a m : ℕ} (hd : Double c δ) (hl : Band c δ k a m)
    (x y z w : ℕ) (hs : x+y+z+w=4*a) :
    Band c δ (k+4) a (cost x y z w+m) := by
  unfold Band at *
  have h := push (binaryAtom hd (x+1)) (push (binaryAtom hd (y+1))
    (push (binaryAtom hd (z+1)) (push (binaryAtom hd (w+1)) hl)))
  have eq : (k+4)*(a+δ)=x+δ+(y+δ+(z+δ+(w+δ+k*(a+δ)))) := by
    rw [Nat.add_mul k]
    omega
  simpa only [twos,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,eq,cost,Nat.mul_zero,
    Nat.zero_add,Nat.add_assoc] using h

lemma advance {c δ k a L U L' U' : ℕ} (hd : Double c δ) (hz : Zone c δ k a L U)
    (x y z w d D : ℕ) (hs : x+y+z+w=4*a)
    (hlo : cost a a a a=d) (hhi : cost x y z w=D)
    (gap : L+D ≤ U+d+1) (lo : L+d ≤ L') (hi : U' ≤ U+D) :
    Zone c δ (k+4) a L' U' := by
  intro m ml mu
  by_cases small : m ≤ U+d
  · have h := extend hd (hz (m-d) (by omega) (by omega)) a a a a (by omega)
    rw [hlo,Nat.add_sub_of_le (by omega : d ≤ m)] at h
    exact h
  · have h := extend hd (hz (m-D) (by omega) (by omega)) x y z w hs
    rw [hhi,Nat.add_sub_of_le (by omega : D ≤ m)] at h
    exact h

def top (k : ℕ) :=
  if k < 17 then 3840 else if k < 21 then 5912 else 10028+8208*((k-21)/4)

def Wide (c δ k : ℕ) :=
  Zone c δ k 1 (4*k+4) (8*k+24) ∧
  Zone c δ k 2 (8*k+24) (16*k+112) ∧
  Zone c δ k 3 (16*k+112) (32*k+608) ∧
  Zone c δ k 4 (32*k+608) (top k)

set_option maxHeartbeats 1000000 in
lemma advanceFour {c δ k : ℕ} (hd : Double c δ) (hk : 13 ≤ k)
    (hw : Wide c δ k) : Wide c δ (k+4) := by
  obtain ⟨h1,h2,h3,h4⟩ := hw
  refine ⟨?_,?_,?_,?_⟩
  · apply advance hd h1 0 0 0 4 16 38 (by decide) (by decide) (by decide) <;> omega
  · apply advance hd h2 0 0 3 5 32 84 (by decide) (by decide) (by decide) <;> omega
  · apply advance hd h3 0 1 5 6 64 198 (by decide) (by decide) (by decide) <;> omega
  · by_cases h : k < 17
    · apply advance hd h4 10 2 2 2 128 2072 (by decide) (by decide) (by decide) <;>
        (first | omega | (unfold top; split_ifs <;> omega))
    by_cases h' : k < 21
    · apply advance hd h4 11 1 2 2 128 4116 (by decide) (by decide) (by decide) <;>
        (first | omega | (unfold top; split_ifs <;> omega))
    · apply advance hd h4 12 1 1 2 128 8208 (by decide) (by decide) (by decide) <;>
        (first | omega | (unfold top; split_ifs <;> omega))

def Seeds (k δ : ℕ) :=
  Base k δ 1 7 128 7 (4*k+4) (8*k+24) ∧
  Base k δ 2 7 128 7 (8*k+24) (16*k+112) ∧
  Base k δ 3 9 512 9 (16*k+112) (32*k+608) ∧
  Base k δ 4 11 2048 11 (32*k+608) (top k)

instance (k δ : ℕ) : Decidable (Seeds k δ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma seeds {k δ : ℕ} (hk : 13 ≤ k) (hk' : k ≤ 16) (hd : δ ≤ 1) : Seeds k δ := by
  interval_cases k <;> interval_cases δ <;> decide +kernel

lemma allWide {c δ k : ℕ} (hd : Double c δ) (hle : δ ≤ 1) (hk : 13 ≤ k) :
    Wide c δ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 16
    · obtain ⟨h1,h2,h3,h4⟩ := seeds hk small hle
      exact ⟨fun _ => base hd h1,fun _ => base hd h2,fun _ => base hd h3,
        fun _ => base hd h4⟩
    · have h := advanceFour hd (k:=k-4) (by omega) (ih (k-4) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 4 ≤ k)] at h

lemma fromWide {c δ k m : ℕ} (hc : 0 < c) (hd : Double c δ) (hle : δ ≤ 1)
    (hk : 13 ≤ k) (hl : 4*k+4 ≤ m) (hu : m ≤ top k) : Sol k (c*m) := by
  obtain ⟨h1,h2,h3,h4⟩ := allWide hd hle hk
  by_cases h : m ≤ 8*k+24
  · exact finish hc (h1 m hl h)
  by_cases h' : m ≤ 16*k+112
  · exact finish hc (h2 m (by omega) h')
  by_cases h'' : m ≤ 32*k+608
  · exact finish hc (h3 m (by omega) h'')
  exact finish hc (h4 m (by omega) hu)

end TotientBlocks

namespace TotientBlocks

open OMA.R_oeis_a233386_R1_H2_R1

lemma quadratic {k : ℕ} (hk : 13 ≤ k) (hu : k ≤ 142) :
    (4*k+3)*(3*k+4) ≤ top k := by
  unfold top
  split_ifs with h h'
  · nlinarith
  · nlinarith
  · have le : 10028+2052*k ≤ 2052*24+(10028+8208*((k-21)/4)) := by omega
    by_cases cut : k ≤ 24
    · have hq : (4*k+3)*(3*k+4) ≤ 10028 := by nlinarith
      omega
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 24 ≤ k by omega)
      subst k
      nlinarith [Nat.mul_le_mul_left v hu]

lemma expRoom (j : ℕ) (hj : 20 ≤ j) :
    (4*(7*j+6)+3)*(3*(7*j+6)+4) < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_self_le_mul_self hj]

/-- Every positive multiple works throughout a quadratic interval. -/
lemma quadraticRange {c k m : ℕ} (hc : 0 < c) (hk : 12 ≤ k) (hl : 4*k+4 ≤ m)
    (hu : m ≤ (4*k+3)*(3*k+4)) : Sol k (c*m) := by
  by_cases h12 : k=12
  · subst k
    exact viaGrid grid12 hc (unit_ok c) hl (fun _ => hl) (by omega)
  have hk' : 13 ≤ k := by omega
  by_cases short : m ≤ top k
  · rcases parity c with ⟨hd,_⟩|⟨hd,_⟩
    · exact fromWide hc hd (by decide) hk' hl short
    · exact fromWide hc hd (by decide) hk' hl short
  have large : 143 ≤ k := by
    by_contra! h
    exact short (hu.trans (quadratic hk' (by omega)))
  have long : 100*k < m := by unfold top at short; split_ifs at short <;> omega
  let b := (k+67)/69
  have slots : 40*b ≤ k := by unfold b; omega
  have paid : 354*b ≤ m := by unfold b; omega
  have room : k-40*b ≤ m-354*b := by unfold b; omega
  have enough : k-1 ≤ 69*b := by unfold b; omega
  have extra : k/7 ≤ k-40*b := by unfold b; omega
  have reach : m-354*b < 2^(k-40*b) := by
    have step := Nat.mul_le_mul (show 4*k+3 ≤ 4*(7*(k/7)+6)+3 by omega)
      (show 3*k+4 ≤ 3*(7*(k/7)+6)+4 by omega)
    calc
      _ ≤ m := Nat.sub_le _ _
      _ ≤ _ := hu.trans step
      _ < _ := expRoom (k/7) (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) extra
  exact binary_dilates (by omega) hc (by unfold b; omega) slots paid room reach enough

/-- A crossing of the linear threshold by a factor p suffices. This does
not require primality of p, a bound on k, or a condition on the other
prime factors of n. -/
lemma crossing {k n d p : ℕ} (hk : 3 ≤ k) (hn : 0 < n) (hd : d ≤ 100*k)
    (hp : p+k ≤ d+1) (hlt : 100*k < d*p) (hdiv : d*p ∣ n) : Sol k n := by
  have dv : d ∣ n := dvd_trans (dvd_mul_right _ _) hdiv
  by_cases tiny : k ≤ 11
  · have above : Above k d := by
      intro a ha
      by_contra! bad
      have h := Nat.mul_le_mul bad (show p ≤ a+1-k by omega)
      omega
    exact switch hn dv (fun _ hc => small hc hk tiny above hd)
  by_cases high : 4*k+4 ≤ d
  · have h : d ≤ (4*k+3)*(3*k+4) := by nlinarith
    exact switch hn dv (fun _ hc => quadraticRange hc (by omega) high h)
  · have h := Nat.mul_le_mul (show d ≤ 4*k+3 by omega) (show p ≤ 3*k+4 by omega)
    exact switch hn hdiv (fun _ hc => quadraticRange hc (by omega) (by omega) h)

end TotientBlocks

theorem OMA.solution : OMA.R_oeis_a233386_R1_H2_R1_H2_R1.H1 := by
  intro k n d p hk _ hn _ hd _ hp hlt hdiv
  exact TotientBlocks.crossing hk (by omega) hd hp hlt hdiv
