import OMAStatements.S_mo_352180
namespace OMA.S_mo_352180.Links
open Finset
open scoped Classical

theorem Surf.rev (S : Surf) {a b c : S.V} (h : S.tri a b c) : ∃ d, S.tri b a d := by
  obtain ⟨s, _, _, ht⟩ := S.star a
  obtain ⟨i, rfl, rfl⟩ := (ht b c).mp h
  exact ⟨s (i-1), S.rot (S.rot ((ht _ _).mpr ⟨i-1,rfl,by simp⟩))⟩

theorem Surf.dist (S : Surf) {a b c : S.V} (h : S.tri a b c) : a ≠ b := by
  obtain ⟨s, hs, _, ht⟩ := S.star a
  obtain ⟨i, rfl, _⟩ := (ht b c).mp h
  exact (hs i).symm

/- A non-exact binary cocycle gives a connected double cover.
   If a reachable set misses a vertex, it selects one sheet over each
   vertex and thus supplies a potential for the cocycle. -/

def weight (n : ℕ) : ℕ := if 7 ≤ n then 1 else 0
def high (S : Surf) := ∑ a : S.V, weight (S.deg a)

private theorem doubleSurf (S : Surf) (h : curv S = 0)
    (f : S.V → S.V → ZMod 2)
    (sym : ∀ a b c, S.tri a b c → f a b = f b a)
    (add : ∀ a b c, S.tri a b c → f a b + f b c = f a c)
    (nontriv : ¬ ∃ g : S.V → ZMod 2, ∀ a b c, S.tri a b c → f a b = g b - g a) :
    ∃ T : Surf, curv T = 0 ∧ high T = 2 * high S ∧ ∀ b, ∃ a, T.deg b = S.deg a := by
  let R := fun x y z : S.V × ZMod 2 =>
    S.tri x.1 y.1 z.1 ∧ y.2 = x.2 + f x.1 y.1 ∧ z.2 = x.2 + f x.1 z.1
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  let T : Surf := {
    V := S.V × ZMod 2
    tri := R
    rot := by
      rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩ ⟨ht,hj,hk⟩
      change S.tri a b c at ht
      change j = i + f a b at hj
      change k = i + f a c at hk
      refine ⟨S.rot ht, ?_, ?_⟩
      · change k = j + f b c
        rw [hk, hj, add_assoc, add a b c ht]
      · change i = j + f b a
        rw [hj, add_assoc, ← sym a b c ht, two, add_zero]
    unique := by
      intro a b c d hc hd
      have eq := S.unique hc.1 hd.1
      exact Prod.ext eq (hc.2.2.trans (by rw [eq, hd.2.2]))
    deg := fun x => S.deg x.1
    low := fun x => S.low x.1
    star := by
      intro x
      obtain ⟨s,hn,he,ht⟩ := S.star x.1
      refine ⟨fun i => (s i, x.2 + f x.1 (s i)), fun i eq => hn i (congrArg Prod.fst eq), ?_, ?_⟩
      · intro i j
        rw [← he]
        exact ⟨fun eq => congrArg Prod.fst eq, fun eq => by simp only [eq]⟩
      · intro b c
        constructor
        · rintro ⟨ht',hb,hc⟩
          obtain ⟨i,hi,hj⟩ := (ht _ _).mp ht'
          exact ⟨i, Prod.ext hi (by simp [hi,hb]), Prod.ext hj (by simp [hj,hc])⟩
        · rintro ⟨i,rfl,rfl⟩
          exact ⟨(ht _ _).mpr ⟨i,rfl,rfl⟩,rfl,rfl⟩
    conn := by
      intro p hp x y hx
      have push (a b c) (t : S.tri a b c) (i) (hi : p (a,i)) : p (b,i + f a b) :=
        hp (a,i) (b,i + f a b) (c,i + f a c) ⟨t,rfl,rfl⟩ hi
      have sur : ∀ a, ∃ i, p (a,i) := by
        intro a
        refine S.conn (fun b => ∃ i, p (b,i)) ?_ x.1 a ⟨x.2,hx⟩
        rintro b c d t ⟨i,hi⟩
        exact ⟨_,push b c d t i hi⟩
      choose g hg using sur
      by_contra bad
      apply nontriv
      refine ⟨g, fun a b c t => ?_⟩
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm]
      by_contra diff
      have allb : ∀ i, p (b,i) := by
        intro i
        have opts : ∀ u v w : ZMod 2, u ≠ v → w = u ∨ w = v := by decide
        rcases opts _ _ i diff with hi | hi
        · rw [hi]; exact push a b c t _ (hg a)
        · rw [hi]; exact hg b
      apply bad
      refine S.conn (fun d => ∀ i, p (d,i)) ?_ b y.1 allb y.2
      intro u v w ht hu j
      simpa using push u v w ht (j - f u v) (hu _)
  }
  refine ⟨T, ?_, ?_, fun b => ⟨b.1,rfl⟩⟩
  · change (∑ a : S.V × ZMod 2, (6 - (S.deg a.1 : ℤ))) = 0
    unfold curv at h
    rw [Fintype.sum_prod_type_right]
    simp [h]
  · change (∑ a : S.V × ZMod 2, weight (S.deg a.1)) = _
    rw [Fintype.sum_prod_type_right]
    simp [high, ZMod.card]

/- For each n ≥ 7, use the component of [(1,0)] in the modular triangulation.
   A determinant-one frame x,y gives the oriented face [x],[y],[y-x]. -/
namespace Regular

variable {n : ℕ}
abbrev Vec (n : ℕ) := ZMod n × ZMod n
abbrev Pt (n : ℕ) := Set (Vec n)
def cl (x : Vec n) : Pt n := {x, -x}
def det (x y : Vec n) : ZMod n := x.1 * y.2 - x.2 * y.1
def T (a b c : Pt n) : Prop :=
  ∃ x y : Vec n, det x y = 1 ∧ cl x = a ∧ cl y = b ∧ cl (y-x) = c

lemma cl_neg (x : Vec n) : cl (-x) = cl x := by
  unfold cl
  rw [neg_neg, Set.pair_comm]

lemma signs {x y : Vec n} (h : cl x = cl y) : x = y ∨ x = -y := by
  have hx : x ∈ cl y := h ▸ (show x ∈ cl x by simp [cl])
  simpa [cl] using hx

lemma rot {a b c : Pt n} (h : T a b c) : T b c a := by
  obtain ⟨x,y,hxy,rfl,rfl,rfl⟩ := h
  refine ⟨y,y-x,?_,rfl,rfl,?_⟩
  · unfold det at *
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination hxy
  · rw [show y - x - y = -x by abel, cl_neg]

lemma orient {x : Vec n} {b c : Pt n} (h : T (cl x) b c) :
    ∃ y, det x y = 1 ∧ cl y = b ∧ cl (y-x) = c := by
  obtain ⟨z,y,hy,hz,rfl,rfl⟩ := h
  rcases signs hz with rfl | he
  · exact ⟨y,hy,rfl,rfl⟩
  · subst z
    refine ⟨-y,?_,cl_neg _,?_⟩
    · simp only [det, Prod.fst_neg, Prod.snd_neg] at *
      linear_combination hy
    · rw [show -y - x = -(y - -x) by abel, cl_neg]

lemma same (hn : 7 ≤ n) {x y z : Vec n} (hy : det x y = 1)
    (hz : det x z = 1) (h : cl y = cl z) : y = z := by
  rcases signs h with e|e
  · exact e
  subst y
  have bad : ((2 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_two]
    simp only [det, Prod.fst_neg, Prod.snd_neg] at hy hz
    linear_combination -hy - hz
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
  omega

lemma uniq (hn : 7 ≤ n) {a b c d : Pt n} (h : T a b c) (k : T a b d) : c = d := by
  obtain ⟨x,y,hy,rfl,rfl,rfl⟩ := h
  obtain ⟨z,hz,hzy,rfl⟩ := orient k
  rw [same hn hz hy hzy]

def shift (x y : Vec n) (t : ZMod n) : Vec n :=
  (y.1 - t*x.1, y.2 - t*x.2)

lemma det_shift {x y : Vec n} (h : det x y = 1) (t : ZMod n) :
    det x (shift x y t) = 1 := by
  simp only [det, shift] at *
  linear_combination h

lemma read_shift {x y : Vec n} (h : det x y = 1) (t : ZMod n) :
    det y (shift x y t) = t := by
  simp only [det, shift] at *
  linear_combination t*h

lemma span_pair {x y z : Vec n} (h : det x y = 1) (k : det x z = 1) :
    z = shift x y (det y z) := by
  apply Prod.ext
  · simp only [det, shift] at *
    linear_combination -z.1 * h + y.1 * k
  · simp only [det, shift] at *
    linear_combination -z.2 * h + y.2 * k

lemma next_shift (x y : Vec n) (i : ℤ) :
    shift x y ((↑(i+1) : ZMod n)) = shift x y i - x := by
  apply Prod.ext <;> simp [shift] <;> ring

def origin (n : ℕ) : Pt n := cl (1,0)
def reach (a : Pt n) : Prop :=
  ∀ q : Pt n → Prop, (∀ u v w, T u v w → q u → q v) → q (origin n) → q a
lemma initial (n : ℕ) : reach (origin n) := fun _ _ h => h
lemma step {a b c : Pt n} (ha : reach a) (h : T a b c) : reach b :=
  fun q f e => f _ _ _ h (ha q f e)

lemma primitive {a : Pt n} (ha : reach a) : ∃ x y : Vec n, det x y = 1 ∧ cl x = a := by
  refine ha (fun u => ∃ x y : Vec n, det x y = 1 ∧ cl x = u) ?_ ?_
  · intro u v w h _
    obtain ⟨x,y,hxy,hx,_⟩ := rot h
    exact ⟨x,y,hxy,hx⟩
  · exact ⟨(1,0),(0,1),by simp [det],rfl⟩

abbrev Carrier (n : ℕ) := {a : Pt n // reach a}
lemma connected (p : Carrier n → Prop)
    (f : ∀ a b c : Carrier n, T a.val b.val c.val → p a → p b)
    (a b : Carrier n) (h : p a) : p b := by
  let q : Pt n → Prop := fun u => ∃ hu : reach u, p ⟨u,hu⟩
  have forward : ∀ u v w, T u v w → q u → q v := by
    rintro u v w ht ⟨hu,hp⟩
    have hv := step hu ht
    have hw := step hv (rot ht)
    exact ⟨hv, f ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ht hp⟩
  have start : q (origin n) := by
    by_contra hn
    have neg := a.property (fun u => ¬ q u)
      (fun u v w ht hu hv => hu (forward w u v (rot (rot ht)) (forward v w u (rot ht) hv))) hn
    exact neg ⟨a.property,h⟩
  obtain ⟨_,hp⟩ := b.property q forward start
  exact hp

lemma star (hn : 7 ≤ n) (a : Carrier n) :
    ∃ s : ℤ → Carrier n, (∀ i, s i ≠ a) ∧
      (∀ i j, s i = s j ↔ (i : ZMod n) = (j : ZMod n)) ∧
      (∀ b c : Carrier n, T a.val b.val c.val ↔ ∃ i, s i = b ∧ s (i+1) = c) := by
  obtain ⟨x,y,hxy,hx⟩ := primitive a.property
  let z : ℤ → Vec n := fun i => shift x y i
  have hz (i : ℤ) : det x (z i) = 1 := det_shift hxy _
  have ht (i : ℤ) : T a.val (cl (z i)) (cl (z (i+1))) :=
    ⟨x,z i,hz i,hx,rfl,congrArg cl (next_shift x y i).symm⟩
  let s : ℤ → Carrier n := fun i => ⟨cl (z i),step a.property (ht i)⟩
  refine ⟨s,?_,?_,?_⟩
  · intro i hi
    have he : cl (z i) = cl x := (congrArg Subtype.val hi).trans hx.symm
    have h := hz i
    have bad : (1 : ZMod n) = 0 := by
      rw [← h]
      rcases signs he with e|e <;> rw [e] <;> simp [det, mul_comm]
    have := Nat.le_of_dvd (by decide : 0 < 1)
      ((ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using bad))
    omega
  · intro i j
    constructor
    · intro e
      have he := same hn (hz i) (hz j) (congrArg Subtype.val e)
      exact (read_shift hxy (i : ZMod n)).symm.trans
        ((congrArg (det y) he).trans (read_shift hxy (j : ZMod n)))
    · intro e
      apply Subtype.ext
      change cl (shift x y i) = cl (shift x y j)
      rw [e]
  · intro b c
    constructor
    · intro h
      have h' := h
      rw [← hx] at h'
      obtain ⟨u,hu,hb,_⟩ := orient h'
      obtain ⟨i,hi⟩ := ZMod.intCast_surjective (det y u)
      have he : s i = b := by
        apply Subtype.ext
        change cl (shift x y i) = b.val
        rw [hi, ← span_pair hxy hu, hb]
      refine ⟨i,he,Subtype.ext ?_⟩
      rw [← he] at h
      exact uniq hn (ht i) h
    · rintro ⟨i,rfl,rfl⟩
      exact ht i
end Regular

theorem regular (n : ℕ) (hn : 7 ≤ n) : ∃ S : Surf, ∀ a, S.deg a = n := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Nonempty (Regular.Carrier n) := ⟨⟨_,Regular.initial n⟩⟩
  let S : Surf := {
    V := Regular.Carrier n
    tri := fun a b c => Regular.T a.val b.val c.val
    rot := fun h => Regular.rot h
    unique := fun h k => Subtype.ext (Regular.uniq hn h k)
    deg := fun _ => n
    low := fun _ => by omega
    star := Regular.star hn
    conn := Regular.connected }
  exact ⟨S, fun _ => rfl⟩

/- Subdivide every edge at once. The new vertices are unordered edges. -/

namespace Midpoint
variable {S : Surf}

abbrev Edge (S : Surf) :=
  {e : Sym2 S.V // ∃ a b c, S.tri a b c ∧ e = s(a,b)}
abbrev X (S : Surf) := S.V ⊕ Edge S
def m {a b c : S.V} (h : S.tri a b c) : X S :=
  .inr ⟨s(a,b), a,b,c,h,rfl⟩

lemma meq {a b c d e f : S.V} (h : S.tri a b c) (k : S.tri d e f) :
    m h = m k ↔ (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  simp only [m, Sum.inr.injEq, Subtype.mk.injEq, Sym2.eq_iff]

def tri (x y z : X S) : Prop :=
  ∃ (a b c : S.V) (h : S.tri a b c),
    (x = .inl a ∧ y = m h ∧ z = m (S.rot (S.rot h))) ∨
    (x = m h ∧ ((y = m (S.rot (S.rot h)) ∧ z = .inl a) ∨
                (y = .inl b ∧ z = m (S.rot h)) ∨
                (y = m (S.rot h) ∧ z = m (S.rot (S.rot h)))))

lemma corner {a b c : S.V} (h : S.tri a b c) :
    tri (.inl a) (m h) (m (S.rot (S.rot h))) :=
  ⟨a,b,c,h,Or.inl ⟨rfl,rfl,rfl⟩⟩

lemma rot {x y z : X S} (t : tri x y z) : tri y z x := by
  rcases t with ⟨a,b,c,h, ⟨rfl,rfl,rfl⟩ | ⟨rfl, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩⟩
  · exact ⟨a,b,c,h,Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
  · exact ⟨c,a,b,S.rot (S.rot h),Or.inr ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
  · exact corner (S.rot h)
  · exact ⟨b,c,a,S.rot h,Or.inr ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩

def deg : X S → ℕ := Sum.elim S.deg (fun _ => 6)

def Chart (x : X S) : Prop :=
  ∃ s : ℤ → X S, (∀ i, s i ≠ x) ∧
    (∀ i j, s i = s j ↔ (i : ZMod (deg x)) = (j : ZMod (deg x))) ∧
    (∀ b c, tri x b c ↔ ∃ i, s i = b ∧ s (i+1) = c)

lemma oldChart (a : S.V) : Chart (S := S) (.inl a) := by
  obtain ⟨s,hn,hi,ht⟩ := S.star a
  have H : ∀ i, S.tri a (s i) (s (i+1)) := fun i =>
    (ht _ _).mpr ⟨i,rfl,rfl⟩
  have swap (i : ℤ) : m (S.rot (S.rot (H i))) = m (H (i+1)) :=
    (meq _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  refine ⟨fun i => m (H i), fun i => by simp [m], ?_, ?_⟩
  · intro i j
    rw [meq]
    simp only [true_and, hn, and_false, or_false]
    exact hi i j
  · intro y z
    constructor
    · rintro ⟨u,b,c,h,⟨e,rfl,rfl⟩ | ⟨e,_⟩⟩
      · cases Sum.inl.inj e
        obtain ⟨i,rfl,rfl⟩ := (ht _ _).mp h
        exact ⟨i,rfl,(swap i).symm⟩
      · cases e
    · rintro ⟨i,rfl,rfl⟩
      change tri (.inl a) (m (H i)) (m (H (i+1)))
      rw [← swap i]
      exact corner (H i)

lemma opposite {a b c d : S.V} (h : S.tri a b c) (k : S.tri b a d) : c ≠ d := by
  rintro rfl
  obtain ⟨s,_,hi,ht⟩ := S.star a
  obtain ⟨i,ib,ic⟩ := (ht _ _).mp h
  obtain ⟨j,jc,jb⟩ := (ht _ _).mp (S.rot k)
  have h₁ := (hi i (j+1)).mp (ib.trans jb.symm)
  have h₂ := (hi (i+1) j).mp (ic.trans jc.symm)
  push_cast at h₁ h₂
  have hz : (↑(2 : ℕ) : ZMod (S.deg a)) = 0 := by
    push_cast
    linear_combination -h₁ + h₂
  have hl := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have := S.low a
  omega

def hex {a b c d : S.V} (h : S.tri a b c) (k : S.tri b a d) : ZMod 6 → X S :=
  ![m (S.rot (S.rot h)), .inl a, m (S.rot k), m (S.rot (S.rot k)), .inl b, m (S.rot h)]

lemma hexStep {a b c d : S.V} (h : S.tri a b c) (k : S.tri b a d)
    (y z : X S) : tri (m h) y z ↔ ∃ i : ZMod 6, hex h k i = y ∧ hex h k (i+1) = z := by
  have e : m h = m k := (meq _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  constructor
  · rintro ⟨u,v,w,t,⟨E,_⟩ | ⟨E,p⟩⟩
    · cases E
    rcases (meq _ _).mp E with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases S.unique h t
      rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨4,rfl,rfl⟩
      · exact ⟨5,rfl,rfl⟩
    · cases S.unique k t
      rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨3,rfl,rfl⟩
      · exact ⟨1,rfl,rfl⟩
      · exact ⟨2,rfl,rfl⟩
  · rintro ⟨i,rfl,rfl⟩
    change Fin 6 at i
    fin_cases i
    · exact rot (corner h)
    · exact ⟨b,a,d,k,Or.inr ⟨e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨b,a,d,k,Or.inr ⟨e,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨b,a,d,k,Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨a,b,c,h,Or.inr ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨a,b,c,h,Or.inr ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩

set_option maxHeartbeats 2800000 in
lemma newChart {a b c : S.V} (h : S.tri a b c) : Chart (m h) := by
  obtain ⟨d,k⟩ := S.rev h
  have ab := S.dist h
  have bc := S.dist (S.rot h)
  have ca := S.dist (S.rot (S.rot h))
  have ad := S.dist (S.rot k)
  have db := S.dist (S.rot (S.rot k))
  have cd := opposite h k
  have away : ∀ i : ZMod 6, hex h k i ≠ m h := by
    intro i
    change Fin 6 at i
    fin_cases i <;> simp [hex, m, ab, ab.symm, bc.symm, ca, ad.symm, db]
  have inj : Function.Injective (hex h k) := by
    intro i j
    change Fin 6 at i j
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl |
      simp [hex, m, ab, ab.symm, bc, bc.symm, ca, ca.symm,
        ad, ad.symm, db, db.symm, cd, cd.symm]
  refine ⟨fun i => hex h k (i : ZMod 6), fun i => away _, fun i j => inj.eq_iff, ?_⟩
  intro y z
  dsimp only
  rw [hexStep h k]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨(ZMod.cast i : ℤ), by rw [ZMod.intCast_zmod_cast], by rw [Int.cast_add, Int.cast_one,
      ZMod.intCast_zmod_cast]⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,rfl,by rw [Int.cast_add, Int.cast_one]⟩

lemma chart (x : X S) : Chart x := by
  rcases x with a | ⟨e,a,b,c,h,rfl⟩
  · exact oldChart a
  · exact newChart h

lemma connected (p : X S → Prop) (step : ∀ x y z, tri x y z → p x → p y)
    (x y : X S) (px : p x) : p y := by
  have mb {a b c : S.V} (h : S.tri a b c) : p (m h) → p (.inl b) :=
    step _ _ _ (rot (rot (corner (S.rot h))))
  have am {a b c : S.V} (h : S.tri a b c) : p (.inl a) → p (m h) :=
    step _ _ _ (corner h)
  have src : ∃ a, p (.inl a) := by
    rcases x with a | ⟨e,a,b,c,h,rfl⟩
    · exact ⟨a,px⟩
    · exact ⟨b,mb h px⟩
  obtain ⟨u,hu⟩ := src
  have allOld (b : S.V) : p (.inl b) :=
    S.conn (fun a => p (.inl a)) (fun _ _ _ h ha => mb h (am h ha)) u b hu
  rcases y with a | ⟨e,a,b,c,h,rfl⟩
  · exact allOld a
  · exact am h (allOld a)

noncomputable def surf (S : Surf) : Surf where
  V := X S
  tri := tri
  rot := rot
  unique := by
    intro x y z w h k
    obtain ⟨s,_,hi,ht⟩ := chart x
    obtain ⟨i,iy,iz⟩ := (ht _ _).mp h
    obtain ⟨j,jy,jw⟩ := (ht _ _).mp k
    have hij := (hi i j).mp (iy.trans jy.symm)
    exact iz.symm.trans (((hi (i+1) (j+1)).mpr (by rw [Int.cast_add,Int.cast_add,hij])).trans jw)
  deg := deg
  low := by
    rintro (a|e)
    · exact S.low a
    · exact (by decide : 3 ≤ 6)
  star := chart
  conn := connected

end Midpoint

open Midpoint in
theorem subdiv (S : Surf) : ∃ T : Surf, curv T = curv S ∧ Fintype.card S.V < Fintype.card T.V ∧
    ∀ b, T.deg b = 6 ∨ ∃ a, T.deg b = S.deg a := by
  refine ⟨surf S, ?_, ?_, ?_⟩
  · change (∑ x : S.V ⊕ Edge S, (6 - (Midpoint.deg (S := S) x : ℤ))) = curv S
    rw [Fintype.sum_sum_type]
    simp [Midpoint.deg,curv]
  · let a : S.V := Classical.arbitrary _
    obtain ⟨s,_,_,ht⟩ := S.star a
    have he : Nonempty (Edge S) :=
      ⟨⟨s(a,s 0),a,s 0,s (0+1),(ht _ _).mpr ⟨0,rfl,rfl⟩,rfl⟩⟩
    change Fintype.card S.V < Fintype.card (S.V ⊕ Edge S)
    rw [Fintype.card_sum]
    exact Nat.lt_add_of_pos_right (Fintype.card_pos)
  · rintro (a|e)
    · exact Or.inr ⟨a,rfl⟩
    · exact Or.inl rfl

/- On a triangulated torus the edge and face constraints on dart labels
   leave at least V dimensions, while potentials give at most V-1. -/
namespace Cochains

open Module
noncomputable section

/-- Representatives for the orbits of an involution without fixed points. -/
private theorem pairs {D : Type} [Fintype D] (r : D → D)
    (rr : ∀ d, r (r d) = d) (hne : ∀ d, d ≠ r d) :
    ∃ E : Finset D, 2 * E.card = Fintype.card D ∧ ∀ d, d ∈ E ∨ r d ∈ E := by
  let := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  let g : D → ℕ := fun d => if d < r d then 1 else 0
  let e : D ≃ D := ⟨r, r, rr, rr⟩
  refine ⟨univ.filter (fun d => d < r d), ?_, ?_⟩
  · have h : ∀ d, g d + g (r d) = 1 := by
      intro d
      rcases lt_or_gt_of_ne (hne d) with h | h <;> simp [g, rr, h, not_lt.mpr h.le]
    have hs := sum_congr (show (univ : Finset D) = univ from rfl) (fun d _ => h d)
    have he : ∑ d, g (r d) = ∑ d, g d := Equiv.sum_comp e g
    rw [sum_add_distrib, he, ← two_mul] at hs
    simpa [g] using hs
  · intro d
    simpa only [mem_filter, mem_univ, true_and, rr] using
      (lt_or_gt_of_ne (hne d))

/-- Representatives for the orbits of a free cyclic action of order three. -/
private theorem triples {D : Type} [Fintype D] (r : D → D)
    (rr : ∀ d, r (r (r d)) = d) (hne : ∀ d, d ≠ r d) :
    ∃ F : Finset D, 3 * F.card = Fintype.card D ∧
      ∀ d, d ∈ F ∨ r d ∈ F ∨ r (r d) ∈ F := by
  let := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  let g : D → ℕ := fun d => if d < r d ∧ d < r (r d) then 1 else 0
  let e : D ≃ D := ⟨r, fun d => r (r d), rr, rr⟩
  have h : ∀ d, g d + g (r d) + g (r (r d)) = 1 := by
    intro d
    have h₁ := hne d
    have h₂ := hne (r d)
    have h₃ := hne (r (r d))
    rw [rr] at h₃
    simp only [g, rr]
    rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne h₂ with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne h₃ with h₃ | h₃ <;>
      first | order | simp [h₁, h₂, h₃, not_lt.mpr h₁.le, not_lt.mpr h₂.le, not_lt.mpr h₃.le]
  refine ⟨univ.filter (fun d => d < r d ∧ d < r (r d)), ?_, ?_⟩
  · have hs := sum_congr (show (univ : Finset D) = univ from rfl) (fun d _ => h d)
    have he : ∑ d, g (r d) = ∑ d, g d := Equiv.sum_comp e g
    have he' : ∑ d, g (r (r d)) = ∑ d, g d := Equiv.sum_comp e.symm g
    rw [sum_add_distrib, sum_add_distrib, he, he'] at hs
    rw [show ∀ x : ℕ, x + x + x = 3 * x from fun x => by omega] at hs
    simpa [g] using hs
  · intro d
    by_contra! hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simpa [g, hx.1, hx.2.1, hx.2.2] using h d

abbrev Dart (S : Surf) := {x : S.V × S.V × S.V // S.tri x.1 x.2.1 x.2.2}

variable (S : Surf)

def turn (d : Dart S) : Dart S := ⟨(d.val.2.1, d.val.2.2, d.val.1), S.rot d.property⟩
def flipD (d : Dart S) : Dart S :=
  ⟨(d.val.2.1, d.val.1, (S.rev d.property).choose), (S.rev d.property).choose_spec⟩

theorem flipD_sq (d : Dart S) : flipD S (flipD S d) = d := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (S.unique (flipD S (flipD S d)).property d.property))

theorem dartCount [Fintype (Dart S)] (h : curv S = 0) :
    Fintype.card (Dart S) = 6 * Fintype.card S.V := by
  classical
  let fst : Dart S → S.V := fun d => d.val.1
  have hf : ∀ a, Fintype.card {d : Dart S // fst d = a} = S.deg a := by
    intro a
    let : NeZero (S.deg a) := ⟨by have := S.low a; omega⟩
    obtain ⟨s, _, he, ht⟩ := S.star a
    let t : ZMod (S.deg a) → ℤ := ZMod.cast
    have hcast : ∀ x, (t x : ZMod (S.deg a)) = x := ZMod.intCast_rightInverse
    let k : ZMod (S.deg a) → {d : Dart S // fst d = a} := fun x =>
      ⟨⟨(a, s (t x), s (t x + 1)), (ht _ _).2 ⟨_, rfl, rfl⟩⟩, rfl⟩
    have hk : Function.Bijective k := by
      constructor
      · intro x y hxy
        have eq : s (t x) = s (t y) := congrArg (fun d => d.val.val.2.1) hxy
        simpa only [hcast] using (he _ _).mp eq
      · rintro ⟨⟨⟨b,c,d⟩,hb⟩,ha⟩
        change b = a at ha
        subst b
        obtain ⟨i, rfl, rfl⟩ := (ht c d).1 hb
        refine ⟨(i : ZMod (S.deg a)), Subtype.ext (Subtype.ext (Prod.ext rfl
          (Prod.ext ((he _ _).2 (hcast _)) ((he _ _).2 ?_))))⟩
        simp only [Int.cast_add, hcast]
    exact (Fintype.card_congr (Equiv.ofBijective k hk)).symm.trans (ZMod.card _)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv fst), Fintype.card_sigma]
  simp_rw [hf]
  unfold curv at h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have he := sub_eq_zero.mp h
  rw [mul_comm]
  exact_mod_cast he.symm

abbrev K := ZMod 2

def cob : (S.V → K) →ₗ[K] (Dart S → K) where
  toFun g d := g d.val.2.1 - g d.val.1
  map_add' := by intros; ext d; simp only [Pi.add_apply]; abel
  map_smul' := by intros; funext d; simp [mul_sub]

def constraints (E F : Finset (Dart S)) :
    (Dart S → K) →ₗ[K] ((↥E ⊕ ↥F) → K) where
  toFun z := Sum.elim (fun d => z d.val - z (flipD S d.val))
    (fun d => z d.val + z (turn S d.val) + z (turn S (turn S d.val)))
  map_add' := by
    intro x y
    funext d
    cases d <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> abel
  map_smul' := by
    intro k x
    funext d
    cases d <;> simp [mul_sub, mul_add]

theorem existsDart (h : curv S = 0) :
    ∃ z : Dart S → K, (∀ d, z d = z (flipD S d)) ∧
      (∀ d, z d + z (turn S d) + z (turn S (turn S d)) = 0) ∧
      z ∉ LinearMap.range (cob S) := by
  classical
  have hd := dartCount S h
  obtain ⟨E, hcE, hE⟩ := pairs (flipD S) (flipD_sq S)
    (fun d he => S.dist d.property (congrArg (fun x => x.val.1) he))
  obtain ⟨F, hcF, hF⟩ := triples (turn S) (fun _ => rfl)
    (fun d he => S.dist d.property (congrArg (fun x => x.val.1) he))
  let A := constraints S E F
  let B := cob S
  have hne : ¬ LinearMap.ker A ≤ LinearMap.range B := by
    intro hle
    have ha := A.finrank_range_add_finrank_ker
    have hb := B.finrank_range_add_finrank_ker
    have hu := (LinearMap.range A).finrank_le
    have hm := Submodule.finrank_mono hle
    have hp : 0 < finrank K (LinearMap.ker B) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨fun _ => 1, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
      · funext d
        exact sub_self (1 : K)
      · intro he
        let a := Classical.arbitrary S.V
        exact one_ne_zero (congrArg (fun f : LinearMap.ker B => f.val a) he)
    rw [Module.finrank_pi] at ha hb hu
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hu
    omega
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp
    (show ¬ (↑(LinearMap.ker A) : Set (Dart S → K)) ⊆ ↑(LinearMap.range B) from hne)
  have he := LinearMap.mem_ker.mp (show z ∈ LinearMap.ker A from hz)
  refine ⟨z, ?_, ?_, hz'⟩
  · have he₀ : ∀ d ∈ E, z d = z (flipD S d) :=
      fun d hd' => sub_eq_zero.mp (congrFun he (Sum.inl ⟨d, hd'⟩))
    intro d
    rcases hE d with hh | hh
    · exact he₀ d hh
    · simpa only [flipD_sq] using (he₀ _ hh).symm
  · have he₀ : ∀ d ∈ F, z d + z (turn S d) + z (turn S (turn S d)) = 0 :=
      fun d hd' => congrFun he (Sum.inr ⟨d, hd'⟩)
    intro d
    rcases hF d with hh | hh | hh
    · exact he₀ d hh
    · rw [add_assoc, add_comm]
      exact he₀ _ hh
    · rw [add_comm, ← add_assoc]
      exact he₀ _ hh

end
end Cochains

open Cochains in
theorem cocycle (S : Surf) (h : curv S = 0) :
    ∃ f : S.V → S.V → ZMod 2,
      (∀ a b c, S.tri a b c → f a b = f b a) ∧
      (∀ a b c, S.tri a b c → f a b + f b c = f a c) ∧
      ¬ ∃ g : S.V → ZMod 2, ∀ a b c, S.tri a b c → f a b = g b - g a := by
  classical
  obtain ⟨z, hsym, htri, hn⟩ := existsDart S h
  let f : S.V → S.V → ZMod 2 := fun a b =>
    if ht : ∃ c, S.tri a b c then z ⟨(a,b,ht.choose), ht.choose_spec⟩ else 0
  have hf : ∀ d : Dart S, f d.val.1 d.val.2.1 = z d := by
    rintro ⟨⟨a,b,c⟩,hh⟩
    have he : ∃ c, S.tri a b c := ⟨c, hh⟩
    change f a b = _
    unfold f
    rw [dif_pos he]
    exact congrArg z (Subtype.ext (Prod.ext rfl (Prod.ext rfl (S.unique he.choose_spec hh))))
  have hs : ∀ a b c, S.tri a b c → f a b = f b a := by
    intro a b c hh
    let d : Dart S := ⟨(a,b,c),hh⟩
    exact (hf d).trans ((hsym d).trans (hf (flipD S d)).symm)
  refine ⟨f, hs, ?_, ?_⟩
  · intro a b c hh
    let d : Dart S := ⟨(a,b,c),hh⟩
    rw [← hs c a b (S.rot (S.rot hh))]
    exact (congrArg₂ (· + ·) (hf d) (hf (turn S d))).trans
      ((CharTwo.add_eq_zero.mp (htri d)).trans (hf (turn S (turn S d))).symm)
  · rintro ⟨g, hg⟩
    apply hn
    refine ⟨g, ?_⟩
    funext d
    exact (hg _ _ _ d.property).symm.trans (hf d)

/- Without degree six the number of vertices above six is invariant.
   At the maximum allowed degree a regular triangulation is isolated. -/

private theorem near {L : Finset ℕ} (no : 6 ∉ L) {m n : ℕ}
    (hm : m ∈ L) (hn : n ∈ L) (lo : m ≤ n+1) (hi : n ≤ m+1) :
    weight m = weight n := by
  have em : m ≠ 6 := fun h => no (h ▸ hm)
  have en : n ≠ 6 := fun h => no (h ▸ hn)
  unfold weight
  split_ifs <;> omega

private theorem highSplit {L : Finset ℕ} (no : 6 ∉ L) {S T : Surf}
    (hs : OK L S) (ht : OK L T) (h : splitFace S T) : high S = high T := by
  obtain ⟨e,a,b,c,_,_,hw,hd⟩ := h
  unfold high
  rw [← Equiv.sum_comp e (fun i => weight (T.deg i)), Fintype.sum_option, hw,
      show weight 3 = 0 by decide, zero_add]
  refine sum_congr rfl fun i _ => near no (hs i) (ht _) ?_ ?_ <;>
    rw [hd] <;> split <;> omega

private theorem highStep {L : Finset ℕ} (no : 6 ∉ L) {S T : Surf}
    (h : step L S T) : high S = high T := by
  obtain ⟨hs,ht,hi|h|h|h⟩ := h
  · obtain ⟨e,_,hd⟩ := hi
    unfold high
    rw [← Equiv.sum_comp e (fun i => weight (T.deg i))]
    exact sum_congr rfl fun i _ => by rw [hd]
  · exact highSplit no hs ht h
  · exact (highSplit no ht hs h).symm
  · obtain ⟨e,a,b,c,d,_,_,_,_,_,hd⟩ := h
    unfold high
    rw [← Equiv.sum_comp e (fun i => weight (T.deg i))]
    refine sum_congr rfl fun i _ => ?_
    specialize hd i
    apply near no (hs i) (ht (e i)) <;> split_ifs at hd <;> omega

private theorem frozen {L : Finset ℕ} {n : ℕ} (hn : 7 ≤ n)
    (bound : ∀ k ∈ L, k ≤ n) {S T : Surf} (reg : ∀ a, S.deg a = n)
    (h : step L S T) : Fintype.card S.V = Fintype.card T.V ∧ ∀ b, T.deg b = n := by
  obtain ⟨_,ht,hi|h|h|h⟩ := h
  · obtain ⟨e,_,hd⟩ := hi
    refine ⟨Fintype.card_congr e, fun b => ?_⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [hd, reg]
  · obtain ⟨e,a,b,c,_,_,_,hd⟩ := h
    have ha := bound _ (ht (e (some a)))
    simp [hd,reg] at ha
  · obtain ⟨e,_,_,_,_,_,hw,_⟩ := h
    rw [reg] at hw
    omega
  · obtain ⟨e,a,b,c,d,t,_,_,_,_,hd⟩ := h
    have hc := bound _ (ht (e c))
    specialize hd c
    simp [S.dist (S.rot (S.rot t)), (S.dist (S.rot t)).symm,reg] at hd
    omega

private theorem along {L : Finset ℕ} {S T : Surf} (p : Surf → Prop)
    (hp : ∀ A B, step L A B → p A → p B) (path : Relation.ReflTransGen (step L) S T)
    (hs : p S) : p T := by
  induction path with
  | refl => exact hs
  | tail _ h ih => exact hp _ _ h ih

theorem impossible (L : Finset ℕ) (h : OrientableCase L) : False := by
  obtain ⟨rep,reach⟩ := h
  by_cases six : 6 ∈ L
  · obtain ⟨G,hG,cG⟩ := rep 2
    have big : ∃ a, 7 ≤ G.deg a := by
      by_contra! small
      have hG' : 0 ≤ curv G := sum_nonneg fun a _ => by specialize small a; omega
      norm_num at cG
      omega
    obtain ⟨a,ha⟩ := big
    have ne : L.Nonempty := ⟨_,hG a⟩
    let n := L.max' ne
    have bound : ∀ k ∈ L, k ≤ n := fun k hk => le_max' L k hk
    have hn := ha.trans (bound _ (hG a))
    obtain ⟨S,reg⟩ := regular n hn
    have hs : OK L S := fun b => by rw [reg]; exact max'_mem L ne
    obtain ⟨T,ct,lt,deg⟩ := subdiv S
    have ht : OK L T := by
      intro b
      rcases deg b with hb|⟨i,hi⟩
      · rw [hb]; exact six
      · rw [hi]; exact hs i
    have eq := along (fun U => Fintype.card S.V = Fintype.card U.V ∧ ∀ i, U.deg i = n)
      (fun A B m ha => by
        obtain ⟨he,hb⟩ := frozen hn bound ha.2 m
        exact ⟨ha.1.trans he,hb⟩) (reach S T hs ht ct.symm) ⟨rfl,reg⟩
    exact lt.ne eq.1
  · obtain ⟨S,hs,cs⟩ := rep 1
    norm_num at cs
    have big : ∃ a, 7 ≤ S.deg a := by
      by_contra! small
      have neg : 0 < curv S := by
        apply sum_pos _ univ_nonempty
        intro a _
        have hn : S.deg a ≠ 6 := fun he => six (he ▸ hs a)
        specialize small a
        omega
      omega
    obtain ⟨a,ha⟩ := big
    have pos : 0 < high S := by
      have one := single_le_sum (f := fun i => weight (S.deg i))
        (fun i _ => Nat.zero_le _) (mem_univ a)
      exact lt_of_lt_of_le (by simp [weight, ha]) one
    obtain ⟨f,sym,add,nt⟩ := cocycle S cs
    obtain ⟨T,ct,twice,deg⟩ := doubleSurf S cs f sym add nt
    have ht : OK L T := by
      intro b
      obtain ⟨i,hi⟩ := deg b
      rw [hi]
      exact hs i
    have eq := along (fun U => high S = high U)
      (fun _ _ m he => he.trans (highStep six m)) (reach S T hs ht (cs.trans ct.symm)) rfl
    omega

end OMA.S_mo_352180.Links

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352180.main) := by
  rintro ⟨⟨L,_,h,_⟩,_⟩
  exact OMA.S_mo_352180.Links.impossible L h
