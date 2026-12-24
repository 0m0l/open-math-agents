import OMAStatements.S_mo_194526
import Mathlib

/-!
# Winning the game of mutually generic columns
Source: https://mathoverflow.net/questions/194526/a-game-with-generic-filters
Credit: @Cameron-Lyons

Carry out the suggestion of Paul Larson. Mark limit points of an
unbounded auxiliary set in the initial column. Partition the rows so
each part leaves a gap before every zero of that column at a limit.
A countable fusion argument turns each future dense test into one on
the finite history. It gives a zero at a limit and enough room below
that limit to meet the test while prescribing ones on the chosen part.
In applying the result use a fresh board over the history and that part.
-/

namespace OMA.S_mo_194526

open Classical Set Function
open scoped Topology BigOperators

noncomputable section

/-! ## Initial rectangles and changes beyond the history -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

lemma reads.localize {d : Test K} {n : ℕ} (r : reads n d) : localTest d :=
  fun a x y h => r a x y (fun i _ j hj => h i j hj)

lemma finiteGen.transfer {n : ℕ} {x y : Board K} (g : finiteGen V n x)
    (e : ∀ i < n, x i = y i) : finiteGen V n y := by
  intro d hd r t
  obtain ⟨a,ha⟩ := g d hd r t
  exact ⟨a,(r a x y (fun i hi j _ => by rw [e i hi])).mp ha⟩

lemma put_here (x : Board K) (n : ℕ) (c : Col K) : put x n c n = c := by
  simp [put]

lemma put_earlier (x : Board K) {i n : ℕ} (hi : i < n) (c : Col K) :
    put x n c i = x i := by simp [put,hi.ne]

lemma put_match {x y : Board K} {n : ℕ} (e : ∀ i < n, x i = y i) (c : Col K) :
    ∀ i < n+1, put x n c i = put y n c i := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
  · rw [put_earlier _ h,put_earlier _ h,e i h]
  · rw [put_here,put_here]

def clip (a : K) (x : Board K) : Board K := fun i j => j < a ∧ x i j

lemma clip_bounded (a : K) (x : Board K) : bounded (clip a x) :=
  ⟨a,fun _ _ h hx => (not_lt.mpr h) hx.1⟩

lemma clip_agree (a : K) (x : Board K) : agree a x (clip a x) := by
  intro i j hj
  simp only [clip,hj,true_and]

end

/-! ## Closure of the ground test language -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

variable {A : Type} {p q : A → Prop}

lemma Definable.disj (hp : Definable V p) (hq : Definable V q) :
    Definable V (fun a => p a ∨ q a) := by
  have he : (fun a => p a ∨ q a) = (fun a => ¬(¬p a ∧ ¬q a)) := by
    funext a
    exact propext (by tauto)
  rw [he]
  exact .neg (.conj (.neg hp) (.neg hq))

lemma Definable.impl (hp : Definable V p) (hq : Definable V q) :
    Definable V (fun a => p a → q a) := by
  simpa only [imp_iff_not_or] using hp.neg.disj hq

lemma Definable.iff' (hp : Definable V p) (hq : Definable V q) :
    Definable V (fun a => p a ↔ q a) := by
  simpa only [iff_iff_implies_and_implies] using (hp.impl hq).conj (hq.impl hp)

lemma Definable.each {b : K × A → Prop} (hb : Definable V b) :
    Definable V (fun a => ∀ j, b (j,a)) := by
  simpa only [not_exists,not_not] using hb.neg.someK.neg

lemma Definable.arrow {P : Prop} (hp : Definable V p) :
    Definable V (fun a => P → p a) := by
  by_cases h : P
  · simpa only [h,true_implies]
  · simp only [h,false_implies]
    exact .truth

end

/-! ## Unbounded auxiliary markers -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def contextDef (V : Set (Test K)) (d : K → Board K → Board K → Prop) :=
  Definable V (fun u : K × Board K × Board K × Unit => d u.1 u.2.1 u.2.2.1)

def spike (b a : K) (_h x : Board K) := ∃ j, j < a ∧ b < j ∧ x 0 j

lemma spike_local (b : K) : sectionLocal (spike b) := by
  intro a h h' x y _ e
  exact exists_congr (fun j => and_congr_right (fun hj => and_congr_right (fun _ => e 0 j hj)))

lemma spike_def (b : K) : contextDef V (spike b) := by
  let p := fun u : K × K × Board K × Board K × Unit =>
    u.1 < u.2.1 ∧ b < u.1 ∧ u.2.2.2.1 0 u.1
  exact .someK (p := p) (.conj (.lt .top (.pop .top))
    (.conj (.bound b .top) (.entry 0 (.pop (.pop (.pop .top))) .top)))

lemma spike_dense [NoMaxOrder K] (b : K) (h : Board K) :
    denseTest (fun a x => spike b a h x) := by
  intro a x
  obtain ⟨j,hj⟩ := exists_gt (max a b)
  obtain ⟨c,hc⟩ := exists_gt j
  have ha := (le_max_left a b).trans hj.le
  refine ⟨c,(fun i k => x i k ∨ k = j),ha.trans hc.le,?_,j,hc,
    (le_max_right _ _).trans_lt hj,Or.inr rfl⟩
  intro i k hk
  simp only [ne_of_lt (hk.trans_le ha),or_false]

def marker (x : Board K) (j : K) :=
  x 1 j ∨ ∀ a, a < j → ∃ u, u < j ∧ ¬u < a ∧ x 0 u

def firstTest (d : Test K) (a : K) (_h x : Board K) :=
  d a (fun _ => marker x)

lemma marker_def (d : Test K) (hd : d ∈ V) (r : reads 1 d) :
    contextDef V (firstTest d) := by
  let f := fun u : K × Board K × Board K × Unit => u.1
  let m := fun u : K × Board K × Board K × Unit => (fun _ : ℕ => marker u.2.2.1)
  apply Definable.read (m := m) (f := f) hd r.localize .top
  intro i
  let p := fun u : K × K × K × Board K × Board K × Unit =>
    u.1 < u.2.1 → ∃ j, j < u.2.1 ∧ ¬j < u.1 ∧ u.2.2.2.2.1 0 j
  let q := fun u : K × K × K × K × Board K × Board K × Unit =>
    u.1 < u.2.2.1 ∧ ¬u.1 < u.2.1 ∧ u.2.2.2.2.2.1 0 u.1
  exact Definable.disj (.entry 1 (.pop (.pop (.pop .top))) .top)
    (.each (b := p) (.impl (.lt .top (.pop .top)) (.someK (p := q)
      (.conj (.lt .top (.pop (.pop .top)))
        (.conj (.neg (.lt .top (.pop .top)))
          (.entry 0 (.pop (.pop (.pop (.pop (.pop .top))))) .top))))))

end

/-! ## Putting ones at accumulation points preserves density -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

lemma marker_agree {x y : Board K} {j : K} (h : ∀ u < j, x 0 u ↔ y 0 u)
    (e : x 1 j ↔ y 1 j) : marker x j ↔ marker y j := by
  refine or_congr e (forall_congr' (fun a => imp_congr_right fun _ => ?_))
  exact exists_congr (fun u => and_congr_right fun hu => and_congr_right fun _ => h u hu)

lemma first_local {d : Test K} (r : reads 1 d) : sectionLocal (firstTest d) := by
  intro a _ _ x y _ h
  apply r
  exact fun i _ j hj => marker_agree (fun u hu => h 0 u (hu.trans hj)) (h 1 j hj)

lemma first_dense [NoMaxOrder K] {d : Test K} (r : reads 1 d)
    (hd : denseTest d) (g : Board K) : denseTest (fun a x => firstTest d a g x) := by
  intro a x
  obtain ⟨b,hb⟩ := exists_gt a
  obtain ⟨c,y,hc,hy,dy⟩ := hd b (fun _ => marker x)
  let z : Board K := fun i j => if j < a ∨ (i = 1 ∧ j = a) then x i j else i = 1 ∧ y 0 j
  refine ⟨c,z,hb.le.trans hc,?_,?_⟩
  · intro i j hj
    simp only [z,hj,true_or,↓reduceIte]
  apply (r c y _ ?_).mp dy
  intro i hi j _
  have hi' : i = 0 := by omega
  subst i
  by_cases hj : j ≤ a
  · refine (hy 0 j (hj.trans_lt hb)).symm.trans (marker_agree ?_ ?_)
    · intro u hu
      simp only [z,hu.trans_le hj,true_or,↓reduceIte]
    · have ha := lt_or_eq_of_le hj
      simp [z,ha]
  have hb' := lt_of_not_ge hj
  have bad : ¬(∀ e, e < j → ∃ u, u < j ∧ ¬u < e ∧ z 0 u) := by
    intro h
    obtain ⟨u,_,hn,hh⟩ := h a hb'
    simp [z,hn] at hh
  change y 0 j ↔ marker z j
  rw [marker,or_iff_left bad]
  simp [z,not_lt.mpr hb'.le,hb'.ne']

end

/-! ## Splitting a board into countably many sparse requirements -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def limitAt (d : K) := ∀ a, a < d → ∃ b, a < b ∧ b < d

def sparse (z c : Col K) := ∀ d, (∃ b, b < d) → limitAt d → ¬z d →
  ∃ a, a < d ∧ ∀ j, j < d → ¬j < a → ¬c j

def firstMove (V : Set (Test K)) (z : Col K) :=
  finiteGen V 1 (fun _ => z) ∧ ∃ s : ℕ → Col K, (∀ n, sparse z (s n)) ∧
    (∀ j, ¬z j → ∃ n, s n j)

def points (x : Board K) := ∀ b, ∃ j, b < j ∧ x 0 j

lemma pick_next [WellFoundedLT K] (x : Board K) (p : points x) :
    ∃ f : K → K, (∀ j, j < f j ∧ x 0 (f j)) ∧
      (∀ j t, j < t → x 0 t → f j ≤ t) := by
  let s := fun j => {u : K | j < u ∧ x 0 u}
  exact ⟨fun j => wellFounded_lt.min (s j) (p j),
    fun j => wellFounded_lt.min_mem (s j) (p j),
    fun j t hj ht => wellFounded_lt.min_le (s := s j) (show t ∈ s j from ⟨hj,ht⟩)⟩

lemma thin_partition [WellFoundedLT K] (ho : omegaOne K) (x : Board K) (p : points x) :
    ∃ s : ℕ → Col K, (∀ n, sparse (marker x) (s n)) ∧ (∀ j, ¬marker x j → ∃ n, s n j) := by
  obtain ⟨f,hf,low⟩ := pick_next x p
  have enc (b : K) : ∃ g : Set.Iio b → ℕ, Function.Injective g := by
    let : Countable (Set.Iio b) := ho.1 b
    exact Countable.exists_injective_nat _
  choose g hg using enc
  let color := fun j => g (f j) ⟨j,(hf j).1⟩
  have unique : ∀ i j, f i = f j → color i = color j → i = j := by
    intro i j he h
    change g (f i) ⟨i,(hf i).1⟩ = g (f j) ⟨j,(hf j).1⟩ at h
    have hc : ∀ (a b : K) (hi : i < a) (hj : j < b),
        a = b → g a ⟨i,hi⟩ = g b ⟨j,hj⟩ → i = j := by
      rintro a b hi hj rfl e
      exact congrArg Subtype.val (hg a e)
    exact hc _ _ _ _ he h
  refine ⟨fun n j => color j = n,?_,fun j _ => ⟨color j,rfl⟩⟩
  intro n d _ lim hz
  have bad := (not_or.mp hz).2
  obtain ⟨a,ha⟩ := not_forall.mp bad
  obtain ⟨had,empty⟩ := Classical.not_imp.mp ha
  have constant (j : K) (hj : j < d) (lo : ¬j < a) : f j = f a := by
    have aj := le_of_not_gt lo
    have hd : d ≤ f a := le_of_not_gt (fun h =>
      empty ⟨f a,h,not_lt.mpr (hf a).1.le,(hf a).2⟩)
    exact le_antisymm (low j _ (hj.trans_le hd) (hf a).2)
      (low a _ (aj.trans_lt (hf j).1) (hf j).2)
  by_cases he : ∃ i, i < d ∧ ¬i < a ∧ color i = n
  · obtain ⟨i,hi,ai,ci⟩ := he
    obtain ⟨b,ib,bd⟩ := lim i hi
    refine ⟨b,bd,?_⟩
    intro j hj nj cj
    have aj := (le_of_not_gt ai).trans (ib.le.trans (le_of_not_gt nj))
    exact nj ((unique i j ((constant i hi ai).trans (constant j hj (not_lt.mpr aj)).symm)
      (ci.trans cj.symm)) ▸ ib)
  · exact ⟨a,had,fun j hj aj cj => he ⟨j,hj,aj,cj⟩⟩

end

/-! ## The first column -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

lemma exists_first [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K) (hf : Fresh V) :
    ∃ z, firstMove V z := by
  let h : Board K := fun _ _ => False
  obtain ⟨x,hx⟩ := hf h
  have p : points x := by
    intro b
    obtain ⟨a,j,_,hj,hj'⟩ := hx (spike b) (spike_local b) (spike_def b) (spike_dense b h)
    exact ⟨j,hj,hj'⟩
  refine ⟨marker x,?_,thin_partition ho x p⟩
  intro d hd r t
  exact hx (firstTest d) (first_local r) (marker_def d hd r) (first_dense r t h)

end

/-! ## A test on the preceding play -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def shadow (n : ℕ) (c : K) (x z : Board K) :=
  ∀ i, i < n → ∀ j, j < c → (x i j ↔ z i j)

def reserve (n : ℕ) (b : K) (p : Col K) (a : K) (z : Board K) :=
  (∀ j, j < b → (z n j ↔ p j)) ∧ (∀ j, j < a → ¬j < b → z n j)

def ready (n : ℕ) (b : K) (p : Col K) (d : Test K) (l : K) (x : Board K) :=
  ∀ a, a < l → ∃ c, c < l ∧
    ∃ z, bounded z ∧ d c z ∧ shadow n c x z ∧ reserve n b p a z

def reflectTest (n : ℕ) (b : K) (p : Col K) (d : Test K) : Test K :=
  fun r x => ∃ l, l < r ∧ b < l ∧ limitAt l ∧ ¬x 0 l ∧ ready n b p d l x

lemma reflect_pass {n : ℕ} (hn : 0 < n) {r b : K} {p : Col K} {d : Test K} {x y : Board K}
    (e : shadow n r x y) (hx : reflectTest n b p d r x) :
    reflectTest n b p d r y := by
  obtain ⟨l,lr,bl,lim,hz,ok⟩ := hx
  refine ⟨l,lr,bl,lim,fun hh => hz ((e _ hn _ lr).mpr hh),?_⟩
  intro a ha
  obtain ⟨c,hc,z,zb,dz,sz,hp⟩ := ok a ha
  exact ⟨c,hc,z,zb,dz,fun i hi j hj =>
    (e i hi j (hj.trans (hc.trans lr))).symm.trans (sz i hi j hj),hp⟩

lemma reflect_reads {n : ℕ} (hn : 0 < n) (b : K) (p : Col K) (d : Test K) :
    reads n (reflectTest n b p d) :=
  fun _ _ _ e => ⟨reflect_pass hn e,reflect_pass hn (fun i hi j hj => (e i hi j hj).symm)⟩

end

/-! ## The reflected test has a ground code -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

variable {A : Type} {f g : A → K} {x z : A → Board K}

lemma Definable.before (b : K) (h : Var K f) : Definable V (fun u => f u < b) :=
  .param (p := fun j => j < b) b (fun _ hi => not_lt.mpr hi) h

lemma def_limit (h : Var K f) : Definable V (fun u => limitAt (f u)) := by
  let p := fun u : K × A => u.1 < f u.2 → ∃ b, u.1 < b ∧ b < f u.2
  let q := fun u : K × K × A => u.2.1 < u.1 ∧ u.1 < f u.2.2
  exact .each (b := p) (.impl (.lt .top (.pop h)) (.someK (p := q)
    (.conj (.lt (.pop .top) .top) (.lt .top (.pop (.pop h))))))

lemma def_shadow (n : ℕ) (h : Var K f) (s : Var (Board K) x) (t : Var (Board K) z) :
    Definable V (fun u => shadow n (f u) (x u) (z u)) := by
  apply Definable.allN (p := fun i u => i < n → ∀ j, j < f u → (x u i j ↔ z u i j))
  intro i
  let p := fun u : K × A => u.1 < f u.2 → (x u.2 i u.1 ↔ z u.2 i u.1)
  exact .arrow (.each (b := p) (.impl (.lt .top (.pop h)) (.iff'
    (.entry i (.pop s) .top) (.entry i (.pop t) .top))))

lemma def_reserve (n : ℕ) (b : K) (p : Col K) (hp : ∀ j, b ≤ j → ¬p j)
    (h : Var K f) (t : Var (Board K) z) : Definable V (fun u => reserve n b p (f u) (z u)) := by
  let a := fun u : K × A => u.1 < b → (z u.2 n u.1 ↔ p u.1)
  let c := fun u : K × A => u.1 < f u.2 → ¬u.1 < b → z u.2 n u.1
  exact .conj (.each (b := a) (.impl (.before b .top) (.iff' (.entry n (.pop t) .top)
    (.param b hp .top)))) (.each (b := c) (.impl (.lt .top (.pop h))
      (.impl (.neg (.before b .top)) (.entry n (.pop t) .top))))

lemma reuse {d : Test K} (hd : d ∈ V) (hl : localTest d)
    (h : Var K f) (t : Var (Board K) z) : Definable V (fun u => d (f u) (z u)) :=
  .read hd hl h (fun i => .entry i (.pop t) .top)

lemma def_ready {n : ℕ} {d : Test K} (hd : d ∈ V) (hl : localTest d)
    (b : K) (p : Col K) (hp : ∀ j, b ≤ j → ¬p j) (h : Var K f) (s : Var (Board K) x) :
    Definable V (fun u => ready n b p d (f u) (x u)) := by
  let t := fun u : Board K × K × K × A =>
    d u.2.1 u.1 ∧ shadow n u.2.1 (x u.2.2.2) u.1 ∧ reserve n b p u.2.2.1 u.1
  let q := fun u : K × K × A => u.1 < f u.2.2 ∧ ∃ y, bounded y ∧ t (y,u)
  let r := fun u : K × A => u.1 < f u.2 → ∃ a, q (a,u)
  exact .each (b := r) (.impl (.lt .top (.pop h)) (.someK (p := q)
    (.conj (.lt .top (.pop (.pop h))) (.someB (p := t)
      (.conj (reuse hd hl (.pop .top) .top)
        (.conj (def_shadow n (.pop .top) (.pop (.pop (.pop s))) .top)
          (def_reserve n b p hp (.pop (.pop .top)) .top)))))))

lemma reflect_ground (gv : ground V) {n : ℕ} (hn : 0 < n) {d : Test K}
    (hd : d ∈ V) (r : reads (n+1) d) (b : K) (p : Col K) (hp : ∀ j, b ≤ j → ¬p j) :
    reflectTest n b p d ∈ V := by
  apply gv _ (reflect_reads hn _ _ _).localize
  let t := fun u : K × K × Board K × Unit => u.1 < u.2.1 ∧ b < u.1 ∧ limitAt u.1 ∧
    ¬u.2.2.1 0 u.1 ∧ ready n b p d u.1 u.2.2.1
  exact .someK (p := t) (.conj (.lt .top (.pop .top)) (.conj (.bound b .top)
    (.conj (def_limit .top) (.conj (.neg (.entry 0 (.pop (.pop .top)) .top))
      (def_ready hd r.localize b p hp .top (.pop (.pop .top)))))))

end

/-! ## Building compatible finite stages -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

structure Stage (K : Type) where
  len : K
  bd : Board K

def advances (n : ℕ) (b : K) (p : Col K) (d : Test K) (s t : Stage K) :=
  s.len < t.len ∧ shadow n s.len s.bd t.bd ∧ ∃ c, c < t.len ∧
    ∃ z, bounded z ∧ d c z ∧ shadow n c t.bd z ∧ reserve n b p s.len z

lemma extend_stage [NoMaxOrder K] (n : ℕ) (b : K) (p : Col K) {d : Test K}
    (r : reads (n+1) d) (hd : denseTest d) (s : Stage K) :
    ∃ t, advances n b p d s t := by
  let q := fun j => if j < b then p j else True
  obtain ⟨c,h,hc,hx,hy⟩ := hd (max s.len b) (put s.bd n q)
  obtain ⟨l,hl⟩ := exists_gt c
  have sc := le_max_left s.len b
  have bc := le_max_right s.len b
  refine ⟨⟨l,h⟩,(sc.trans hc).trans_lt hl,?_,c,hl,clip c h,clip_bounded _ _,
    (r.localize c h _ (clip_agree c h)).mp hy,
    fun i _ j hj => clip_agree c h i j hj,?_,?_⟩
  · intro i hi j hj
    have he := hx i j (hj.trans_le sc)
    rw [put_earlier _ hi] at he
    exact he
  · intro j hj
    have he := hx n j (hj.trans_le bc)
    rw [put_here] at he
    exact (clip_agree c h n j (hj.trans_le (bc.trans hc))).symm.trans
      (he.symm.trans (by simp [q,hj]))
  · intro j hj hbj
    have he := hx n j (hj.trans_le sc)
    rw [put_here] at he
    exact (clip_agree c h n j (hj.trans_le (sc.trans hc))).mp (he.mp (by simp [q,hbj]))

lemma stage_chain [NoMaxOrder K] (n : ℕ) (b : K) (p : Col K) {d : Test K}
    (r : reads (n+1) d) (hd : denseTest d) (a : K) (x : Board K) :
    ∃ f : ℕ → Stage K, f 0 = ⟨a,x⟩ ∧ ∀ i, advances n b p d (f i) (f (i+1)) := by
  choose next hnext using extend_stage n b p r hd
  let f : ℕ → Stage K := fun i => Nat.rec ⟨a,x⟩ (fun _ s => next s) i
  exact ⟨f,rfl,fun i => hnext (f i)⟩

lemma compat_chain {n : ℕ} {b : K} {p : Col K} {d : Test K} {f : ℕ → Stage K}
    (hf : ∀ i, advances n b p d (f i) (f (i+1))) {i j : ℕ} (he : i ≤ j) :
    (f i).len ≤ (f j).len ∧ shadow n (f i).len (f i).bd (f j).bd := by
  induction j,he using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ _ _ => Iff.rfl⟩
  | succ j _ ih =>
    exact ⟨ih.1.trans (hf j).1.le,fun k hk u hu => (ih.2 k hk u hu).trans
      ((hf j).2.1 k hk u (hu.trans_le ih.1))⟩

end

/-! ## Density of the reflected test -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

lemma cutpoint [WellFoundedLT K] (ho : omegaOne K) (f : ℕ → K)
    (hf : ∀ i, f i < f (i+1)) :
    ∃ l, (∀ i, f i < l) ∧ (∀ a, a < l → ∃ i, a < f i) ∧ limitAt l := by
  let s := {l | ∀ i, f i < l}
  let l := wellFounded_lt.min s (ho.2 f)
  have hl : ∀ i, f i < l := wellFounded_lt.min_mem s _
  have reach (a : K) (ha : a < l) : ∃ i, a < f i := by
    have hn : ¬∀ i, f i < a := fun h => wellFounded_lt.not_lt_min s h ha
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact ⟨i+1,(le_of_not_gt hi).trans_lt (hf i)⟩
  refine ⟨l,hl,reach,?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := reach a ha
  exact ⟨f i,hi,hl i⟩

def limitBoard (n : ℕ) (f : ℕ → Stage K) (x : Board K) : Board K :=
  fun i j => if i < n then ∃ a, j < (f a).len ∧ (f a).bd i j else x i j

lemma follows {n : ℕ} {b : K} {p : Col K} {d : Test K} {f : ℕ → Stage K}
    (hf : ∀ i, advances n b p d (f i) (f (i+1))) (x : Board K) (a : ℕ) :
    shadow n (f a).len (f a).bd (limitBoard n f x) := by
  intro i hi j hj
  simp only [limitBoard,hi,↓reduceIte]
  constructor
  · exact fun h => ⟨a,hj,h⟩
  rintro ⟨k,hk,m⟩
  rcases le_total k a with h|h
  · exact ((compat_chain hf h).2 i hi j hk).mp m
  · exact ((compat_chain hf h).2 i hi j hj).mpr m

lemma reflect_dense [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K)
    {n : ℕ} (hn : 0 < n) (b : K) (p : Col K) {d : Test K} (r : reads (n+1) d)
    (hd : denseTest d) : denseTest (reflectTest n b p d) := by
  intro a x
  obtain ⟨f,h0,hf⟩ := stage_chain n b p r hd (max a b) x
  obtain ⟨l,hl,reach,lim⟩ := cutpoint ho (fun i => (f i).len) (fun i => (hf i).1)
  obtain ⟨u,hu⟩ := exists_gt l
  have hmax : max a b < l := by simpa only [h0] using hl 0
  refine ⟨u,limitBoard n f x,((le_max_left _ _).trans_lt hmax).le.trans hu.le,
    ?_,l,hu,(le_max_right _ _).trans_lt hmax,lim,?_,?_⟩
  · intro i j hj
    by_cases hi : i < n
    · have e := follows hf x 0
      rw [h0] at e
      exact e i hi j (hj.trans_le (le_max_left _ _))
    · simp only [limitBoard,hi,↓reduceIte]
  · simp only [limitBoard,hn,↓reduceIte]
    rintro ⟨i,h,_⟩
    exact (not_lt.mpr (hl i).le) h
  · intro t ht
    obtain ⟨i,hi⟩ := reach t ht
    obtain ⟨c,hc,z,hz,dz,sz,hp⟩ := (hf i).2.2
    refine ⟨c,hc.trans (hl _),z,hz,dz,?_,hp.1,fun j hj => hp.2 j (hj.trans hi)⟩
    intro k hk j hj
    exact (follows hf x (i+1) k hk j (hj.trans hc)).symm.trans (sz k hk j hj)

end

/-! ## Prescribing ones on a sparse part -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def blend (n : ℕ) (h y : Board K) := put h n (fun j => h n j ∨ y 0 j)
def nextTest (n : ℕ) (d : Test K) (a : K) (h y : Board K) := d a (blend n h y)

lemma next_local {n : ℕ} {d : Test K} (r : reads (n+1) d) : sectionLocal (nextTest n d) := by
  intro a h h' y y' eh ey
  apply r.localize
  intro i j hj
  by_cases e : i = n
  · subst i
    simp only [blend,put_here]
    exact or_congr (eh _ _ hj) (ey _ _ hj)
  · simpa only [blend,put,e,↓reduceIte] using eh i j hj

lemma next_def {n : ℕ} {d : Test K} (hd : d ∈ V) (r : reads (n+1) d) :
    contextDef V (nextTest n d) := by
  let m := fun u : K × Board K × Board K × Unit => blend n u.2.1 u.2.2.1
  apply Definable.read (m := m) (f := fun u => u.1) hd r.localize .top
  intro i
  by_cases e : i = n
  · subst i
    simp only [m,blend,put_here]
    exact .disj (.entry n (.pop (.pop .top)) .top) (.entry 0 (.pop (.pop (.pop .top))) .top)
  · simp only [m,blend,put,e,↓reduceIte]
    exact .entry i (.pop (.pop .top)) .top

def padded (c : Col K) (b : K) (y : Board K) : Col K :=
  fun j => j < b ∧ (c j ∨ y 0 j)

def insertBits (b : K) (y : Board K) (z : Col K) : Board K :=
  fun i j => if j < b then y i j else z j

lemma restore {n : ℕ} {x y z : Board K} {b a l r : K} {c : Col K}
    (e : shadow n r x z) (h : reserve n b (padded c b y) a z)
    (vac : ∀ j, j < l → ¬j < a → ¬c j) (hr : r < l) :
    shadow (n+1) r z (blend n (put x n c) (insertBits b y (z n))) := by
  intro i hi j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with u|rfl
  · rw [blend,put_earlier _ u,put_earlier _ u]
    exact (e i u j hj).symm
  rw [blend,put_here,put_here]
  by_cases hb : j < b
  · simpa only [padded,insertBits,hb,↓reduceIte,true_and] using h.1 j hb
  simp only [insertBits,hb,↓reduceIte]
  refine ⟨Or.inr,?_⟩
  rintro (hc|hz)
  · exact h.2 j (of_not_not (fun ha => vac j (hj.trans hr) ha hc)) hb
  · exact hz

end

/-! ## Every legal history admits the required move -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def late (b : K) (d : Test K) : Test K := fun c z => ¬c < b ∧ d c z

lemma late_read (b : K) {n : ℕ} {d : Test K} (r : reads n d) : reads n (late b d) :=
  fun a x y e => and_congr_right fun _ => r a x y e

lemma late_ground (gv : ground V) (b : K) {n : ℕ} {d : Test K} (r : reads n d)
    (hd : d ∈ V) : late b d ∈ V := by
  apply gv _ (late_read b r).localize
  exact .conj (.neg (.before b .top)) (reuse hd r.localize .top (.pop .top))

lemma late_dense (b : K) {d : Test K} (t : denseTest d) : denseTest (late b d) := by
  intro a x
  obtain ⟨c,y,hc,e,h⟩ := t (max a b) x
  exact ⟨c,y,(le_max_left _ _).trans hc,fun i j hj => e i j (hj.trans_le (le_max_left _ _)),
    not_lt.mpr ((le_max_right _ _).trans hc),h⟩

lemma next_dense [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K)
    (gv : ground V) {n : ℕ} (hn : 0 < n) {x : Board K} (gen : finiteGen V n x)
    {c : Col K} (thin : sparse (x 0) c) {d : Test K} (hd : d ∈ V) (r : reads (n+1) d)
    (t : denseTest d) : denseTest (fun a y => nextTest n d a (put x n c) y) := by
  intro b y
  let p := padded c b y
  have hp : ∀ j, b ≤ j → ¬p j := fun _ hj h => (not_lt.mpr hj) h.1
  obtain ⟨_,l,_,bl,lim,hz,ok⟩ := gen _ (reflect_ground gv hn (late_ground gv b r hd)
    (late_read b r) b p hp) (reflect_reads hn b p _) (reflect_dense ho hn b p
      (late_read b r) (late_dense b t))
  obtain ⟨a,ha,vac⟩ := thin l ⟨_,bl⟩ lim hz
  obtain ⟨u,hu,z,_,⟨le,hz'⟩,sz,hp'⟩ := ok a ha
  refine ⟨u,insertBits b y (z n),le_of_not_gt le,?_,?_⟩
  · intro i j hj
    simp only [insertBits,hj,↓reduceIte]
  · exact (r u z _ (restore sz hp' vac hu)).mp hz'

lemma legal_cover [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K)
    (gv : ground V) (fresh : Fresh V) {n : ℕ} (hn : 0 < n) {x : Board K}
    (gen : finiteGen V n x) {c : Col K} (thin : sparse (x 0) c) :
    ∃ z : Col K, finiteGen V (n+1) (put x n z) ∧ (∀ j, c j → z j) := by
  obtain ⟨y,hy⟩ := fresh (put x n c)
  let z := fun j => c j ∨ y 0 j
  have hg : finiteGen V (n+1) (blend n (put x n c) y) :=
    fun d hd r t => hy (nextTest n d) (next_local r) (next_def hd r)
      (next_dense ho gv hn gen thin hd r t)
  refine ⟨z,?_,fun j => Or.inl⟩
  apply hg.transfer
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with u|rfl
  · simp only [blend,put_earlier _ u]
  · simp only [blend,put_here,z]

end

/-! ## The dense set the final play will miss -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def allZero : Test K := fun a x => ∃ j, j < a ∧ ∀ n, ¬x (2*n) j

lemma zero_local : localTest (allZero (K := K)) := by
  intro a x y h
  exact exists_congr fun j => and_congr_right fun hj => forall_congr'
    fun n => not_congr (h (2*n) j hj)

lemma zero_old (gv : ground V) : allZero ∈ V := by
  apply gv _ zero_local
  let f := fun u : K × K × Board K × Unit => u.1 < u.2.1 ∧ ∀ n, ¬u.2.2.1 (2*n) u.1
  exact .someK (p := f) (.conj (.lt .top (.pop .top)) (.allN
    (p := fun n (u : K × K × Board K × Unit) => ¬u.2.2.1 (2*n) u.1)
    (fun n => .neg (.entry (2*n) (.pop (.pop .top)) .top))))

lemma zero_dense [NoMaxOrder K] : denseTest (allZero (K := K)) := by
  intro a x
  obtain ⟨u,hu⟩ := exists_gt a
  exact ⟨u,clip a x,hu.le,clip_agree a x,a,hu,fun _ h => lt_irrefl _ h.1⟩

lemma stop [NoMaxOrder K] (gv : ground V) {x : Board K}
    (hx : ∀ j, ∃ n, x (2*n) j) : ¬fullGen V x := by
  intro g
  obtain ⟨_,j,_,none⟩ := g _ (zero_old gv) zero_local zero_dense
  obtain ⟨n,hn⟩ := hx j
  exact none n hn

lemma blank_sparse (p : Col K) : sparse p (fun _ => False) := by
  rintro d ⟨b,hb⟩ _ _
  exact ⟨b,hb,fun _ _ _ => id⟩

lemma extend_game [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K)
    (gv : ground V) (fresh : Fresh V) (n : ℕ) (x : Board K) (hx : finiteGen V n x) :
    ∃ c, finiteGen V (n+1) (put x n c) := by
  by_cases hn : 0 < n
  · obtain ⟨c,hc,_⟩ := legal_cover ho gv fresh hn hx (blank_sparse _)
    exact ⟨c,hc⟩
  · have he := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨z,hz,_⟩ := exists_first ho fresh
    refine ⟨z,hz.transfer ?_⟩
    intro i hi
    have h : i = 0 := by omega
    subst i
    exact (put_here _ _ _).symm

end

/-! ## Choosing independently of any future plays -/

section

variable {K : Type} [LinearOrder K] {V : Set (Test K)}

def history (n : ℕ) (x : Board K) : Board K :=
  fun i j => i < 2*n ∧ x i j

lemma history_eq (n : ℕ) (x : Board K) (i : ℕ) (hi : i < 2*n) :
    x i = history n x i := by funext j; simp [history,hi]

lemma history_same {n : ℕ} {x y : Board K} (h : ∀ i < 2*n, x i = y i) :
    history n x = history n y := by
  funext i j
  by_cases hi : i < 2*n
  · simp only [history,h i hi]
  · simp only [history,hi,false_and]

lemma find_strategy [WellFoundedLT K] [NoMaxOrder K] (ho : omegaOne K)
    (gv : ground V) (fresh : Fresh V) : ∃ s, winning V s := by
  obtain ⟨z,first,s,thin,cover⟩ := exists_first ho fresh
  have pick (m : ℕ) (x : Board K) : ∃ c : Col K,
      finiteGen V (2*(m+1)) x →
        finiteGen V (2*(m+1)+1) (put x (2*(m+1)) c) ∧
        (x 0 = z → ∀ j, s m j → c j) := by
    by_cases g : finiteGen V (2*(m+1)) x
    · by_cases e : x 0 = z
      · have hs : sparse (x 0) (s m) := by rw [e]; exact thin m
        obtain ⟨c,hc,yes⟩ := legal_cover ho gv fresh (by omega) g hs
        exact ⟨c,fun _ => ⟨hc,fun _ => yes⟩⟩
      · obtain ⟨c,hc⟩ := extend_game ho gv fresh _ _ g
        exact ⟨c,fun _ => ⟨hc,fun h => False.elim (e h)⟩⟩
    · exact ⟨z,fun h => False.elim (g h)⟩
  choose chooseCol rule using pick
  let strategy : ℕ → Board K → Col K
    | 0, _ => z
    | m+1, x => chooseCol m (history (m+1) x)
  refine ⟨strategy,?_,?_,?_⟩
  · intro n x y h
    cases n with
    | zero => rfl
    | succ m => simp only [strategy,history_same h]
  · intro n x g
    cases n with
    | zero =>
      refine first.transfer ?_
      intro i hi
      have he : i = 0 := by omega
      subst i
      exact (put_here _ _ _).symm
    | succ m =>
      have e := history_eq (m+1) x
      have next := (rule m _ (g.transfer e)).1
      exact next.transfer (put_match (fun i hi => (e i hi).symm) _)
  · intro x legal played
    have x0 : x 0 = z := played 0
    have yes (j : K) : ∃ n, x (2*n) j := by
      by_cases hj : z j
      · exact ⟨0,x0 ▸ hj⟩
      obtain ⟨m,hm⟩ := cover j hj
      let y := history (m+1) x
      have g : finiteGen V (2*(m+1)) y := (legal _).transfer (history_eq _ _)
      have e : y 0 = z := (history_eq (m+1) x 0 (by omega)).symm.trans x0
      refine ⟨m+1,?_⟩
      rw [played]
      exact (rule m y g).2 e j hm
    exact ⟨yes,stop gv yes⟩

end

end

end OMA.S_mo_194526

open OMA.S_mo_194526

theorem OMA.solution : type_of% @OMA.S_mo_194526.main := by
  intro K _ _ _ _ ho V gv fresh
  exact ⟨extend_game ho gv fresh,find_strategy ho gv fresh⟩
