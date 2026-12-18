import OMAReductions.R_oeis_a360633_R1

/-!
# A360633.R1.H1: extending a finite product table

Credit: @damred

The transfer idea is due to @diptobiswas and the conditional induction
to @pankovpv (board notes #585982 and #709020). We use neither an
enumeration of prime supports nor a list of frozen digit blocks.
Instead we retain sets of active multipliers and collision witnesses.

Move x from the second axis to the first by cutting the second axis
into rays b, x*b, x^2*b, ... . Their base points form the new second
axis, while all powers of x move to the first. A common-factor
cancellation property produces the new collision witnesses. Old
witnesses survive by uniqueness of the factorization and the bound
on previously recorded labels.

## Axes and active multipliers
-/

namespace GreedyTable

/-- A full axis and a selected family of active multipliers. -/
structure Axis where
  full : Set ℕ
  live : Set ℕ

/-- A non-active label v = g*w comes with a potential collision:
multiplying v by e gives the same value as the recorded opposite
label g*e times w. Here e and w are on v's own axis. -/
def Frozen (U : Axis) (T : Set ℕ) (v : ℕ) : Prop :=
  ∃ g w e : ℕ, 1 < g ∧ w ∈ U.full ∧ e ∈ U.full ∧ v = g*w ∧ g*e ∈ T

/-- Cancel the common part of two multipliers inside their family.
This avoids having to index active generators by their prime supports. -/
def Cancel (A : Set ℕ) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ A → ∃ g c d : ℕ,
    c ∈ A ∧ d ∈ A ∧ a = g*c ∧ b = g*d ∧ c.Coprime d

structure Valid (U : Axis) (S T : Set ℕ) : Prop where
  pos : ∀ ⦃u⦄, u ∈ U.full → 0 < u
  one : 1 ∈ U.live
  labels : S ⊆ U.full
  active : U.live ⊆ U.full
  push : ∀ ⦃x v⦄, x ∈ U.live → v ∈ U.full → x*v ∈ U.full
  cancel : Cancel U.live
  status : ∀ ⦃u⦄, u ∈ U.full → u ∈ U.live ∨ Frozen U T u

structure Grid (U V : Axis) (S T : Set ℕ) : Prop where
  left : Valid U S T
  right : Valid V T S
  cross : ∀ ⦃u v⦄, u ∈ U.live → v ∈ V.live → Nat.Coprime u v
  cover : ∀ ⦃m : ℕ⦄, 0 < m → ∃ a ∈ U.full, ∃ b ∈ V.full, a*b = m
  unique : ∀ ⦃a b c d⦄, a ∈ U.full → b ∈ V.full → c ∈ U.full → d ∈ V.full →
    a*b = c*d → a = c ∧ b = d

variable {U V : Axis} {S T : Set ℕ} {x : ℕ}

lemma Valid.unit (h : Valid U S T) : 1 ∈ U.full := h.active h.one

lemma Grid.symm (h : Grid U V S T) : Grid V U T S := by
  refine ⟨h.right,h.left,fun _ _ a b => (h.cross b a).symm,?_,?_⟩
  · intro m hm
    obtain ⟨a,ha,b,hb,e⟩ := h.cover hm
    exact ⟨b,hb,a,ha,(mul_comm _ _).trans e⟩
  · intro a b c d ha hb hc hd eq
    rw [mul_comm a b,mul_comm c d] at eq
    exact (h.unique hb ha hd hc eq).symm

lemma Grid.grow (h : Grid U V S T) (hx : x ∈ U.full) : Grid U V (insert x S) T := by
  refine ⟨{h.left with labels := Set.insert_subset hx h.left.labels},
    {h.right with status := ?_},h.cross,h.cover,h.unique⟩
  intro v hv
  rcases h.right.status hv with a|⟨g,w,e,lg,hw,he,eq,t⟩
  · exact Or.inl a
  · exact Or.inr ⟨g,w,e,lg,hw,he,eq,Set.mem_insert_of_mem _ t⟩

/-- Move all powers of x to the first axis. -/
def plusRay (A : Set ℕ) (x : ℕ) : Set ℕ :=
  {v | ∃ a ∈ A, ∃ n : ℕ, v = a*x^n}

def growAxis (U : Axis) (x : ℕ) : Axis :=
  ⟨plusRay U.full x,plusRay U.live x⟩

/-- Keep just the initial points of the x-rays on the second axis. -/
def trimAxis (V : Axis) (x : ℕ) : Axis :=
  ⟨{v | v ∈ V.full ∧ ¬ ∃ w ∈ V.full, v = x*w},
   {v | v ∈ V.live ∧ Nat.Coprime v x}⟩

lemma stay {A : Set ℕ} {a : ℕ} (ha : a ∈ A) : a ∈ plusRay A x :=
  ⟨a,ha,0,by simp⟩

lemma cancel_ray {A : Set ℕ} (h : Cancel A) (sep : ∀ a ∈ A, Nat.Coprime a x) :
    Cancel (plusRay A x) := by
  have part : ∀ a ∈ A, ∀ b ∈ A, ∀ i j : ℕ, i ≤ j →
      ∃ g c d : ℕ, c ∈ plusRay A x ∧ d ∈ plusRay A x ∧
        a*x^i = g*c ∧ b*x^j = g*d ∧ c.Coprime d := by
    intro a ha b hb i j ij
    obtain ⟨z,c,d,hc,hd,rfl,rfl,cd⟩ := h ha hb
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
    refine ⟨z*x^i,c,d*x^k,stay hc,⟨d,hd,k,rfl⟩,by ring,?_,?_⟩
    · rw [pow_add]; ring
    · exact cd.mul_right ((sep c hc).pow_right k)
  rintro _ _ ⟨a,ha,i,rfl⟩ ⟨b,hb,j,rfl⟩
  rcases le_total i j with le|le
  · exact part _ ha _ hb _ _ le
  · obtain ⟨g,c,d,hc,hd,e,f,cd⟩ := part _ hb _ ha _ _ le
    exact ⟨g,d,c,hd,hc,f,e,cd.symm⟩

lemma cancel_trim {A : Set ℕ} (h : Cancel A) :
    Cancel {v | v ∈ A ∧ Nat.Coprime v x} := by
  rintro a b ⟨ha,ax⟩ ⟨hb,bx⟩
  obtain ⟨g,c,d,hc,hd,rfl,rfl,cd⟩ := h ha hb
  exact ⟨g,c,d,⟨hc,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) ax⟩,
    ⟨hd,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) bx⟩,rfl,rfl,cd⟩

lemma Grid.left_grows (h : Grid U V S T) (hx : x ∈ V.live) :
    Valid (growAxis U x) S T := by
  have xp := h.right.pos (h.right.active hx)
  refine ⟨?_,stay h.left.one,fun _ hu => stay (h.left.labels hu),
    ?_,?_,cancel_ray h.left.cancel (fun _ ha => h.cross ha hx),?_⟩
  · rintro _ ⟨a,ha,i,rfl⟩
    exact Nat.mul_pos (h.left.pos ha) (pow_pos xp _)
  · rintro _ ⟨a,ha,i,rfl⟩
    exact ⟨a,h.left.active ha,i,rfl⟩
  · rintro _ _ ⟨a,ha,i,rfl⟩ ⟨b,hb,j,rfl⟩
    exact ⟨a*b,h.left.push ha hb,i+j,by rw [pow_add]; ring⟩
  · rintro _ ⟨a,ha,i,rfl⟩
    rcases h.left.status ha with live|⟨g,w,e,lg,hw,he,rfl,t⟩
    · exact Or.inl ⟨a,live,i,rfl⟩
    · exact Or.inr ⟨g,w*x^i,e,lg,⟨w,hw,i,rfl⟩,stay he,mul_assoc _ _ _,t⟩

end GreedyTable

/-!
## The transfer operation
-/

namespace GreedyTable

variable {U V : Axis} {S T : Set ℕ} {x v : ℕ}

/-- Completeness upgrades division by a live multiplier to exact
division within the same axis. -/
lemma Grid.divide (h : Grid U V S T) (hx : x ∈ V.live)
    (hv : x*v ∈ V.full) : v ∈ V.full := by
  have vp : 0 < v := Nat.pos_of_mul_pos_left (h.right.pos hv)
  obtain ⟨a,ha,b,hb,eq⟩ := h.cover vp
  have u := h.unique ha (h.right.push hx hb) h.left.unit hv
    (by rw [one_mul,← eq]; ring)
  have bv : b = v := by simpa [u.1] using eq
  exact bv ▸ hb

lemma Grid.not_div (h : Grid U V S T) (hx : x ∈ V.live)
    (hv : v ∈ (trimAxis V x).full) : ¬ x ∣ v := by
  rintro ⟨w,rfl⟩
  exact hv.2 ⟨w,h.divide hx hv.1,rfl⟩

lemma kept (hv : v ∈ V.full) (nd : ¬ x ∣ v) : v ∈ (trimAxis V x).full :=
  ⟨hv,fun ⟨w,_,e⟩ => nd ⟨w,e⟩⟩

lemma short_kept (h : Valid V T S) (hv : v ∈ V.full) (lt : v < x) :
    v ∈ (trimAxis V x).full :=
  kept hv fun d => (not_le.mpr lt) (Nat.le_of_dvd (h.pos hv) d)

lemma small_factor {g w : ℕ} (ge : 1 < g) (lt : g*w < 2*x) : w < x := by
  have := Nat.mul_le_mul_right w ge
  omega

lemma Grid.right_trims (h : Grid U V S T) (hx : x ∈ V.live) (x1 : 1 < x)
    (slt : ∀ a ∈ S, a < 2*x) (tlt : ∀ b ∈ T, b < 2*x) (xt : x ∉ T) :
    Valid (trimAxis V x) T (insert x S) := by
  have xp : 0 < x := by omega
  refine ⟨fun _ a => h.right.pos a.1,⟨h.right.one,by simp⟩,?_,?_,?_,
    cancel_trim h.right.cancel,?_⟩
  · intro b hb
    apply kept (h.right.labels hb)
    rintro ⟨g,rfl⟩
    have gp := Nat.pos_of_mul_pos_left (h.right.pos (h.right.labels hb))
    have z := tlt _ hb
    have go : g = 1 := by
      by_contra ne
      have := Nat.mul_le_mul_left x (by omega : 2 ≤ g)
      omega
    rw [go,mul_one] at hb
    exact xt hb
  · rintro b ⟨hb,c⟩
    exact kept (h.right.active hb) (fun d =>
      Nat.not_coprime_of_dvd_of_dvd x1 d (dvd_refl _) c)
  · rintro b v ⟨hb,c⟩ hv
    exact kept (h.right.push hb hv.1) fun d => h.not_div hx hv
      (c.symm.dvd_of_dvd_mul_left d)
  · intro b hb
    have small {g w : ℕ} (s : b = g*w) (hw : w ∈ V.full) :
        w ∈ (trimAxis V x).full :=
      kept hw (fun e => h.not_div hx hb (s.symm ▸ dvd_mul_of_dvd_right e g))
    rcases h.right.status hb.1 with live|⟨g,w,e,lg,hw,he,f,t⟩
    · by_cases c : Nat.Coprime b x
      · exact Or.inl ⟨live,c⟩
      obtain ⟨g,w,e,hw,he,r,s,d⟩ := h.right.cancel live hx
      have lg : 1 < g := by
        have nz : 0 < g := Nat.pos_of_mul_pos_right (s ▸ xp : 0 < g*e)
        by_contra n
        have u : g = 1 := by omega
        rw [r,s,u,one_mul,one_mul] at c
        contradiction
      have lt : e < x := small_factor lg (by omega)
      exact Or.inr ⟨g,w,e,lg,small r (h.right.active hw),
        short_kept h.right (h.right.active he) lt,r,Set.mem_insert_iff.mpr (.inl s.symm)⟩
    · exact Or.inr ⟨g,w,e,lg,small f hw,short_kept h.right he (small_factor lg (slt _ t)),
        f,Set.mem_insert_of_mem _ t⟩

lemma Valid.push_pow (h : Valid V T S) (hx : x ∈ V.live) (hv : v ∈ V.full)
    (i : ℕ) : x^i * v ∈ V.full := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_assoc]; exact h.push hx ih

lemma Valid.strip (h : Valid V T S) (x1 : 1 < x) (hv : v ∈ V.full) :
    ∃ i : ℕ, ∃ b ∈ (trimAxis V x).full, v = x^i*b := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases e : ∃ b ∈ V.full, v = x*b
    · obtain ⟨b,hb,rfl⟩ := e
      have lt : b < x*b := by simpa using Nat.mul_lt_mul_of_pos_right x1 (h.pos hb)
      obtain ⟨i,d,hd,eq⟩ := ih b lt hb
      exact ⟨i+1,d,hd,by rw [eq,pow_succ',mul_assoc]⟩
    · exact ⟨0,v,⟨hv,e⟩,by simp⟩

lemma Valid.rays_unique (h : Valid V T S) (hx : x ∈ V.live) {b d i j : ℕ}
    (hb : b ∈ (trimAxis V x).full) (hd : d ∈ (trimAxis V x).full)
    (eq : x^i*b = x^j*d) : i = j ∧ b = d := by
  have xp := h.pos (h.active hx)
  have cut {r s y z : ℕ} (hy : y ∈ (trimAxis V x).full)
      (hz : z ∈ V.full) (e : x^r*y = x^s*z) : s ≤ r := by
    by_contra! lt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ s by omega)
    have f : y = x*(x^k*z) := Nat.eq_of_mul_eq_mul_left (pow_pos xp r)
      (e.trans (by rw [pow_add,pow_succ]; ring))
    exact hy.2 ⟨_,h.push_pow hx hz _,f⟩
  have e := le_antisymm (cut hd hb.1 eq.symm) (cut hb hd.1 eq)
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (pow_pos xp _) eq⟩

lemma Grid.transfer (h : Grid U V S T) (hx : x ∈ V.live) (x1 : 1 < x)
    (slt : ∀ a ∈ S, a < 2*x) (tlt : ∀ b ∈ T, b < 2*x) (xt : x ∉ T) :
    Grid (growAxis U x) (trimAxis V x) (insert x S) T := by
  have ins : x ∈ (growAxis U x).full := ⟨1,h.left.unit,1,by simp⟩
  refine ⟨{h.left_grows hx with labels := Set.insert_subset ins (h.left_grows hx).labels},
    h.right_trims hx x1 slt tlt xt,?_,?_,?_⟩
  · rintro _ _ ⟨a,ha,i,rfl⟩ ⟨hb,c⟩
    exact (h.cross ha hb).mul_left (c.symm.pow_left i)
  · intro m m0
    obtain ⟨a,ha,b,hb,rfl⟩ := h.cover m0
    obtain ⟨k,d,hd,rfl⟩ := h.right.strip x1 hb
    exact ⟨a*x^k,⟨a,ha,k,rfl⟩,d,hd,mul_assoc _ _ _⟩
  · rintro _ b _ d ⟨a,ha,i,rfl⟩ hb ⟨c,hc,j,rfl⟩ hd eq
    rw [mul_assoc,mul_assoc] at eq
    have u := h.unique ha (h.right.push_pow hx hb.1 i) hc (h.right.push_pow hx hd.1 j) eq
    have w := h.right.rays_unique hx hb hd u.2
    exact ⟨by rw [u.1,w.1],w.2⟩

end GreedyTable

/-!
## Why every legal short addition preserves extendability
-/

namespace GreedyTable

def Filled (S T : Set ℕ) (m : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, a*b=m

def Legal (S T : Set ℕ) (x : ℕ) : Prop :=
  ∀ a ∈ S, ∀ d ∈ T, ∀ b ∈ T, x*d ≠ a*b

def Possible (S T : Set ℕ) : Prop :=
  ∃ U V, Grid U V S T

variable {U V : Axis} {S T : Set ℕ} {x m : ℕ}

lemma Filled.swap (h : Filled S T m) : Filled T S m := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,(mul_comm _ _).trans e⟩

lemma Possible.swap (h : Possible S T) : Possible T S := by
  obtain ⟨U,V,h⟩ := h
  exact ⟨V,U,h.symm⟩

lemma Legal.empty (h : Legal S T x) (ot : 1 ∈ T) : ¬ Filled S T x := by
  rintro ⟨a,ha,b,hb,e⟩
  exact h a ha 1 ot b hb (by rw [mul_one,e])

lemma Grid.known (h : Grid U V S T) (small : ∀ y : ℕ, 0 < y → y < m → Filled S T y)
    {y : ℕ} (hy : y ∈ U.full) (ym : y < m) : y ∈ S := by
  obtain ⟨a,ha,b,hb,e⟩ := small y (h.left.pos hy) ym
  have eq := h.unique (h.left.labels ha) (h.right.labels hb) hy h.right.unit
    (e.trans (mul_one _).symm)
  exact eq.1 ▸ ha

/-- Every legal addition below twice the first gap either belongs to
its intended axis already, or can be moved there by a ray transfer.
The same bound for older labels makes the collision witnesses visible. -/
lemma Possible.add (p : Possible S T) (os : 1 ∈ S) (ot : 1 ∈ T)
    (small : ∀ y : ℕ, 0 < y → y < m → Filled S T y)
    (sb : ∀ a ∈ S, a < 2*m) (tb : ∀ b ∈ T, b < 2*m)
    (xp : 0 < x) (xs : x < 2*m) (ok : Legal S T x) :
    Possible (insert x S) T := by
  obtain ⟨U,V,h⟩ := p
  have xt : x ∉ T := fun t => ok.empty ot ⟨1,os,x,t,one_mul _⟩
  have x1 : 1 < x := by
    by_contra! le
    exact xt ((show x = 1 by omega).symm ▸ ot)
  have xm : m ≤ x := le_of_not_gt fun lt => ok.empty ot (small x xp lt)
  have known : ∀ v ∈ V.full, v < m → v ∈ T :=
    fun _ hv lt => h.symm.known (fun y yp ym => (small y yp ym).swap) hv lt
  obtain ⟨a,ha,b,hb,e⟩ := h.cover xp
  by_cases bo : b = 1
  · rw [bo,mul_one] at e
    exact ⟨U,V,h.grow (e ▸ ha)⟩
  have bp := h.right.pos hb
  have ap := h.left.pos ha
  have ao : a = 1 := by
    by_contra na
    have am := small_factor (show 1 < b by omega) (by rw [mul_comm b a,e]; exact xs : b*a < 2*m)
    have bm := small_factor (show 1 < a by omega) (e.trans_lt xs)
    exact ok.empty ot ⟨a,h.known small ha am,b,known _ hb bm,e⟩
  rw [ao,one_mul] at e
  have hv : x ∈ V.full := e ▸ hb
  rcases h.right.status hv with live|⟨g,w,d,g1,hw,hd,eq,old⟩
  · exact ⟨_,_,h.transfer live x1 (fun a ha => by have := sb a ha; omega)
      (fun b hb => by have := tb b hb; omega) xt⟩
  · have hwt := known _ hw (small_factor g1 (eq.symm.trans_lt xs))
    have hdt := known _ hd (small_factor g1 (sb _ old))
    exact (ok _ old _ hdt _ hwt (by rw [eq]; ring)).elim

lemma initial : Possible {1} {1} := by
  let U : Axis := ⟨{1},{1}⟩
  let V : Axis := ⟨Set.Ioi 0,Set.Ioi 0⟩
  have a : Valid U {1} {1} := by
    refine ⟨?_,rfl,Set.Subset.rfl,Set.Subset.rfl,?_,?_,fun _ h => Or.inl h⟩
    · rintro i (rfl : i = 1)
      exact Nat.zero_lt_one
    · rintro i j (rfl : i = 1) (rfl : j = 1)
      rfl
    · rintro i j (rfl : i = 1) (rfl : j = 1)
      exact ⟨1,1,1,rfl,rfl,rfl,rfl,by decide⟩
  have b : Valid V {1} {1} := by
    refine ⟨fun _ h => h,Nat.zero_lt_one,?_,Set.Subset.rfl,
      fun _ _ h k => Nat.mul_pos h k,?_,fun _ h => Or.inl h⟩
    · rintro i (rfl : i = 1); exact Nat.zero_lt_one
    · intro i j ip jp
      change 0 < i at ip
      change 0 < j at jp
      obtain ⟨c,d,cop,r,s⟩ := Nat.exists_coprime i j
      exact ⟨i.gcd j,c,d,Nat.pos_of_mul_pos_right (r ▸ ip : 0 < c * i.gcd j),
        Nat.pos_of_mul_pos_right (s ▸ jp : 0 < d * i.gcd j),r.trans (mul_comm _ _),
        s.trans (mul_comm _ _),cop⟩
  refine ⟨U,V,a,b,?_,fun m p => ⟨1,rfl,m,p,one_mul _⟩,?_⟩
  · rintro i j (rfl : i = 1) _
    simp
  · rintro i j k l (rfl : i = 1) _ (rfl : k = 1) _ eq
    exact ⟨rfl,by simpa using eq⟩

end GreedyTable

/-!
## Apply the invariant in either orientation to the given greedy rule
-/

namespace GreedyTable

open OMA.S_oeis_a360633 OMA.R_oeis_a360633_R1

def labels (t p : ℕ) : Set ℕ :=
  {v | ∃ i < t, i % 2 = p ∧ (prefixList t).getD i 0 = v}

def recorded (t m : ℕ) : Prop :=
  ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
    (prefixList t).getD i 0 * (prefixList t).getD j 0 = m

noncomputable def missing (t : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ¬ recorded t m}

lemma tab {t m : ℕ} : recorded t m ↔ Filled (labels t 0) (labels t 1) m := by
  constructor
  · rintro ⟨i,j,it,jt,e,o,f⟩
    exact ⟨_,⟨i,it,e,rfl⟩,_,⟨j,jt,o,rfl⟩,f⟩
  · rintro ⟨_,⟨i,it,e,rfl⟩,_,⟨j,jt,o,rfl⟩,f⟩
    exact ⟨i,j,it,jt,e,o,f⟩

lemma labels_mono {s t p : ℕ} (st : s ≤ t) : labels s p ⊆ labels t p := by
  rintro _ ⟨i,is',e,rfl⟩
  exact ⟨i,is'.trans_le st,e,prefixList_getD_mono is' st⟩

lemma labels_new {t p : ℕ} (e : t % 2 = p) :
    labels (t+1) p = insert (a360613 (t+1)) (labels t p) := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset
    ⟨t,by omega,e,prefixList_getD_eq_a360613 (by omega)⟩ (labels_mono (by omega)))
  rintro _ ⟨i,it,ep,rfl⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ it) with lt|rfl
  · exact Set.mem_insert_of_mem _ ⟨i,lt,ep,(prefixList_getD_succ t i lt).symm⟩
  · rw [prefixList_getD_eq_a360613 it]; exact Set.mem_insert _ _

lemma labels_same {t p : ℕ} (e : t % 2 ≠ p) : labels (t+1) p = labels t p := by
  refine Set.Subset.antisymm ?_ (labels_mono (by omega))
  rintro _ ⟨i,it,ep,rfl⟩
  have lt : i < t := by omega
  exact ⟨i,lt,ep,(prefixList_getD_succ t i lt).symm⟩

lemma labels_two {p : ℕ} (hp : p < 2) : labels 2 p = {1} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,it,_,rfl⟩
    rw [prefixList_two]; interval_cases i <;> rfl
  · rintro rfl
    refine ⟨p,hp,Nat.mod_eq_of_lt hp,?_⟩
    rw [prefixList_two]; interval_cases p <;> rfl

lemma legal_even {t : ℕ} (ht : 2 ≤ t) (e : t % 2 = 0) :
    Legal (labels t 0) (labels t 1) (a360613 (t+1)) := by
  obtain ⟨pos,ok⟩ := a360613_succ_mem t
  rintro _ ⟨i,it,e0,rfl⟩ _ ⟨j,jt,e1,rfl⟩ _ ⟨k,kt,e2,rfl⟩
  exact (good_append_even_iff ht e pos).mp ok i j k it jt kt e0 e1 e2

lemma legal_odd {t : ℕ} (ht : 2 ≤ t) (o : t % 2 = 1) :
    Legal (labels t 1) (labels t 0) (a360613 (t+1)) := by
  obtain ⟨pos,ok⟩ := a360613_succ_mem t
  rintro _ ⟨j,jt,e1,rfl⟩ _ ⟨i,it,e0,rfl⟩ _ ⟨k,kt,e2,rfl⟩
  rw [mul_comm (a360613 (t+1)),mul_comm ((prefixList t).getD j 0)]
  exact (good_append_odd_iff ht o pos).mp ok i k j it kt jt e0 e2 e1

lemma missing_nonempty {t : ℕ} (ht : 2 ≤ t) :
    {m : ℕ | 0 < m ∧ ¬ recorded t m}.Nonempty := by
  refine ⟨a360613 (t+1),(a360613_succ_mem t).1,?_⟩
  rw [tab]
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e|o
  · exact (legal_even ht e).empty ⟨1,by omega,rfl,prefixList_getD_one ht⟩
  · exact fun h => (legal_odd ht o).empty ⟨0,by omega,rfl,prefixList_getD_zero ht⟩ h.swap

lemma missing_mono {s t : ℕ} (ht : 2 ≤ t) (st : s ≤ t) : missing s ≤ missing t := by
  have b : 0 < missing t ∧ ¬ recorded t (missing t) := Nat.sInf_mem (missing_nonempty ht)
  refine Nat.sInf_le ⟨b.1,fun h => b.2 (tab.mpr ?_)⟩
  obtain ⟨a,ha,c,hc,e⟩ := tab.mp h
  exact ⟨a,labels_mono st ha,c,labels_mono st hc,e⟩

lemma all_possible (t : ℕ) (ht : 2 ≤ t)
    (lim : ∀ s : ℕ, 2 ≤ s → s < t → a360613 (s+1) < 2*missing s) :
    Possible (labels t 0) (labels t 1) := by
  induction t,ht using Nat.le_induction with
  | base => rw [labels_two (by decide),labels_two (by decide)]; exact initial
  | succ t ht ih =>
    have p := ih (fun s hs lt => lim s hs (by omega))
    have bound : ∀ q : ℕ, ∀ a ∈ labels t q, a < 2*missing t := by
      rintro q a ⟨i,it,_,rfl⟩
      rcases lt_or_ge i 2 with lt|ge
      · have h : 0 < missing t := (Nat.sInf_mem (missing_nonempty ht)).1
        interval_cases i
        · rw [prefixList_getD_zero ht]; omega
        · rw [prefixList_getD_one ht]; omega
      · rw [prefixList_getD_eq_a360613 it]
        exact (lim i ge (by omega)).trans_le (Nat.mul_le_mul_left _ (missing_mono ht it.le))
    have small : ∀ y : ℕ, 0 < y → y < missing t → Filled (labels t 0) (labels t 1) y := by
      intro y yp ym
      apply tab.mp
      by_contra notin
      exact (not_le.mpr ym) (Nat.sInf_le ⟨yp,notin⟩)
    have ev : 1 ∈ labels t 0 := ⟨0,by omega,rfl,prefixList_getD_zero ht⟩
    have od : 1 ∈ labels t 1 := ⟨1,by omega,rfl,prefixList_getD_one ht⟩
    have xp := (a360613_succ_mem t).1
    have lt := lim t ht (by omega)
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e|o
    · rw [labels_new e,labels_same (by omega : t % 2 ≠ 1)]
      exact p.add ev od small (bound 0) (bound 1) xp lt (legal_even ht e)
    · rw [labels_same (by omega : t % 2 ≠ 0),labels_new o]
      exact (p.swap.add od ev (fun y yp ym => (small y yp ym).swap)
        (bound 1) (bound 0) xp lt (legal_odd ht o)).swap

end GreedyTable

theorem OMA.solution : OMA.R_oeis_a360633_R1.H1 := by
  intro t ht lim
  obtain ⟨U,V,h⟩ := GreedyTable.all_possible t ht lim
  refine ⟨U.full,V.full,fun _ ha => h.left.pos ha,fun _ hb => h.right.pos hb,
    fun i hi e => h.left.labels ⟨i,hi,e,rfl⟩,fun j hj o => h.right.labels ⟨j,hj,o,rfl⟩,?_⟩
  intro m mp
  obtain ⟨a,ha,b,hb,e⟩ := h.cover mp
  refine ⟨(a,b),⟨ha,hb,e⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,f⟩
  have z := h.unique hu hv ha hb (f.trans e.symm)
  exact Prod.ext z.1 z.2
