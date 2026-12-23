import OMAStatements.S_oeis_a082607

/-!
A082607, a single row and multiplicative windows.
Credit: qtyan0721. The four elementary opening lemmas are from
shika198610, PR 181102 (finite-hit observation of RiverMint78).
The arithmetic propagation below uses Pell lifts of distance-two paths.
Neither the window contact nor the return hypothesis is claimed solved.
-/
namespace OMA.R_oeis_a082607_R2
open OMA.S_oeis_a082607

theorem injective_walk {a : ℕ → ℕ} (ha : IsA082607 a) : Function.Injective a := by
  intro i j h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (ha.2 j).1.1 i (by omega) h

/-- The indices visiting a neighbor of an omitted center form a finite set. -/
theorem finite_hits {a : ℕ → ℕ} (ha : IsA082607 a) {k : ℕ}
    (hk : k ∉ Set.range a) :
    {i : ℕ | ∃ s : ℕ, k * a i = s^2+1}.Finite := by
  have hinj : Function.Injective (fun i : ℕ => a (i+1)) :=
    (injective_walk ha).comp (fun _ _ h => by simpa using h)
  apply ((Set.finite_Iic k).preimage hinj.injOn).subset
  intro i hi
  exact (ha.2 i).2 ⟨fun j _ e => hk ⟨j,e⟩, hi⟩

/-- For every root there is a full increasing quadratic progression of neighbors. -/
theorem root_progression {k : ℕ} (hk : InA008784 k) :
    ∃ s c : ℕ, k*c = s^2+1 := by
  obtain ⟨hk, x, hx⟩ := hk
  let : NeZero k := ⟨by omega⟩
  have hz : (((x.val^2+1 : ℕ) : ZMod k)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val,hx]
    simp
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨x.val,c,hc.symm⟩

theorem neighbor_admissible {v b s : ℕ} (hb : 0 < b) (he : v*b=s^2+1) :
    InA008784 b := by
  refine ⟨hb,(s : ZMod b),?_⟩
  have hh : ((v : ZMod b)*(b : ℕ) : ZMod b) = (s : ZMod b)^2+1 := by exact_mod_cast (congrArg (fun n : ℕ => (n : ZMod b)) he)
  rw [ZMod.natCast_self, mul_zero] at hh
  linear_combination -hh

theorem one_lt_omitted {a : ℕ → ℕ} (ha : IsA082607 a) {b : ℕ}
    (h : b ∉ Set.range a) (bp : 0 < b) : 1 < b := by
  have ne : b ≠ 1 := fun e => h ⟨0,ha.1.trans e.symm⟩
  omega

theorem nonsq {b d r : ℕ} (large : 1 < b) (e : b*d=r^2+1) :
    ¬ IsSquare (b*d) := by
  rintro ⟨w,hw⟩
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
  have rb := Nat.le_mul_of_pos_right b dp
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro h; subst r; simp at e; omega)
  have lt : r < w := by
    by_contra! h
    have := Nat.mul_le_mul h h
    rw [sq] at e
    omega
  have := Nat.mul_le_mul lt lt
  nlinarith

theorem unit_exists {D : ℕ} (dp : 0 < D) (ns : ¬ IsSquare D) :
    ∃ A B : ℕ, 1 < A ∧ 0 < B ∧ A^2 = 1+D*B^2 := by
  have n : ¬ IsSquare (D : ℤ) := by
    rintro ⟨z,h⟩
    apply ns
    refine ⟨z.natAbs,?_⟩
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs h
  obtain ⟨p,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0:ℤ) < D by exact_mod_cast dp) n
  refine ⟨p.x.toNat,p.y.toNat,by omega,by omega,?_⟩
  have e : (p.x.toNat : ℤ)^2=1+(D:ℤ)*(p.y.toNat : ℤ)^2 := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ p.x), Int.toNat_of_nonneg (by omega : 0 ≤ p.y)]
    exact p.prop_x
  exact_mod_cast e

theorem grow {b d A B y s t : ℕ} (bp : 1 < b) (dp : 0 < d)
    (_ap : 1 < A) (pp : 0 < B) (unit : A^2=1+b*d*B^2)
    (e : b*y=s^2+1) (f : d*y=t^2+1) :
    ∃ z u v : ℕ, y < z ∧ z ≤ (1+2*B^2*b*d+2*A*B*(b+d))*y ∧
      b*z=u^2+1 ∧ d*z=v^2+1 := by
  have yp : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
  have byb := Nat.le_mul_of_pos_right b yp
  have sp : 0 < s := Nat.pos_of_ne_zero (by intro h; subst s; simp at e; omega)
  refine ⟨y+B^2*(d*s^2+b*t^2)+2*A*B*s*t,A*s+B*b*t,A*t+B*d*s,?_,?_,?_,?_⟩
  · have h : 0 < B^2*(d*s^2+b*t^2) := by positivity
    omega
  · have H : d*s^2+b*t^2 ≤ 2*b*d*y := by
      nlinarith [congrArg (d*·) e,congrArg (b*·) f]
    have J : s*t ≤ (b+d)*y := by
      rcases le_total s t with h|h
      · nlinarith [Nat.mul_le_mul_right t h]
      · nlinarith [Nat.mul_le_mul_left s h]
    have l := Nat.mul_le_mul_left (B^2) H
    have r := Nat.mul_le_mul_left (2*A*B) J
    nlinarith
  · linear_combination e - s^2 * unit
  · linear_combination f - t^2 * unit

/-- A shared neighbour of an omitted b and d, for bd nonsquare,
generates new omitted neighbours of d in every sufficiently large
multiplicative window of one fixed width. -/
theorem lift_windows {a : ℕ → ℕ} (ha : IsA082607 a) {b d y s t : ℕ}
    (mb : b ∉ Set.range a) (ns : ¬ IsSquare (b*d))
    (e : b*y=s^2+1) (f : d*y=t^2+1) :
    ∃ C T : ℕ, ∀ R : ℕ, T ≤ R → ∃ z : ℕ, R < z ∧ z ≤ C*R ∧
      z ∉ Set.range a ∧ (∃ u : ℕ, b*z=u^2+1) ∧ ∃ v : ℕ, d*z=v^2+1 := by
  have bp := one_lt_omitted ha mb (Nat.pos_of_ne_zero (by intro h; simp [h] at e))
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at f)
  obtain ⟨A,B,ap,pp,unit⟩ := unit_exists (Nat.mul_pos (by omega) dp) ns
  let C := 1+2*B^2*b*d+2*A*B*(b+d)
  obtain ⟨L,hL⟩ := ((finite_hits ha mb).image a).bddAbove
  refine ⟨C,L+y,?_⟩
  have cross (R : ℕ) (yr : y ≤ R) :
      ∃ z u v : ℕ, R < z ∧ z ≤ C*R ∧ b*z=u^2+1 ∧ d*z=v^2+1 := by
    induction R,yr using Nat.le_induction with
    | base => exact grow bp dp ap pp unit e f
    | succ R _ ih =>
      obtain ⟨z,u,v,lt,le,g,h⟩ := ih
      by_cases eq : z=R+1
      · subst z
        exact grow bp dp ap pp unit g h
      exact ⟨z,u,v,by omega,le.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),g,h⟩
  intro R big
  obtain ⟨z,u,v,lt,le,g,h⟩ := cross R (by omega)
  refine ⟨z,lt,le,?_,⟨u,g⟩,v,h⟩
  rintro ⟨i,rfl⟩
  have lim : a i ≤ L := hL ⟨i,⟨u,g⟩,rfl⟩
  omega

theorem triangle {b d r : ℕ} (e : b*d=r^2+1) :
    b*(b+d+2*r)=(b+r)^2+1 ∧ d*(b+d+2*r)=(d+r)^2+1 := by
  constructor <;> linear_combination e

/-- If b*c is square, a sufficiently large neighbour z of b has z*c nonsquare. -/
theorem switch {b c z v : ℕ} (bp : 0 < b) (cp : 0 < c) (bc : IsSquare (b*c))
    (ez : b*z=v^2+1) (big : c*c+1 < z) : ¬ IsSquare (z*c) := by
  obtain ⟨m,hm⟩ := bc
  rintro ⟨n,hn⟩
  have E : (m*n)^2=(v*c)^2+c*c := by
    calc
      _ = m*m*(n*n) := by ring
      _ = (v*c)^2+c*c := by rw [←hm,←hn]; linear_combination c^2 * ez
  have vp : c < v := by
    by_contra! bad
    have := Nat.mul_le_mul bad bad
    have := Nat.le_mul_of_pos_left z bp
    rw [sq] at ez
    omega
  have lt : v*c < m*n := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul bad bad]
  have := Nat.mul_le_mul lt lt
  nlinarith [Nat.mul_lt_mul_of_pos_right vp cp]

theorem propagate {a : ℕ → ℕ} (ha : IsA082607 a) {b d c s t : ℕ}
    (mb : b ∉ Set.range a) (e : b*d=s^2+1) (f : c*d=t^2+1) :
    ∃ z : ℕ, z ∉ Set.range a ∧ ∃ v : ℕ, z*c=v^2+1 := by
  have step {x u : ℕ} (mx : x ∉ Set.range a) (ed : x*d=u^2+1)
      (ns : ¬ IsSquare (x*c)) : ∃ z : ℕ, z ∉ Set.range a ∧ ∃ v : ℕ, z*c=v^2+1 := by
    obtain ⟨_,T,h⟩ := lift_windows ha mx ns ed f
    obtain ⟨z,_,_,mz,_,v,g⟩ := h T le_rfl
    exact ⟨z,mz,v,by rw [mul_comm]; exact g⟩
  by_cases bc : IsSquare (b*c)
  · have bp := one_lt_omitted ha mb (Nat.pos_of_ne_zero (by intro h; simp [h] at e))
    have cp : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at f)
    obtain ⟨g,h⟩ := triangle e
    obtain ⟨_,T,k⟩ := lift_windows ha mb (nonsq bp e) g h
    obtain ⟨z,big,_,mz,⟨v,ez⟩,w,ew⟩ := k (T+c*c+1) (by omega)
    have ezd : z*d=w^2+1 := by rw [mul_comm]; exact ew
    exact step mz ezd
      (switch (by omega) cp bc ez (by omega))
  exact step mb e bc

theorem parent {b d s : ℕ} (ed : b*d=s^2+1) (large : 1 < d) :
    ∃ c t : ℕ, c < d ∧ c*d=t^2+1 := by
  have dp : 0 < d := by omega
  have h : d ∣ (s%d)^2+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← Nat.pow_mod, ← Nat.add_mod,
      ←ed, Nat.mul_mod_left]
  obtain ⟨c,hc⟩ := h
  refine ⟨c,s%d,?_,by rw [mul_comm]; exact hc.symm⟩
  have lt := Nat.mod_lt s dp
  have l : (s%d)^2+1 < d*d := by
    have k := Nat.mul_le_mul_right d (show s%d+1 ≤ d from lt)
    rw [Nat.add_mul, Nat.one_mul] at k
    have h := Nat.mul_le_mul_left (s%d) (Nat.le_of_lt lt)
    rw [pow_two]
    omega
  rw [hc] at l
  exact Nat.lt_of_mul_lt_mul_left l

theorem every_row {a : ℕ → ℕ} (ha : IsA082607 a) {m : ℕ}
    (im : InA008784 m) (mm : m ∉ Set.range a) (i : ℕ) :
    ∃ b : ℕ, b ∉ Set.range a ∧ ∃ r : ℕ, b*a i=r^2+1 := by
  let P := fun d : ℕ => ∃ b : ℕ, b ∉ Set.range a ∧ ∃ r : ℕ, b*d=r^2+1
  have walk (d c t : ℕ) (pd : P d) (e : c*d=t^2+1) : P c := by
    obtain ⟨b,mb,r,f⟩ := pd
    exact propagate ha mb f e
  have down (d : ℕ) (pd : P d) : P 1 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      obtain ⟨b,mb,r,f⟩ := pd
      have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at f)
      by_cases l : 1 < d
      · obtain ⟨c,t,lt,e⟩ := parent f l
        exact ih c lt (walk d c t ⟨b,mb,r,f⟩ e)
      have eq : d = 1 := by omega
      subst d
      exact ⟨b,mb,r,f⟩
  obtain ⟨s,k,e⟩ := root_progression im
  change P (a i)
  induction i with
  | zero => rw [ha.1]; exact down k ⟨m,mm,s,e⟩
  | succ i ih =>
    obtain ⟨v,ev⟩ := (ha.2 i).1.2
    exact walk _ _ v ih ev

theorem row_windows {a : ℕ → ℕ} (ha : IsA082607 a) {m : ℕ}
    (im : InA008784 m) (mm : m ∉ Set.range a) (i : ℕ) :
    ∃ C T : ℕ, ∀ R : ℕ, T ≤ R → ∃ z : ℕ, R < z ∧ z ≤ C*R ∧
      z ∉ Set.range a ∧ ∃ v : ℕ, a i*z=v^2+1 := by
  obtain ⟨b,mb,r,f⟩ := every_row ha im mm i
  have bp := one_lt_omitted ha mb (Nat.pos_of_ne_zero (by intro h; simp [h] at f))
  obtain ⟨g,h⟩ := triangle f
  obtain ⟨C,T,k⟩ := lift_windows ha mb (nonsq bp f) g h
  refine ⟨C,T,fun R big => ?_⟩
  obtain ⟨z,l,u,mz,_,t,e⟩ := k R big
  exact ⟨z,l,u,mz,t,e⟩

/-- On just one row, arbitrarily wide multiplicative intervals
whose candidates all have a contact from above. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ i : ℕ, ∀ C T : ℕ,
  ∃ R : ℕ, T ≤ R ∧ ∀ z : ℕ, R < z → z ≤ C*R → (∃ v : ℕ, a i*z=v^2+1) →
    ∃ j w : ℕ, z < a j ∧ z*a j=w^2+1

/-- For each fixed row, beyond a row-dependent bound a contact
from above while z is fresh cannot be its last contact if z is skipped.
The new contact may be from either side when followed by z. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∀ i : ℕ, ∃ B : ℕ, ∀ z : ℕ,
  B < z → (∃ v : ℕ, a i*z=v^2+1) → ∀ j w : ℕ, z < a j → z*a j=w^2+1 →
  (∀ k ≤ j, a k ≠ z) → a (j+1) < z →
  (∃ k : ℕ, a k=z) ∨ ∃ l u : ℕ, j < l ∧ z < a l ∧ z*a l=u^2+1

theorem cover (contact : H1) (again : H2) {a : ℕ → ℕ} (ha : IsA082607 a)
    {m : ℕ} (im : InA008784 m) : m ∈ Set.range a := by
  by_contra mm
  obtain ⟨i,hi⟩ := contact a ha
  obtain ⟨B,hB⟩ := again a ha i
  obtain ⟨C,T,hT⟩ := row_windows ha im mm i
  obtain ⟨R,lb,hR⟩ := hi C (T+B)
  obtain ⟨z,l,u,mz,hz⟩ := hT R (by omega)
  have hits (N : ℕ) : ∃ j w : ℕ, N ≤ j ∧ z < a j ∧ z*a j=w^2+1 := by
    induction N with
    | zero =>
      obtain ⟨j,w,p,q⟩ := hR z l u hz
      exact ⟨j,w,Nat.zero_le _,p,q⟩
    | succ N ih =>
      obtain ⟨j,w,nj,p,q⟩ := ih
      have fr : ∀ k ≤ j, a k ≠ z := fun k _ e => mz ⟨k,e⟩
      have skip : a (j+1) < z :=
        lt_of_le_of_ne ((ha.2 j).2 ⟨fr,w,q⟩) (fun e => mz ⟨_,e⟩)
      rcases hB z (by omega) hz j w p q fr skip with found|⟨k,v,jk,t,g⟩
      · exact False.elim (mz found)
      exact ⟨k,v,by omega,t,g⟩
  obtain ⟨K,hK⟩ := (finite_hits ha mz).bddAbove
  obtain ⟨j,w,lt,_,q⟩ := hits (K+1)
  have : j ≤ K := hK ⟨w,q⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082607.main := by
  intro contact again a ha
  refine ⟨injective_walk ha,?_⟩
  ext k
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨s,e⟩ := (ha.2 i).1.2
    exact neighbor_admissible (Nat.pos_of_ne_zero (by intro h; simp [h] at e)) e
  · exact cover contact again ha

end OMA.R_oeis_a082607_R2
