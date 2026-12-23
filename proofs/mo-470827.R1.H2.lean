import OMAReductions.R_mo_470827_R1

-- Step mo-470827.R1.H2
-- Credit: @damred

/-!
# Regularity of the two-seed zero-additive sequence

For a greedy sequence, mark the integers it visits. Divide these into
windows of length p. We will certify the following facts about each
residue, starting with the second window:
* it is always marked (C), or
* the marks are weakly decreasing (D), or
* the marks are weakly increasing (P), or
* it is never marked.

An essential point is that this does not require us to find where the
changes happen. There can be long transients; all that matters is that
each residue settles. The separate initial window and off-diagonal
clauses in Test ensure that equal summands do not count as a representation.

For the infinite families, write b = 2*a*q+r. In the general case take
p = 2*b + (2*q-1)*a - 1, adding 2*a when 2*r > a. Thus our finite
conditions involve stripes of step 2*a. Rows are affine in q, columns
affine in auxiliary parameters for a,r. The diagrams are explicit
certificates, checked uniformly for all nonnegative parameter values;
no passage from a sample to a general formula is assumed. The last
section specifies the subdivision of parameter space. Exceptional
small first seeds may instead require blocks of several periods.

The source statement is by @journeyseeker29-dotcom, the reduction by
@bigdegenenergy. Thanks to @Ho2ru for the desk notes on fixed-seed and
affine subfamilies and to @survexman for the notes on long transients.
All arguments and certificates below are checked here independently.
-/



namespace Finch

/- A finite monotonicity test.  An unrestricted line is divided into
period-length windows. The first window is prescribed. In later windows
a residue may be always occupied (C), occupied on an initial segment (D),
or occupied on a final segment (P). This step neither assumes nor needs
a bound on the transient. -/

def sums (A B : Set ℤ) : Set ℤ :=
  {n | ∃ x ∈ A, ∃ y ∈ B, x+y=n}

def off (A : Set ℤ) : Set ℤ :=
  {n | ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ x+y=n}

def apart (p : ℤ) (S T : Set ℤ) : Prop :=
  ∀ z ∈ S, z ∉ T ∧ z+p ∉ T

structure Test (a b p : ℤ) (I C D P U J : Set ℤ) : Prop where
  pos : 0 < a
  ab : a < b
  bp : b < p
  bd : ∀ x ∈ I, 0 < x ∧ x < p
  br : ∀ x ∈ C ∪ D ∪ P, 0 ≤ x ∧ x < p
  initial : ∀ x < b, x ∈ I ↔ x=a
  first : ∀ x, b ≤ x → x < p → (x ∈ I ↔ x ∉ off I)
  shift : I ⊆ C ∪ U
  back : C ∪ D ⊆ I ∪ J
  cover : ∀ r, 0 ≤ r → r < p → r ∈ C ∪ D ∪ P ∨
    (r+p ∈ off I ∨ r ∈ sums C I) ∧ (r ∈ sums C I ∨ r+p ∈ sums C I)
  conI : ∀ r ∈ C, r+p ∉ off I
  con : apart p C (sums (C ∪ D ∪ P) ((C ∪ D ∪ P) ∪ I))
  decI : apart p D (off U)
  decU : apart p D (sums D (U ∪ D))
  incR : apart p P (sums P ((C ∪ D ∪ P) ∪ I))
  incJ : apart p P (sums J J)
  incI : ∀ r ∈ P, r+p ∉ sums J I
  twin : ∀ y ∈ I, y ∈ C ∪ D → 2*y-p ∈ P → 2*y ∈ off I

structure Greedy (a b : ℤ) (A : Set ℤ) : Prop where
  small : ∀ x < b, x ∈ A ↔ x=a
  recursion : ∀ x, b ≤ x → (x ∈ A ↔ x ∉ off A)

variable {a b p : ℤ} {I C D P U J A : Set ℤ}

theorem Test.pp (T : Test a b p I C D P U J) : 0 < p := T.pos.trans (T.ab.trans T.bp)

theorem Test.positive (T : Test a b p I C D P U J) (G : Greedy a b A)
    {x : ℤ} (hx : x ∈ A) : 0 < x := by
  by_cases h : x < b
  · rw [(G.small x h).mp hx]; exact T.pos
  · exact lt_of_lt_of_le (T.pos.trans T.ab) (le_of_not_gt h)

theorem Test.firstWindow (T : Test a b p I C D P U J) (G : Greedy a b A)
    (x : ℤ) (hx : x < p) : x ∈ A ↔ x ∈ I := by
  induction x using WellFounded.induction (measure (fun n : ℤ => n.toNat)).wf with
  | h x ih =>
    by_cases h : x < b
    · rw [G.small x h, T.initial x h]
    have he : x ∈ off A ↔ x ∈ off I := by
      constructor
      · rintro ⟨t, ht, u, hu, hne, rfl⟩
        have ht' := T.positive G ht
        have hu' := T.positive G hu
        exact ⟨t, (ih t (show t.toNat < (t+u).toNat by omega) (by omega)).mp ht,
          u, (ih u (show u.toNat < (t+u).toNat by omega) (by omega)).mp hu, hne, rfl⟩
      · rintro ⟨t, ht, u, hu, hne, rfl⟩
        have ht' := (T.bd _ ht).1
        have hu' := (T.bd _ hu).1
        exact ⟨t, (ih t (show t.toNat < (t+u).toNat by omega) (by omega)).mpr ht,
          u, (ih u (show u.toNat < (t+u).toNat by omega) (by omega)).mpr hu, hne, rfl⟩
    rw [G.recursion x (by omega), T.first x (by omega) hx, he]

theorem Test.inside (T : Test a b p I C D P U J) (G : Greedy a b A) : I ⊆ A :=
  fun x hx => (T.firstWindow G x (T.bd _ hx).2).mpr hx

theorem Test.pair (T : Test a b p I C D P U J) (G : Greedy a b A)
    {x : ℤ} (h : x ∈ off I) : x ∈ off A := by
  obtain ⟨y,hy,z,hz,hn,he⟩ := h
  exact ⟨y,T.inside G hy,z,T.inside G hz,hn,he⟩

def Stable (A C D P : Set ℤ) (p n : ℤ) : Prop :=
  p ≤ n →
    (n ∈ A → n%p ∈ C ∪ D ∪ P) ∧
    (n%p ∈ C → n ∈ A) ∧
    (2*p ≤ n → n%p ∈ D → n ∈ A → n-p ∈ A) ∧
    (2*p ≤ n → n%p ∈ P → n-p ∈ A → n ∈ A)

def Earlier (A C D P : Set ℤ) (p n : ℤ) : Prop :=
  ∀ x, 0 < x → x < n → Stable A C D P p x

theorem mod_eq_or {x : ℤ} (_hp : 0 < p) (hx : 0 ≤ x) (hu : x < 2*p) :
    x % p = x ∨ x % p = x-p := by
  by_cases h : x < p
  · exact Or.inl (Int.emod_eq_of_lt hx h)
  · exact Or.inr ((Int.sub_emod_right x p).symm.trans
      (Int.emod_eq_of_lt (by omega) (by omega)))

theorem apart.apply {S T : Set ℤ} (h : apart p S T)
    {x y : ℤ} (hp : 0 < p) (hr : (x+y)%p ∈ S)
    (ht : x%p+y%p ∈ T) : False := by
  have h₁ := Int.emod_nonneg x hp.ne'
  have h₂ := Int.emod_nonneg y hp.ne'
  have h₃ := Int.emod_lt_of_pos x hp
  have h₄ := Int.emod_lt_of_pos y hp
  rw [Int.add_emod] at hr
  rcases mod_eq_or hp (show 0 ≤ x%p+y%p by omega) (by omega) with h'|h'
  · rw [h'] at hr
    exact (h _ hr).1 ht
  · rw [h'] at hr
    exact (h _ hr).2 (by simpa)

end Finch


namespace Finch

variable {a b p n : ℤ} {I C D P U J A : Set ℤ}
variable (T : Test a b p I C D P U J) (G : Greedy a b A)
variable (H : Earlier A C D P p n)

include T G H

theorem Test.earlier {x : ℤ} (hx : x ∈ A) (hxn : x < n) :
    x % p ∈ (C ∪ D ∪ P) ∪ I := by
  by_cases h : x < p
  · rw [Int.emod_eq_of_lt (T.positive G hx).le h]
    exact Or.inr ((T.firstWindow G x h).mp hx)
  · exact Or.inl ((H x (T.positive G hx) hxn (by omega)).1 hx)

theorem Test.insideRay (hp : p ≤ n) (hn : n ∈ A) : n%p ∈ C ∪ D ∪ P := by
  have pp := T.pp
  have hb := T.bp
  have hne := (G.recursion n (by omega)).mp hn
  have lo := Int.emod_nonneg n pp.ne'
  have hi := Int.emod_lt_of_pos n pp
  obtain h|⟨h₁,h₂⟩ := T.cover (n%p) lo hi
  · exact h
  exfalso
  apply hne
  have aux (d : ℤ) (hd : d ≤ n-p) (he : d % p = n % p)
      (h : d ∈ sums C I) : n ∈ off A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    have hx' := T.br x (Or.inl (Or.inl hx))
    have hy' := T.bd y hy
    have heq : (n-y)%p=x := by
      rw [Int.sub_emod, ←he, ← Int.sub_emod, add_sub_cancel_right,
        Int.emod_eq_of_lt hx'.1 hx'.2]
    refine ⟨n-y,?_,y,T.inside G hy,by omega,by omega⟩
    apply (H (n-y) (by omega) (by omega) (by omega)).2.1
    rwa [heq]
  by_cases small : n < 2*p
  · have hmod : n % p = n-p := by
      rw [← Int.sub_emod_right n p, Int.emod_eq_of_lt (by omega) (by omega)]
    rcases h₁ with h₁|h₁
    · apply T.pair G
      simpa [hmod] using h₁
    · exact aux (n%p) (by omega) (Int.emod_emod ..) h₁
  · have low : n%p + p ≤ n-p := by
      by_cases h : n < 3*p
      · have hmod : (n-p-p)%p = n-p-p := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.sub_emod_right, Int.sub_emod_right] at hmod
        omega
      · omega
    rcases h₂ with h₂|h₂
    · exact aux (n%p) (by omega) (Int.emod_emod ..) h₂
    · exact aux (n%p+p) low (by simp) h₂

theorem Test.constantRay (hp : p ≤ n) (hn : n%p ∈ C) : n ∈ A := by
  have pp := T.pp
  have hb := T.bp
  apply (G.recursion n (by omega)).mpr
  rintro ⟨x,hx,y,hy,hne,rfl⟩
  have px := T.positive G hx
  have py := T.positive G hy
  have hxy := T.earlier G H hx (by omega)
  have hyx := T.earlier G H hy (by omega)
  by_cases h : p ≤ x
  · exact T.con.apply pp hn ⟨_,(H x px (by omega) h).1 hx,_,hyx,rfl⟩
  by_cases g : p ≤ y
  · rw [add_comm] at hn
    exact T.con.apply pp hn ⟨_,(H y py (by omega) g).1 hy,_,hxy,rfl⟩
  have hmod : (x+y)%p = x+y-p := by
    rw [← Int.sub_emod_right (x+y) p, Int.emod_eq_of_lt (by omega) (by omega)]
  exact T.conI _ hn ⟨x,(T.firstWindow G x (by omega)).mp hx,
    y,(T.firstWindow G y (by omega)).mp hy,hne,by omega⟩

end Finch


namespace Finch

variable {a b p n : ℤ} {I C D P U J A : Set ℤ}
variable (T : Test a b p I C D P U J) (G : Greedy a b A)
variable (H : Earlier A C D P p n)

include T G H

theorem Test.lift {x : ℤ} (hx : x ∈ A) (hu : x+p < n)
    (h : x%p ∈ C ∨ (p ≤ x ∧ x%p ∈ P)) : x+p ∈ A := by
  have h₀ := T.positive G hx
  have pp := T.pp
  have hi := H (x+p) (by omega) hu (by omega)
  rcases h with hc|⟨hp,hr⟩
  · exact hi.2.1 (by simpa)
  · exact hi.2.2.2 (by omega) (by simpa) (by simpa)

theorem Test.moveUp {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hs : x+y=n-p)
    (h : x%p ∈ C ∨ (p ≤ x ∧ x%p ∈ P)) : n ∈ off A := by
  have hx' := T.positive G hx
  have hy' := T.positive G hy
  by_cases eq : x+p=y
  · subst y
    have hi : (x+p)%p ∈ C ∨ (p ≤ x+p ∧ (x+p)%p ∈ P) := by
      rw [Int.add_emod_right]
      exact h.imp id (fun g => ⟨by omega,g.2⟩)
    exact ⟨x,hx,_,T.lift G H hy (by omega) hi,by have := T.pp; omega,by omega⟩
  · exact ⟨_,T.lift G H hx (by omega) h,y,hy,eq,by omega⟩

theorem Test.decrease (hp : 2*p ≤ n) (hd : n%p ∈ D) (hn : n ∈ A) : n-p ∈ A := by
  have pp := T.pp
  have hb := T.bp
  have hne := (G.recursion n (by omega)).mp hn
  apply (G.recursion (n-p) (by omega)).mpr
  rintro ⟨x,hx,y,hy,hxy,hs⟩
  have px := T.positive G hx
  have py := T.positive G hy
  have hm : (x+y)%p ∈ D := by rwa [hs,Int.sub_emod_right]
  have aux {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) (he : i+j=n-p) :
      (i<p ∧ i%p ∈ U) ∨ i%p ∈ D := by
    have hj' := T.positive G hj
    by_cases h : i%p ∈ C ∨ (p ≤ i ∧ i%p ∈ P)
    · exact (hne (T.moveUp G H hi hj he h)).elim
    by_cases small : i < p
    · have hi' := T.shift ((T.firstWindow G _ small).mp hi)
      rw [← Int.emod_eq_of_lt (T.positive G hi).le small] at hi'
      exact Or.inl ⟨small,hi'.resolve_left (fun hc => h (Or.inl hc))⟩
    · have hK := (H i (T.positive G hi) (by omega) (by omega)).1 hi
      rcases hK with (hc|hd')|hr
      · exact (h (Or.inl hc)).elim
      · exact Or.inr hd'
      · exact (h (Or.inr ⟨by omega,hr⟩)).elim
  rcases aux hx hy hs with ⟨h₁,a₁⟩|a₁
  · rcases aux hy hx (by omega) with ⟨h₂,a₂⟩|a₂
    · exact T.decI.apply pp hm ⟨_,a₁,_,a₂,by rwa [Int.emod_eq_of_lt px.le h₁,
        Int.emod_eq_of_lt py.le h₂],rfl⟩
    · rw [add_comm] at hm
      exact T.decU.apply pp hm ⟨_,a₂,_,Or.inl a₁,rfl⟩
  · have h₂ : y%p ∈ U ∪ D := (aux hy hx (by omega)).imp And.right id
    exact T.decU.apply pp hm ⟨_,a₁,_,h₂,rfl⟩

end Finch


namespace Finch

variable {a b p n : ℤ} {I C D P U J A : Set ℤ}
variable (T : Test a b p I C D P U J) (G : Greedy a b A)
variable (H : Earlier A C D P p n)

include T G H

theorem Test.auxRise {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (hs : x+y=n) (hp : n%p ∈ P) (h : p ≤ x) :
    x%p ∈ C ∪ D ∧ (x-p ∉ A → x < 2*p ∧ x%p ∈ J) := by
  have px := T.positive G hx
  have py := T.positive G hy
  have hK := (H x px (by omega) h).1 hx
  have h₀ : x%p ∈ C ∪ D := by
    rcases hK with hK|hK
    · exact hK
    · rw [← hs] at hp
      exact (T.incR.apply T.pp hp ⟨_,hK,_,T.earlier G H hy (by omega),rfl⟩).elim
  refine ⟨h₀,fun hna => ?_⟩
  have small : x < 2*p := by
    by_contra! high
    apply hna
    rcases h₀ with hc|hd
    · have := T.pp
      apply (H (x-p) (by omega) (by omega) (by omega)).2.1
      rwa [Int.sub_emod_right]
    · exact (H x px (by omega) h).2.2.1 high hd hx
  refine ⟨small, ?_⟩
  rcases T.back h₀ with hi|hj
  · rw [← Int.sub_emod_right x p, Int.emod_eq_of_lt (by omega) (by omega)] at hi
    exact (hna (T.inside G hi)).elim
  · exact hj

theorem Test.incrPair {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (lt : x < y) (hs : x+y=n) (hn : 2*p ≤ n) (hp : n%p ∈ P) :
    n-p ∈ off A := by
  have pp := T.pp
  have px := T.positive G hx
  have py := T.positive G hy
  have hm : (x+y)%p ∈ P := by rwa [hs]
  have hpy : p ≤ y := by omega
  by_cases has : x-p ∈ A
  · exact ⟨_,has,_,hy,by omega,by omega⟩
  obtain ⟨hy₀,hy₁⟩ := T.auxRise G H hy hx (by omega) hp hpy
  by_cases high : p ≤ x
  · have hJ := (T.auxRise G H hx hy hs hp high).2 has
    have hdiff (hjy : y%p ∈ J) : False :=
      T.incJ.apply pp hm ⟨_,hJ.2,_,hjy,rfl⟩
    have lower : y-p ∈ A := by
      by_contra no
      exact hdiff (hy₁ no).2
    have ne : x ≠ y-p := by
      intro he
      apply hdiff
      rw [he,Int.sub_emod_right] at hJ
      exact hJ.2
    exact ⟨_,hx,_,lower,ne,by omega⟩
  · have hi := (T.firstWindow G _ (by omega)).mp hx
    by_cases low : y-p ∈ A
    · by_cases eq : x=y-p
      · have hy' : y%p=x := by
          rw [← Int.sub_emod_right y p, ← eq, Int.emod_eq_of_lt px.le (by omega)]
        rw [hy'] at hy₀
        have hrem : n%p=2*x-p := by
          rw [←Int.sub_emod_right n p, ←Int.sub_emod_right (n-p) p,
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hrem] at hp
        rw [show n-p=2*x by omega]
        exact T.pair G (T.twin _ hi hy₀ hp)
      · exact ⟨_,hx,_,low,eq,by omega⟩
    · obtain ⟨lt',hJ⟩ := hy₁ low
      have hrem : n%p=n-p-p := by
        rw [←Int.sub_emod_right n p, ←Int.sub_emod_right (n-p) p,
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [←Int.sub_emod_right y p, Int.emod_eq_of_lt (by omega) (by omega)] at hJ
      exact (T.incI _ hp ⟨_,hJ,_,hi,by omega⟩).elim

theorem Test.increase (hn : 2*p ≤ n) (hp : n%p ∈ P) (ha : n-p ∈ A) : n ∈ A := by
  have pp := T.pp
  have hb := T.bp
  have hne := (G.recursion (n-p) (by omega)).mp ha
  apply (G.recursion n (by omega)).mpr
  rintro ⟨x,hx,y,hy,hxy,hs⟩
  apply hne
  rcases lt_or_gt_of_ne hxy with h|h
  · exact T.incrPair G H hx hy h hs hn hp
  · exact T.incrPair G H hy hx h (by omega) hn hp

omit H in
theorem Test.stable (x : ℤ) : Stable A C D P p x := by
  induction x using WellFounded.induction (measure (fun t : ℤ => t.toNat)).wf with
  | h x ih =>
    intro hp
    have hs : Earlier A C D P p x :=
      fun i h₁ h₂ => ih i (show i.toNat < x.toNat by omega)
    exact ⟨T.insideRay G hs hp, T.constantRay G hs hp, T.decrease G hs, T.increase G hs⟩

end Finch


namespace Finch

variable {a b p : ℤ} {I C D P U J A : Set ℤ}
variable (T : Test a b p I C D P U J) (G : Greedy a b A)
include T G

theorem Test.same (r : ℤ) (hr : 0 ≤ r) (h' : r < p) :
    ∃ threshold : ℤ, ∀ n : ℤ, threshold ≤ n → n%p = r → (n ∈ A ↔ n+p ∈ A) := by
  have pp := T.pp
  have stable (n : ℤ) (h : p ≤ n) (hn : n%p = r) :
      (n ∈ A → r ∈ C ∪ D ∪ P) ∧
      (r ∈ C → n ∈ A) ∧
      (r ∈ D → n+p ∈ A → n ∈ A) ∧
      (r ∈ P → n ∈ A → n+p ∈ A) := by
    have g := T.stable G n h
    have h₁ := T.stable G (n+p) (by omega)
    rw [hn] at g
    rw [Int.add_emod_right, hn, add_sub_cancel_right] at h₁
    exact ⟨g.1, g.2.1, h₁.2.2.1 (by omega), h₁.2.2.2 (by omega)⟩
  have plus (n : ℤ) (hn : n%p=r) : (n+p)%p=r := by rwa [Int.add_emod_right]
  by_cases hc : r ∈ C
  · exact ⟨p,fun n h hn => iff_of_true ((stable n h hn).2.1 hc)
      ((stable _ (by omega) (plus n hn)).2.1 hc)⟩
  by_cases hd : r ∈ D
  · by_cases bad : ∃ t, p ≤ t ∧ t%p=r ∧ t ∉ A
    · obtain ⟨t,ht,htm,ha⟩ := bad
      have hh (n : ℤ) (h : t ≤ n) (hn : n%p=r) : n ∉ A := by
        induction n using WellFounded.induction (measure (fun i : ℤ => i.toNat)).wf with
        | h n ih =>
          by_cases he : t=n
          · exact he ▸ ha
          have hdiff : p ∣ n-t := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod,hn,htm]; simp)
          have hgap := Int.le_of_dvd (show 0 < n-t by omega) hdiff
          have hm : (n-p)%p=r := by rwa [Int.sub_emod_right]
          intro hA
          apply ih (n-p) (show (n-p).toNat < n.toNat by omega) (by omega) hm
          apply (stable _ (by omega) hm).2.2.1 hd
          simpa
      exact ⟨t,fun n h hn => iff_of_false (hh n h hn) (hh _ (by omega) (plus n hn))⟩
    · push Not at bad
      exact ⟨p,fun n h hn => iff_of_true (bad n h hn) (bad _ (by omega) (plus n hn))⟩
  by_cases hp : r ∈ P
  · by_cases pos : ∃ t, p ≤ t ∧ t%p=r ∧ t ∈ A
    · obtain ⟨t,ht,htm,ha⟩ := pos
      have hh (n : ℤ) (h : t ≤ n) (hn : n%p=r) : n ∈ A := by
        induction n using WellFounded.induction (measure (fun i : ℤ => i.toNat)).wf with
        | h n ih =>
          by_cases he : t=n
          · exact he ▸ ha
          have hdiff : p ∣ n-t := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod,hn,htm];simp)
          have hgap := Int.le_of_dvd (show 0 < n-t by omega) hdiff
          have hm : (n-p)%p=r := by rwa [Int.sub_emod_right]
          have hh := ih (n-p) (show (n-p).toNat < n.toNat by omega) (by omega) hm
          simpa using (stable _ (by omega) hm).2.2.2 hp hh
      exact ⟨t,fun n h hn => iff_of_true (hh n h hn) (hh _ (by omega) (plus n hn))⟩
    · push Not at pos
      exact ⟨p,fun n h hn => iff_of_false (pos n h hn) (pos _ (by omega) (plus n hn))⟩
  have no : r ∉ C ∪ D ∪ P := by simp [hc,hd,hp]
  exact ⟨p, fun n h hn => iff_of_false (mt (stable n h hn).1 no)
    (mt (stable _ (by omega) (plus n hn)).1 no)⟩

theorem Test.periodic : ∃ t : ℤ, ∀ n : ℤ, t ≤ n → (n ∈ A ↔ n+p ∈ A) := by
  choose f hf using fun r : Fin p.toNat => T.same G (r.val : ℤ) (by omega) (by omega)
  let : Nonempty (Fin p.toNat) := ⟨⟨0,by have := T.pp;omega⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨f i,fun n hn => ?_⟩
  have h₀ := Int.emod_nonneg n T.pp.ne'
  have h₁ := Int.emod_lt_of_pos n T.pp
  let r : Fin p.toNat := ⟨(n%p).toNat,by omega⟩
  exact hf r n ((hi r (Finset.mem_univ _)).trans hn) (by simp [r,h₀])

end Finch


namespace Finch

open OMA.S_mo_470827

def samples (u : ℕ → ℕ) : Set ℤ := {x | ∃ i, (u i : ℤ) = x}

def cand (u : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | u (n - 1) < m ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}

theorem greedy {a b : ℕ} (ha : 0 < a) (hab : a < b) {u : ℕ → ℕ}
    (hu : IsZeroAdditive a b u) : StrictMono u ∧ Greedy a b (samples u) := by
  obtain ⟨h₀,h₁,hrec⟩ := hu
  have hmem (n) (hn : 2 ≤ n) : u n ∈ cand u n := by
    rw [hrec n hn]
    apply Nat.sInf_mem
    let t := ∑ i ∈ Finset.range n, u i
    have bound (i : ℕ) (hi : i < n) : u i ≤ t :=
      Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    refine ⟨2*t+1, ?_, ?_⟩
    · have := bound (n-1) (by omega); omega
    · rintro ⟨i,j,hi,hj,h⟩
      have := bound i (by omega)
      have := bound j hj
      omega
  have hs : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases h : n=0
    · simpa [h,h₀,h₁]
    · simpa using (hmem (n+1) (by omega)).1
  have pos (i) : 0 < u i := lt_of_lt_of_le (h₀.symm ▸ ha : 0 < u 0)
    (hs.monotone (Nat.zero_le i))
  have unique (n i j : ℕ) (hij : i < j) (he : u i + u j = u n) : False := by
    have := pos i
    have hj : j < n := hs.lt_iff_lt.mp (by omega)
    exact (hmem n (by omega)).2 ⟨i,j,hij,hj,he⟩
  refine ⟨hs,?_,?_⟩
  · intro x hx
    constructor
    · rintro ⟨n,rfl⟩
      have : n < 1 := hs.lt_iff_lt.mp (by omega)
      interval_cases n
      omega
    · rintro rfl; exact ⟨0,by omega⟩
  · intro x hx
    constructor
    · rintro ⟨n,rfl⟩ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hne,h⟩
      rcases lt_trichotomy i j with h'|h'|h'
      · exact unique n i j h' (by omega)
      · subst j; exact hne rfl
      · exact unique n j i h' (by omega)
    · intro h
      have ex : ∃ n, x ≤ (u n : ℤ) := ⟨x.toNat,by have : x.toNat ≤ u x.toNat := hs.id_le x.toNat; omega⟩
      classical
      let n := Nat.find ex
      have hn : x ≤ (u n : ℤ) := Nat.find_spec ex
      refine ⟨n,?_⟩
      by_contra bad
      have hn2 : 2 ≤ n := by
        have : 1 < n := hs.lt_iff_lt.mp (by omega)
        omega
      have prev : ¬ x ≤ (u (n-1) : ℤ) := Nat.find_min ex (show n-1 < n by omega)
      have candx : x.toNat ∈ cand u n := by
        refine ⟨by omega, ?_⟩
        rintro ⟨i,j,hij,_,he⟩
        exact h ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,by have := hs hij; omega,by omega⟩
      have upper : u n ≤ x.toNat := (hrec n hn2).trans_le (Nat.sInf_le candx)
      omega

end Finch


namespace Finch

open OMA.S_mo_470827

def Target (a b : ℤ) : Prop :=
  ∀ A, Greedy a b A → ∃ p : ℤ, 0 < p ∧ ∃ t : ℤ, ∀ n : ℤ, t ≤ n → (n ∈ A ↔ n+p ∈ A)

theorem Test.target {a b p : ℤ} {I C D P U J : Set ℤ}
    (T : Test a b p I C D P U J) : Target a b :=
  fun _ G => ⟨p,T.pp,T.periodic G⟩

theorem Target.regular {a b : ℕ} (T : Target a b) (ha : 0 < a) (hab : a < b)
    {u : ℕ → ℕ} (hu : IsZeroAdditive a b u) : OMA.S_mo_470827.IsRegular u := by
  obtain ⟨hs,G⟩ := greedy ha hab hu
  obtain ⟨p,hp,t,h⟩ := T _ G
  let N := t.toNat
  have big (n : ℕ) (hn : N ≤ n) : t ≤ (u n : ℤ) := by
    have : n ≤ u n := hs.id_le n
    dsimp only [N] at hn
    omega
  have up (n : ℕ) (hn : N ≤ n) : ∃ i, (u i : ℤ) = (u n : ℤ)+p :=
    (h _ (big n hn)).mp ⟨n,rfl⟩
  obtain ⟨j,hj⟩ := up N le_rfl
  let k := j-N
  have jk : N < j := hs.lt_iff_lt.mp (by omega)
  have move (n) (hn : N ≤ n) : (u (n+k) : ℤ) = (u n : ℤ)+p := by
    induction n, hn using Nat.le_induction with
    | base => rwa [show N+k=j by dsimp only [k]; omega]
    | succ n hn ih =>
      rw [Nat.succ_add]
      change (u (n+k+1) : ℤ) = (u (n+1) : ℤ)+p
      obtain ⟨i,hi⟩ := up (n+1) (by omega)
      have hn' := hs (show n < n+1 by omega)
      have hi' : n+k < i := hs.lt_iff_lt.mp (by omega)
      have h₁ := hs.monotone (show n+k+1 ≤ i from hi')
      have h₂ := hs (show n+k < n+k+1 by omega)
      let z : ℤ := (u (n+k+1) : ℤ)-p
      have hz : t ≤ z := by dsimp [z]; have := big n hn; omega
      obtain ⟨l,hl⟩ := (h z hz).mpr (show z+p ∈ samples u from ⟨n+k+1,by dsimp [z];omega⟩)
      dsimp only [z] at hl
      have hl' : n < l := hs.lt_iff_lt.mp (by omega)
      have h₃ := hs.monotone (show n+1 ≤ l from hl')
      omega
  refine ⟨N,k,by dsimp only [k];omega,?_⟩
  intro n hn
  have h₁ := move n hn
  have h₂ := move (n+1) (by omega)
  rw [show n+1+k=n+k+1 by omega] at h₂
  omega

end Finch


namespace Finch

/- Reflect a family of interval computations, with three independently
varying nonnegative parameters Q,X,Y. Rows depend only on Q; the stride
and both ends of a column range may depend on X,Y. No asymptotic
argument is used: certificates include every boundary case. -/

structure Form where
  b : ℤ
  x : ℤ
  y : ℤ

def cn (k : ℤ) : Form := ⟨k,0,0⟩
def Form.v (a : Form) (X Y : ℤ) : ℤ := a.b + a.x * X + a.y * Y
def Form.up (a b : Form) : Form := ⟨a.b+b.b,a.x+b.x,a.y+b.y⟩
def Form.mul (a : Form) (k : ℤ) : Form := ⟨a.b*k,a.x*k,a.y*k⟩
def Form.le (a b : Form) : Bool :=
  decide (a.b ≤ b.b) && decide (a.x ≤ b.x) && decide (a.y ≤ b.y)
def Form.lt (a b : Form) : Bool :=
  decide (a.b < b.b) && decide (a.x ≤ b.x) && decide (a.y ≤ b.y)
def Form.eq (a b : Form) : Bool := (a.b == b.b && a.x == b.x && a.y == b.y)

@[simp] theorem cn_v (k X Y : ℤ) : (cn k).v X Y = k := by simp [cn, Form.v]
@[simp] theorem up_v (a b : Form) (X Y : ℤ) : (a.up b).v X Y = a.v X Y + b.v X Y := by
  simp only [Form.v,Form.up]; ring
@[simp] theorem mul_v (a : Form) (k X Y : ℤ) : (a.mul k).v X Y = a.v X Y * k := by
  simp only [Form.v,Form.mul]; ring

theorem Form.eq_of {a b : Form} (h : a.eq b) : a=b := by
  cases a; cases b; simpa [Form.eq,and_assoc] using h

theorem Form.le_of {a b : Form} (h : a.le b) {X Y : ℤ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    a.v X Y ≤ b.v X Y := by
  simp [Form.le] at h
  exact add_le_add (add_le_add h.1.1 (mul_le_mul_of_nonneg_right h.1.2 hx))
    (mul_le_mul_of_nonneg_right h.2 hy)

theorem Form.lt_of {a b : Form} (h : a.lt b) {X Y : ℤ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    a.v X Y < b.v X Y := by
  simp [Form.lt] at h
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h.1.1
    (mul_le_mul_of_nonneg_right h.1.2 hx)) (mul_le_mul_of_nonneg_right h.2 hy)

structure Eval where
  m : Form
  q : ℤ
  x : ℤ
  y : ℤ
  hq : 0 ≤ q
  hx : 0 ≤ x
  hy : 0 ≤ y
  hm : 0 < m.v x y

def Eval.r (E : Eval) (f : Form) := f.v E.q 0
def Eval.c (E : Eval) (f : Form) := f.v E.x E.y
def Eval.w (E : Eval) := E.c E.m
def Eval.atRC (E : Eval) (i t : ℤ) := E.w * i + t
def Eval.val (E : Eval) (i t : Form) := E.atRC (E.r i) (E.c t)

variable (E : Eval)
@[simp] theorem Eval.r_add (i j : Form) : E.r (i.up j) = E.r i + E.r j := by simp [r]
@[simp] theorem Eval.c_add (i j : Form) : E.c (i.up j) = E.c i + E.c j := by simp [c]
@[simp] theorem Eval.r_cn (k) : E.r (cn k) = k := by simp [r]
@[simp] theorem Eval.c_cn (k) : E.c (cn k) = k := by simp [c]
@[simp] theorem Eval.c_mul (i : Form) (k : ℤ) : E.c (i.mul k) = E.c i * k := by simp [c]
@[simp] theorem Eval.r_mul (i : Form) (k : ℤ) : E.r (i.mul k) = E.r i * k := by simp [r]
@[simp] theorem Eval.val_add (i j l h : Form) :
    E.val (i.up j) (l.up h) = E.val i l + E.val j h := by
  simp only [val,atRC,r_add,c_add]; ring

theorem Eval.rowle {i j : Form} (h : i.le j) : E.r i ≤ E.r j :=
  Form.le_of h E.hq le_rfl
theorem Eval.colle {i j : Form} (h : i.le j) : E.c i ≤ E.c j :=
  Form.le_of h E.hx E.hy
theorem Eval.rowlt {i j : Form} (h : i.lt j) : E.r i < E.r j :=
  Form.lt_of h E.hq le_rfl
theorem Eval.collt {i j : Form} (h : i.lt j) : E.c i < E.c j :=
  Form.lt_of h E.hx E.hy

def before (m i l j h : Form) : Bool :=
  decide (i.x ≤ j.x) && ((m.mul i.b).up l).lt ((m.mul j.b).up h)

theorem Eval.lt_of {i j l h : Form} (H : before E.m i l j h) :
    E.val i l < E.val j h := by
  simp only [before, Bool.and_eq_true, decide_eq_true_eq] at H
  have hh := E.collt H.2
  simp only [c_add,c_mul] at hh
  have hw : 0 < E.w := E.hm
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H.1 E.hq) hw.le
  unfold val
  unfold atRC
  have hi : E.r i = i.b + i.x * E.q := by simp [r,Form.v]
  have hj : E.r j = j.b + j.x * E.q := by simp [r,Form.v]
  rw [hi,hj,mul_add,mul_add]
  unfold w at *
  omega

end Finch


namespace Finch

structure Box where
  i : Form
  j : Form
  l : Form
  h : Form

def point (i l : Form) : Box := ⟨i,i,l,l⟩
def Box.plus (A B : Box) : Box := ⟨A.i.up B.i,A.j.up B.j,A.l.up B.l,A.h.up B.h⟩
def Box.move (A : Box) (i l : Form) : Box := A.plus (point i l)
def Box.has (A : Box) (E : Eval) : Set ℤ :=
  {z | ∃ r t, E.r A.i ≤ r ∧ r ≤ E.r A.j ∧ E.c A.l ≤ t ∧ t ≤ E.c A.h ∧ E.atRC r t = z}

def Box.ok (m : Form) (A : Box) : Bool :=
  A.i.le A.j && A.l.le A.h && A.h.lt (A.l.up m)

def Box.sep (m : Form) (A B : Box) : Bool :=
  before m A.j A.h B.i B.l || before m B.j B.h A.i A.l ||
  let k := (B.l.b-A.h.b) / m.b
  ((m.mul k).up A.h).lt B.l && B.h.lt ((m.mul (k+1)).up A.l)

variable (E : Eval) {A B : Box} {z : ℤ}

theorem mem_point (i l : Form) : E.val i l ∈ (point i l).has E :=
  ⟨_,_,le_rfl,le_rfl,le_rfl,le_rfl,rfl⟩

theorem Eval.bounds (h : z ∈ A.has E) : E.val A.i A.l ≤ z ∧ z ≤ E.val A.j A.h := by
  obtain ⟨r,t,hr,hr',ht,ht',rfl⟩ := h
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hr E.hm.le) ht,
    add_le_add (mul_le_mul_of_nonneg_left hr' E.hm.le) ht'⟩

theorem Eval.separate (h : Box.sep E.m A B) (ha : z ∈ A.has E) (hb : z ∈ B.has E) : False := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (E.lt_of h).not_ge ((E.bounds hb).1.trans (E.bounds ha).2)
    · exact (E.lt_of h).not_ge ((E.bounds ha).1.trans (E.bounds hb).2)
  let k := (B.l.b-A.h.b) / E.m.b
  have hl : E.w * k + E.c A.h < E.c B.l := by
    simpa only [k,w,c_add,c_mul] using E.collt (Bool.and_eq_true_iff.mp h).1
  have hh : E.c B.h < E.w * (k+1) + E.c A.l := by
    simpa only [k,w,c_add,c_mul] using E.collt (Bool.and_eq_true_iff.mp h).2
  obtain ⟨r,t,_,_,ht,ht',rfl⟩ := ha
  obtain ⟨s,u,_,_,hu,hu',he⟩ := hb
  unfold atRC at he
  have hw : 0 < E.w := E.hm
  by_cases hs : r-s ≤ k
  · have hh' := mul_le_mul_of_nonneg_left hs hw.le
    rw [mul_sub] at hh'
    omega
  · have hh' := mul_le_mul_of_nonneg_left (show k+1 ≤ r-s by omega) hw.le
    rw [mul_sub] at hh'
    omega

theorem Eval.move_iff (i l : Form) : z ∈ (A.move i l).has E ↔ z - E.val i l ∈ A.has E := by
  simp only [Box.move,Box.plus,point,Box.has,Set.mem_ofPred_eq,r_add,c_add]
  constructor
  · rintro ⟨r,t,hr,hr',ht,ht',rfl⟩
    refine ⟨r-E.r i,t-E.c l,by omega,by omega,by omega,by omega,?_⟩
    simp only [val,atRC];ring
  · rintro ⟨r,t,hr,hr',ht,ht',he⟩
    refine ⟨r+E.r i,t+E.c l,by omega,by omega,by omega,by omega,?_⟩
    rw [eq_sub_iff_add_eq] at he
    rw [←he]
    simp only [val,atRC];ring

theorem splitInt {a b c d n : ℤ} (hab : a ≤ b) (hcd : c ≤ d) (hl : a+c ≤ n)
    (hu : n ≤ b+d) : ∃ x y, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x+y=n :=
  ⟨max a (n-d),n-max a (n-d),by omega,by omega,by omega,by omega,by omega⟩

theorem Eval.sum_eq (hA : Box.ok E.m A) (hB : Box.ok E.m B) :
    (A.plus B).has E = sums (A.has E) (B.has E) := by
  simp only [Box.ok,Bool.and_eq_true] at hA hB
  ext n
  constructor
  · rintro ⟨r,t,hr,hr',ht,ht',rfl⟩
    simp only [Box.plus,r_add,c_add] at hr hr' ht ht'
    obtain ⟨x,y,hx,hx',hy,hy',h⟩ := splitInt (E.rowle hA.1.1) (E.rowle hB.1.1) hr hr'
    obtain ⟨u,v,hu,hu',hv,hv',h'⟩ := splitInt (E.colle hA.1.2) (E.colle hB.1.2) ht ht'
    refine ⟨_,⟨x,u,hx,hx',hu,hu',rfl⟩,_,⟨y,v,hy,hy',hv,hv',rfl⟩,?_⟩
    rw [←h,←h']; unfold atRC; ring
  · rintro ⟨_,⟨x,u,hx,hx',hu,hu',rfl⟩,_,⟨y,v,hy,hy',hv,hv',rfl⟩,rfl⟩
    refine ⟨x+y,u+v,?_,?_,?_,?_,?_⟩
    all_goals first | (simp only [Box.plus,r_add,c_add]; omega) | (unfold atRC;ring)

end Finch


namespace Finch

def Box.dbl (A : Box) : List Box :=
  let B := A.plus A
  (if A.i.eq A.j then [] else [⟨B.i.up (cn 1),B.j.up (cn (-1)),B.l,B.h⟩]) ++
  (if A.l.eq A.h then [] else [⟨B.i,B.j,B.l.up (cn 1),B.h.up (cn (-1))⟩])

def plane (E : Eval) (S : List Box) : Set ℤ := {z | ∃ A ∈ S, z ∈ A.has E}

variable (E : Eval) {A : Box} {z : ℤ}

theorem splitSame {a b n : ℤ} (ha : a+a+1 ≤ n) (hb : n ≤ b+b+(-1)) :
    ∃ x y, a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b ∧ x + y = n ∧ x < y :=
  ⟨max a (n-b),n-max a (n-b),by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Eval.injectiveRC (ha : Box.ok E.m A)
    {x y u v : ℤ} (hu : E.c A.l ≤ u) (hu' : u ≤ E.c A.h)
    (hv : E.c A.l ≤ v) (hv' : v ≤ E.c A.h)
    (he : E.atRC x u = E.atRC y v) : x = y ∧ u = v := by
  simp only [Box.ok, Bool.and_eq_true] at ha
  have hlt := E.collt ha.2
  rw [c_add] at hlt
  change E.c A.h < E.c A.l + E.w at hlt
  have hw : 0 < E.w := E.hm
  unfold atRC at he
  have h : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · have h' := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hw.le
      rw [mul_add,mul_one] at h'
      omega
    · exact h
    · have h' := mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) hw.le
      rw [mul_add,mul_one] at h'
      omega
  subst y; omega

theorem Eval.dbl_eq (hA : Box.ok E.m A) : plane E A.dbl = off (A.has E) := by
  have hAB := hA
  simp only [Box.ok, Bool.and_eq_true] at hAB
  ext n
  constructor
  · rintro ⟨B,h,hw⟩
    simp only [Box.dbl, List.mem_append] at h
    rcases h with h|h
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst B
        obtain ⟨r,t,hr,hr',ht,ht',rfl⟩ := hw
        simp only [Box.plus,r_add,c_add,r_cn] at hr hr' ht ht'
        obtain ⟨x,y,hx,hx',hy,hy',h,hxy⟩ := splitSame hr hr'
        obtain ⟨u,v,hu,hu',hv,hv',h'⟩ := splitInt (E.colle hAB.1.2) (E.colle hAB.1.2) ht ht'
        refine ⟨_,⟨x,u,hx,hx',hu,hu',rfl⟩,_,⟨y,v,hy,hy',hv,hv',rfl⟩,
          fun he => hxy.ne (E.injectiveRC hA hu hu' hv hv' he).1,?_⟩
        rw [←h,←h'];unfold atRC;ring
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst B
        obtain ⟨r,t,hr,hr',ht,ht',rfl⟩ := hw
        simp only [Box.plus,r_add,c_add,c_cn] at hr hr' ht ht'
        obtain ⟨x,y,hx,hx',hy,hy',h⟩ := splitInt (E.rowle hAB.1.1) (E.rowle hAB.1.1) hr hr'
        obtain ⟨u,v,hu,hu',hv,hv',h',huv⟩ := splitSame ht ht'
        refine ⟨_,⟨x,u,hx,hx',hu,hu',rfl⟩,_,⟨y,v,hy,hy',hv,hv',rfl⟩,
          fun he => huv.ne (E.injectiveRC hA hu hu' hv hv' he).2,?_⟩
        rw [←h,←h'];unfold atRC;ring
  · rintro ⟨_,⟨x,u,hx,hx',hu,hu',rfl⟩,_,⟨y,v,hy,hy',hv,hv',rfl⟩,hne,rfl⟩
    by_cases he : x=y
    · have hne' : u≠v := by rintro rfl; rw [he] at hne; exact hne rfl
      have hd : A.l.eq A.h = false := by
        by_contra! h
        have := congrArg E.c (Form.eq_of (Bool.eq_true_of_not_eq_false h))
        omega
      unfold plane Box.dbl
      simp only [Set.mem_ofPred_eq,hd,Bool.false_eq_true,↓reduceIte]
      refine ⟨_,List.mem_append.mpr (Or.inr (List.mem_singleton_self _)),
        x+y,u+v,?_,?_,?_,?_,?_⟩
      all_goals first | (simp only [Box.plus,r_add,c_add,c_cn];omega) | (unfold atRC;ring)
    · have hd : A.i.eq A.j = false := by
        by_contra! h
        have := congrArg E.r (Form.eq_of (Bool.eq_true_of_not_eq_false h))
        omega
      unfold plane Box.dbl
      simp only [Set.mem_ofPred_eq,hd,Bool.false_eq_true,↓reduceIte]
      refine ⟨_,List.mem_append.mpr (Or.inl (List.mem_singleton_self _)),
        x+y,u+v,?_,?_,?_,?_,?_⟩
      all_goals first | (simp only [Box.plus,r_add,c_add,r_cn];omega) | (unfold atRC;ring)

end Finch


namespace Finch

def clean (m : Form) (S : List Box) := S.all (Box.ok m)
def clearOf (m : Form) (S T : List Box) := S.all fun x => T.all fun y => Box.sep m x y
def independent (m : Form) : List Box → Bool
  | [] => true
  | A::S => clearOf m [A] S && independent m S

def cross (S T : List Box) := S.flatMap fun x => T.map fun y => x.plus y
def pairs : List Box → List Box
  | [] => []
  | A::S => cross [A] S ++ pairs S
def diffSums (S : List Box) := S.flatMap Box.dbl ++ pairs S
def adjust (S : List Box) (i l : Form) := S.map fun x => x.move i l

variable (E : Eval) {S T : List Box} {A : Box} {z : ℤ}

@[simp] theorem plane_nil : plane E [] = ∅ := by ext; simp [plane]
@[simp] theorem plane_single (A : Box) : plane E [A] = A.has E := by ext; simp [plane]
@[simp] theorem plane_app (S T : List Box) : plane E (S++T) = plane E S ∪ plane E T := by
  ext; simp [plane,or_and_right,exists_or]
@[simp] theorem plane_cons (A : Box) (S : List Box) : plane E (A::S) = A.has E ∪ plane E S := by
  simpa only [List.singleton_append,plane_single] using plane_app E [A] S

theorem Eval.adj (i l : Form) : z ∈ plane E (adjust S i l) ↔ z-E.val i l ∈ plane E S := by
  simp only [plane,Set.mem_ofPred_eq,adjust,List.mem_map]
  constructor
  · rintro ⟨_,⟨A,hA,rfl⟩,hz⟩
    exact ⟨A,hA,(E.move_iff i l).mp hz⟩
  · rintro ⟨A,hA,hz⟩
    exact ⟨_,⟨A,hA,rfl⟩,(E.move_iff i l).mpr hz⟩

theorem Eval.clear (h : clearOf E.m S T) (h₁ : z ∈ plane E S) (h₂ : z ∈ plane E T) : False := by
  obtain ⟨A,hA,hx⟩ := h₁
  obtain ⟨B,hB,hy⟩ := h₂
  exact E.separate (List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB) hx hy

theorem Eval.sum (hs : clean E.m S) (ht : clean E.m T) :
    plane E (cross S T) = sums (plane E S) (plane E T) := by
  ext n
  constructor
  · rintro ⟨B,hb,hx⟩
    obtain ⟨A,hA,h'⟩ := List.mem_flatMap.mp hb
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h'
    rw [E.sum_eq (List.all_eq_true.mp hs A hA) (List.all_eq_true.mp ht D hD)] at hx
    obtain ⟨x,hx,y,hy,he⟩ := hx
    exact ⟨x,⟨_,hA,hx⟩,y,⟨_,hD,hy⟩,he⟩
  · rintro ⟨x,⟨A,hA,hx⟩,y,⟨D,hD,hy⟩,rfl⟩
    refine ⟨_, List.mem_flatMap.mpr ⟨A,hA,List.mem_map.mpr ⟨D,hD,rfl⟩⟩,?_⟩
    rw [E.sum_eq (List.all_eq_true.mp hs A hA) (List.all_eq_true.mp ht D hD)]
    exact ⟨x,hx,y,hy,rfl⟩

theorem off_union {X Y : Set ℤ} (h : ∀ z ∈ X, z ∉ Y) :
    off (X ∪ Y) = off X ∪ sums X Y ∪ off Y := by
  ext n
  constructor
  · rintro ⟨x,hx,y,hy,hne,rfl⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl (Or.inl ⟨x,hx,y,hy,hne,rfl⟩)
    · exact Or.inl (Or.inr ⟨x,hx,y,hy,rfl⟩)
    · exact Or.inl (Or.inr ⟨y,hy,x,hx,add_comm _ _⟩)
    · exact Or.inr ⟨x,hx,y,hy,hne,rfl⟩
  · rintro ((⟨x,hx,y,hy,hne,rfl⟩|⟨x,hx,y,hy,rfl⟩)|⟨x,hx,y,hy,hne,rfl⟩)
    · exact ⟨x,Or.inl hx,y,Or.inl hy,hne,rfl⟩
    · exact ⟨x,Or.inl hx,y,Or.inr hy,fun he => h y (he ▸ hx) hy,rfl⟩
    · exact ⟨x,Or.inr hx,y,Or.inr hy,hne,rfl⟩

theorem Eval.diff (hs : clean E.m S) (h : independent E.m S) :
    plane E (diffSums S) = off (plane E S) := by
  induction S with
  | nil => ext; simp [off,diffSums,pairs]
  | cons A S ih =>
    simp only [independent,Bool.and_eq_true] at h
    simp only [clean,List.all_cons,Bool.and_eq_true] at hs
    have hh : ∀ z ∈ A.has E, z ∉ plane E S :=
      fun _ hz => E.clear h.1 (by rwa [plane_single])
    have hsum := E.sum (S:=[A]) (by simpa [clean] using hs.1) (T:=S) hs.2
    rw [plane_single] at hsum
    rw [plane_cons,off_union hh,←ih hs.2 h.2,←hsum,←E.dbl_eq hs.1]
    simp only [diffSums,pairs,List.flatMap_cons,plane_app]
    ext; simp only [Set.mem_union];tauto

end Finch


namespace Finch

/- A cover is checked by peeling off rectangles at a lower left corner.
Shifting integral multiples of m between the coordinates is free. -/

inductive Plan where
  | done
  | tile (which : ℕ) (k : ℤ) (top right : Plan)

def Box.above (A B : Box) : Box :=
  ⟨B.j.up (cn 1),A.j,A.l,A.h⟩
def Box.rightOf (A B : Box) : Box :=
  ⟨A.i,if A.j.le B.j then A.j else B.j,B.h.up (cn 1),A.h⟩
def Box.roll (B : Box) (m : Form) (k : ℤ) : Box := B.move (cn (-k)) (m.mul k)

/- Share 32-cell pages between repeated lookup witnesses. -/
def pages (S : List Box) : ℕ → List Box
  | 0 => S
  | n+1 => (pages S n).drop 32

theorem pages_sub (S : List Box) (n : ℕ) : pages S n ⊆ S := by
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    rw [pages]
    intro x hx
    exact ih (List.mem_of_mem_drop hx)

def lookup (S : List Box) (n : ℕ) := (pages S (n / 32))[n % 32]?

theorem lookup_mem {S : List Box} {n : ℕ} {B : Box} (h : lookup S n = some B) : B ∈ S :=
  pages_sub S (n / 32) (List.mem_of_getElem? h)

def fits (m : Form) (S : List Box) (A : Box) : Plan → Bool
  | .done => A.j.lt A.i || A.h.lt A.l
  | .tile n k t r =>
    match lookup S n with
    | none => false
    | some B =>
      let Y := B.roll m k
      Y.i.le A.i && Y.l.le A.l && fits m S (A.above Y) t && fits m S (A.rightOf Y) r

def covers (m : Form) (S : List Box) : List Box → List Plan → Bool
  | [], [] => true
  | A::T, p::P => fits m S A p && covers m S T P
  | _, _ => false

variable (E : Eval) {S T : List Box} {A B : Box} {z : ℤ}

theorem Eval.roll_iff (k : ℤ) : z ∈ (B.roll E.m k).has E ↔ z ∈ B.has E := by
  have hv : E.val (cn (-k)) (E.m.mul k) = 0 := by simp only [val,atRC,r_cn,c_mul,w];ring
  rw [Box.roll,E.move_iff,hv,sub_zero]

theorem Eval.tile (hi : B.i.le A.i) (hl : B.l.le A.l) (hA : z ∈ A.has E) :
    z ∈ B.has E ∨ z ∈ (A.above B).has E ∨ z ∈ (A.rightOf B).has E := by
  obtain ⟨x,y,hx,hx',hy,hy',rfl⟩ := hA
  by_cases h : E.r B.j < x
  · exact Or.inr (Or.inl ⟨x,y,by simp only [Box.above,r_add,r_cn];omega,hx',hy,hy',rfl⟩)
  by_cases h' : E.c B.h < y
  · refine Or.inr (Or.inr ⟨x,y,hx,?_,?_,hy',rfl⟩)
    · simp only [Box.rightOf];split <;> omega
    · simp only [Box.rightOf,c_add,c_cn];omega
  exact Or.inl ⟨x,y,(E.rowle hi).trans hx,by omega,(E.colle hl).trans hy,by omega,rfl⟩

theorem Eval.fits {p : Plan} (h : Finch.fits E.m S A p) : A.has E ⊆ plane E S := by
  induction p generalizing A with
  | done =>
    rintro _ ⟨x,y,hx,hx',hy,hy',_⟩
    rcases Bool.or_eq_true_iff.mp h with h|h
    · have := E.rowlt h;omega
    · have := E.collt h;omega
  | tile n k t r ih ih' =>
    simp only [Finch.fits] at h
    split at h
    · contradiction
    · rename_i B hb
      simp only [Bool.and_eq_true] at h
      intro z hz
      rcases E.tile h.1.1.1 h.1.1.2 hz with h'|h'|h'
      · exact ⟨B,lookup_mem hb,(E.roll_iff k).mp h'⟩
      · exact ih h.1.2 h'
      · exact ih' h.2 h'

theorem Eval.covers {p : List Plan} (h : Finch.covers E.m S T p) :
    plane E T ⊆ plane E S := by
  induction T generalizing p with
  | nil => simp
  | cons A T ih =>
    cases p with
    | nil => contradiction
    | cons p P =>
      simp only [Finch.covers,Bool.and_eq_true] at h
      rw [plane_cons]
      exact Set.union_subset (E.fits h.1) (ih h.2)

end Finch


namespace Finch

def span (m i l j h : Form) : List Box :=
  let H := h.up (cn (-1))
  if i.eq j then [⟨i,j,l,H⟩]
  else [⟨i,i,l,m.up (cn (-1))⟩,
        ⟨i.up (cn 1),j.up (cn (-1)),cn 0,m.up (cn (-1))⟩,
        ⟨j,j,cn 0,H⟩]

variable (E : Eval) {i l j h : Form} {z : ℤ}

theorem Eval.span (hl : (cn 0).le l) (hn : E.val i l ≤ z) (hu : z < E.val j h) :
    z ∈ plane E (Finch.span E.m i l j h) := by
  have hw : 0 < E.w := E.hm
  have hlo : 0 ≤ E.c l := by simpa only [c_cn] using E.colle hl
  unfold val at hn hu
  unfold atRC at hn hu
  simp only [Finch.span]
  split
  · rename_i h'
    have := congrArg E.r (Form.eq_of h')
    rw [plane_single]
    refine ⟨E.r i,z - E.w * E.r i,le_rfl,this.le,by change E.c l ≤ _;omega,?_,by unfold atRC;omega⟩
    rw [this] at hn ⊢
    simp only [c_add,c_cn]
    omega
  · have hw' : E.c E.m = E.w := rfl
    rw [plane_cons,plane_cons,plane_single]
    by_cases endrow : E.w * E.r j ≤ z
    · refine Or.inr (Or.inr ⟨E.r j,z-E.w*E.r j,le_rfl,le_rfl,?_,?_,by unfold atRC;omega⟩)
      · rw [c_cn];omega
      · rw [c_add,c_cn];omega
    by_cases first : z < E.w * E.r i + E.w
    · refine Or.inl ⟨E.r i,z-E.w*E.r i,le_rfl,le_rfl,by change E.c l ≤ _;omega,?_,by unfold atRC;omega⟩
      rw [c_add,c_cn,hw'];omega
    have h₁ : E.r i+1 ≤ z/E.w :=
      (Int.le_ediv_iff_mul_le hw).mpr (by rw [add_mul,one_mul,mul_comm];omega)
    have h₂ : z/E.w < E.r j :=
      (Int.ediv_lt_iff_lt_mul hw).mpr (by rw [mul_comm];omega)
    refine Or.inr (Or.inl ⟨z/E.w,z%E.w,?_,?_,?_,?_,?_⟩)
    · rw [r_add,r_cn];exact h₁
    · rw [r_add,r_cn];omega
    · rw [c_cn];exact Int.emod_nonneg _ hw.ne'
    · rw [c_add,c_cn,hw'];have := Int.emod_lt_of_pos z hw;omega
    · exact Int.mul_ediv_add_emod _ _

theorem Eval.interval {S : List Box} {p : List Plan} (hl : (cn 0).le l)
    (hcov : Finch.covers E.m S (Finch.span E.m i l j h) p)
    (hn : E.val i l ≤ z) (hu : z < E.val j h) : z ∈ plane E S :=
  E.covers hcov (E.span hl hn hu)

end Finch


namespace Finch

def dropP (T : List Box) (i l : Form) : List Box := adjust T (i.mul (-1)) (l.mul (-1))
def cornerOK (m i l : Form) (S T : List Box) (r t : Form) : Bool :=
  clearOf m [point r t] S ||
  clearOf m [point (r.up r) (t.up t)] (adjust T i l)

def twinOK (m i l : Form) (I S T : List Box) : Bool :=
  I.all fun A =>
    cornerOK m i l S T A.i A.l && cornerOK m i l S T A.i A.h &&
    cornerOK m i l S T A.j A.l && cornerOK m i l S T A.j A.h

variable (E : Eval) {i l : Form} {I S T : List Box} {z : ℤ}

theorem Eval.drop : z ∈ plane E (dropP T i l) ↔ z + E.val i l ∈ plane E T := by
  have he : E.val (i.mul (-1)) (l.mul (-1)) = -E.val i l := by
    simp only [val,atRC,r_mul,c_mul];ring
  rw [dropP,E.adj,he,sub_neg_eq_add]

theorem Eval.corner {r t : Form} (h : cornerOK E.m i l S T r t)
    (hs : E.val r t ∈ plane E S) (ht : 2*E.val r t - E.val i l ∈ plane E T) : False := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact E.clear h (by rw [plane_single]; exact mem_point E _ _) hs
  · apply E.clear h (z:=2*E.val r t)
    · rw [plane_single,two_mul,←val_add];exact mem_point E _ _
    · exact (E.adj i l).mpr ht

theorem Eval.twin (h : twinOK E.m i l I S T) (hz : z ∈ plane E I)
    (hs : z ∈ plane E S) (ht : 2*z - E.val i l ∈ plane E T) : 2*z ∈ off (plane E I) := by
  obtain ⟨A,hA,x,y,hx,hx',hy,hy',rfl⟩ := hz
  have hw : 0 < E.w := E.hm
  have corners := List.all_eq_true.mp h A hA
  simp only [Bool.and_eq_true] at corners
  have hrow (u) (h₁ : E.r A.i ≤ u) (h₂ : u ≤ E.r A.j) :
      E.atRC u y ∈ plane E I := ⟨A,hA,u,y,h₁,h₂,hy,hy',rfl⟩
  have hcol (t) (h₁ : E.c A.l ≤ t) (h₂ : t ≤ E.c A.h) :
      E.atRC x t ∈ plane E I := ⟨A,hA,x,t,hx,hx',h₁,h₂,rfl⟩
  by_cases hr : E.r A.i < x ∧ x < E.r A.j
  · refine ⟨_,hrow (x-1) (by omega) (by omega),_,hrow (x+1) (by omega) (by omega),?_,?_⟩
    · unfold atRC
      rw [mul_sub,mul_add,mul_one]
      omega
    · unfold atRC;ring
  by_cases hc : E.c A.l < y ∧ y < E.c A.h
  · refine ⟨_,hcol (y-1) (by omega) (by omega),_,hcol (y+1) (by omega) (by omega),?_,?_⟩
    · unfold atRC;omega
    · unfold atRC;ring
  rcases show x=E.r A.i ∨ x=E.r A.j by omega with rfl|rfl <;>
    rcases show y=E.c A.l ∨ y=E.c A.h by omega with rfl|rfl
  · exact (E.corner corners.1.1.1 hs ht).elim
  · exact (E.corner corners.1.1.2 hs ht).elim
  · exact (E.corner corners.1.2 hs ht).elim
  · exact (E.corner corners.2 hs ht).elim

end Finch


namespace Finch

def shield (m i l : Form) (S T : List Box) : Bool :=
  clearOf m S T && clearOf m S (dropP T i l)

def rangeOK (m i l : Form) (S : List Box) : Bool :=
  S.all fun A => before m (cn 0) (cn 0) A.i A.l && before m A.j A.h i l

def apartBoxes (m : Form) (S T : List Box) : Prop :=
  ∀ E : Eval, E.m=m → ∀ ⦃z⦄, z ∈ plane E S → z ∉ plane E T

theorem clear_sound {m : Form} {S T : List Box} (h : clearOf m S T) :
    apartBoxes m S T := fun E hm _ => E.clear (hm.symm ▸ h)

variable (E : Eval) {i l : Form} {S T : List Box} {z : ℤ}

theorem Eval.shield {X : Set ℤ} (h : Finch.shield E.m i l S T) (he : plane E T = X) :
    apart (E.val i l) (plane E S) X := by
  rw [←he]
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact fun _ hz => ⟨E.clear h₁ hz,fun h => E.clear h₂ hz (E.drop.mpr h)⟩

@[simp] theorem Eval.zero (t) : E.val (cn 0) t = E.c t := by simp [val,atRC]

theorem Eval.rangeOK (h : Finch.rangeOK E.m i l S) (hz : z ∈ plane E S) :
    0 < z ∧ z < E.val i l := by
  obtain ⟨A,hA,ha⟩ := hz
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h A hA)
  have h₃ := E.lt_of h₁
  rw [E.zero,c_cn] at h₃
  exact ⟨h₃.trans_le (E.bounds ha).1,(E.bounds ha).2.trans_lt (E.lt_of h₂)⟩

theorem Eval.low {a : Form}
    (h : S.all (fun A => before E.m i l A.i (A.l.up (cn 1)))) (hz : z < E.val i l) :
    z ∈ plane E (point (cn 0) a :: S) ↔ z = E.c a := by
  rw [plane_cons]
  constructor
  · rintro (h'|⟨A,hA,ha⟩)
    · obtain ⟨h₁,h₂⟩ := E.bounds h'
      simpa [point] using h₂.antisymm h₁
    · have h₁ := E.lt_of (List.all_eq_true.mp h A hA)
      have h₂ := (E.bounds ha).1
      simp only [val,atRC,c_add,c_cn] at h₁ h₂ hz
      omega
  · rintro rfl; exact Or.inl (by simpa only [zero] using mem_point E (cn 0) a)

theorem clean_join {m : Form} (h : clean m S) (h' : clean m T) :
    clean m (S++T) := by simp [clean,List.all_append,show S.all (Box.ok m) = true from h,
    show T.all (Box.ok m) = true from h']

structure Pattern where
  m : Form
  a : Form
  b : Form
  s : Form
  p : Form
  t : Form
  main : List Box
  C : List Box
  D : List Box
  P : List Box
  U : List Box
  J : List Box

structure Guide where
  first : List Plan
  shift : List Plan
  back : List Plan
  early : List Plan
  late : List Plan

namespace Pattern
variable (F : Pattern)

def I := point (cn 0) F.a :: F.main
def CD := F.C ++ F.D
def K := F.CD ++ F.P
def O := diffSums F.I
def CI := cross F.C F.I
def fall (S : List Box) := dropP S F.p F.t
def events := cross F.K (F.K ++ F.I)
def base := (cn 0).lt F.m && (cn 0).lt F.a && (cn 0).le F.s &&
  before F.m (cn 0) F.a F.b F.s && before F.m F.b F.s F.p F.t &&
  rangeOK F.m F.p F.t F.I && rangeOK F.m F.p F.t F.K &&
  F.main.all (fun A => before F.m F.b F.s A.i (A.l.up (cn 1)))
def sizes := clean F.m F.I && clean F.m F.C && clean F.m F.D && clean F.m F.P &&
  clean F.m F.U && clean F.m F.J && independent F.m F.I && independent F.m F.U
def vary := shield F.m F.p F.t F.D (diffSums F.U) &&
  shield F.m F.p F.t F.D (cross F.D (F.U ++ F.D)) &&
  shield F.m F.p F.t F.P (cross F.P (F.K ++ F.I)) &&
  shield F.m F.p F.t F.P (cross F.J F.J) &&
  clearOf F.m F.P (F.fall (cross F.J F.I)) &&
  twinOK F.m F.p F.t F.I F.CD F.P
def fill (g : Guide) := covers F.m (F.I ++ F.O) (span F.m F.b F.s F.p F.t) g.first &&
  covers F.m (F.C ++ F.U) F.I g.shift && covers F.m (F.I ++ F.J) F.CD g.back &&
  covers F.m (F.K ++ F.fall F.O ++ F.CI) (span F.m (cn 0) (cn 0) F.p F.t) g.early &&
  covers F.m (F.K ++ F.CI ++ F.fall F.CI) (span F.m (cn 0) (cn 0) F.p F.t) g.late

end Pattern

end Finch


namespace Finch.Pattern

variable (F : Pattern)

def Universal := ∀ q x y : ℤ, 0 ≤ q → 0 ≤ x → 0 ≤ y →
  Target (F.a.v x y) (F.m.v x y * F.b.v q 0 + F.s.v x y)

theorem finish (g : Guide) (hb : F.base) (hs : F.sizes) (hv : F.vary) (hg : F.fill g)
    (hi : apartBoxes F.m F.I F.O)
    (hc : apartBoxes F.m F.C (F.fall F.O))
    (hk : apartBoxes F.m F.C F.events)
    (hk' : apartBoxes F.m F.C (F.fall F.events)) : F.Universal := by
  simp only [base,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hM,hA⟩,hS⟩,hAB⟩,hBP⟩,hI⟩,hK⟩,hL⟩ := hb
  simp only [sizes,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨si,sc⟩,sd⟩,sp⟩,su⟩,sj⟩,ii⟩,iu⟩ := hs
  simp only [vary,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨vd,vd'⟩,vp⟩,vp'⟩,vp''⟩,vt⟩ := hv
  simp only [fill,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨gf,gs⟩,gb⟩,ge⟩,gl⟩ := hg
  intro q x y hq hx hy
  let E : Eval := ⟨F.m,q,x,y,hq,hx,hy,by simpa using Form.lt_of hM hx hy⟩
  have cK : clean E.m F.K := clean_join (clean_join sc sd) sp
  have kEq : plane E F.K = plane E F.C ∪ plane E F.D ∪ plane E F.P := by
    simp only [K,CD,plane_app]
  have oEq : plane E F.O = off (plane E F.I) := E.diff si ii
  have ciEq : plane E F.CI = sums (plane E F.C) (plane E F.I) := E.sum sc si
  have evEq : plane E F.events =
      sums (plane E F.C ∪ plane E F.D ∪ plane E F.P)
        ((plane E F.C ∪ plane E F.D ∪ plane E F.P) ∪ plane E F.I) := by
    rw [events,E.sum cK (clean_join cK si),plane_app,kEq]
  change Target (E.c F.a) (E.val F.b F.s)
  apply Test.target (p:=E.val F.p F.t) (I:=plane E F.I) (C:=plane E F.C)
    (D:=plane E F.D) (P:=plane E F.P) (U:=plane E F.U) (J:=plane E F.J)
  constructor
  · simpa only [Eval.c_cn] using E.collt hA
  · simpa only [Eval.zero] using E.lt_of hAB
  · exact E.lt_of hBP
  · exact fun _ h => E.rangeOK hI h
  · rw [←kEq]
    intro z hz
    have h := E.rangeOK hK hz
    exact ⟨h.1.le,h.2⟩
  · exact fun _ h => E.low hL h
  · intro z hz hu
    rw [←oEq]
    constructor
    · exact fun hz => hi E rfl hz
    · intro h
      have hh := E.interval hS gf hz hu
      rw [plane_app] at hh
      exact hh.resolve_right h
  · rw [←plane_app];exact E.covers gs
  · rw [←plane_app,←plane_app];exact E.covers gb
  · intro z hz hu
    have z' : E.val (cn 0) (cn 0) ≤ z := by simpa using hz
    have e := E.interval (by decide : (cn 0).le (cn 0) = true) ge z' hu
    have l := E.interval (by decide : (cn 0).le (cn 0) = true) gl z' hu
    rw [←kEq,←oEq,←ciEq]
    by_cases h : z ∈ plane E F.K
    · exact Or.inl h
    · simp only [plane_app,fall,Set.mem_union,Eval.drop,h,false_or] at e l
      exact Or.inr ⟨e,l⟩
  · intro z hz h
    exact hc E rfl hz (E.drop.mpr (oEq.symm ▸ h))
  · rw [←evEq]
    exact fun _ hz => ⟨hk E rfl hz,fun h => hk' E rfl hz (E.drop.mpr h)⟩
  · exact E.shield vd (E.diff su iu)
  · apply E.shield vd'
    rw [E.sum sd (clean_join su sd),plane_app]
  · apply E.shield vp
    rw [E.sum sp (clean_join cK si),plane_app,kEq]
  · exact E.shield vp' (E.sum sj sj)
  · intro z hz h
    rw [←E.sum sj si] at h
    exact E.clear vp'' hz (E.drop.mpr h)
  · rw [←plane_app];exact fun _ hz => E.twin vt hz

def check (g : Guide) := F.base && F.sizes && F.vary && F.fill g &&
  clearOf F.m F.I F.O && clearOf F.m F.C (F.fall F.O) &&
  clearOf F.m F.C F.events && clearOf F.m F.C (F.fall F.events)

theorem done (g : Guide) (h : F.check g) : F.Universal := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb,hs⟩,hv⟩,hg⟩,hi⟩,hc⟩,hk⟩,hk'⟩ := h
  exact F.finish g hb hs hv hg (clear_sound hi) (clear_sound hc) (clear_sound hk) (clear_sound hk')

end Finch.Pattern


namespace Finch

/- In long transients the same sum rectangles recur thousands of times.
A small union of outer rectangles suffices for separation. In a single-tile
cover we pack its index and carry into 12 bits each step. -/

def unpack : ℕ → ℕ → List Plan
  | 0,_ => []
  | n+1,w =>
    .tile ((w % 4096) / 4) (((w % 4 : ℕ) : ℤ)-2) .done .done :: unpack n (w / 4096)

def enclosed (m : Form) (S T : List Box) : Prop :=
  ∀ E : Eval, E.m=m → plane E S ⊆ plane E T

variable {m i l : Form} {S T U V : List Box}

theorem packed (n w : ℕ) (h : covers m T S (unpack n w)) : enclosed m S T := by
  intro E he
  subst m;exact E.covers h

theorem enclosed.more (h : enclosed m (cross S V) T) (h' : enclosed m (cross U V) T) :
    enclosed m (cross (S ++ U) V) T := by
  intro E he
  rw [cross,List.flatMap_append,plane_app]
  exact Set.union_subset (h E he) (h' E he)

theorem enclosed.restrict (h : enclosed m T U) (ha : apartBoxes m S U) : apartBoxes m S T :=
  fun E he _ hz h' => ha E he hz (h E he h')

theorem enclosed.moved (h : enclosed m T U) (ha : apartBoxes m S (dropP U i l)) :
    apartBoxes m S (dropP T i l) :=
  fun E he _ hz h' => ha E he hz (E.drop.mpr (h E he (E.drop.mp h')))

theorem apartBoxes.append (h : apartBoxes m S T) (h' : apartBoxes m U T) :
    apartBoxes m (S ++ U) T := by
  intro E he z hz
  rw [plane_app] at hz
  exact hz.elim (fun x => h E he x) (fun y => h' E he y)

end Finch


namespace Finch.Words

/- The finitely many exceptional small inputs are certified directly by
binary masks. A shift is a translate and bitwise OR is union. -/

def support (m : ℕ) : Set ℤ := {x | 0 ≤ x ∧ m.testBit x.toNat}

def mask : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| mask xs

def csum (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (m <<< x) ||| csum m xs

def osum (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => ((m % (2^x)) <<< x) ||| osum m xs

variable {n m : ℕ} {x : ℤ}

@[simp] theorem zero : support 0 = ∅ := by
  ext; simp [support]

@[simp] theorem join (n m : ℕ) : support (n ||| m) = support n ∪ support m := by
  ext; simp [support,Nat.testBit_or,and_or_left]

@[simp] theorem meet (n m : ℕ) : support (n &&& m) = support n ∩ support m := by
  ext; simp [support,Nat.testBit_and];tauto

theorem shiftL : x ∈ support (m <<< n) ↔ x - n ∈ support m := by
  simp only [support,Set.mem_ofPred_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (x-n).toNat=x.toNat-n by omega]
  constructor
  · intro h; exact ⟨by omega,h.2.2⟩
  · intro h; exact ⟨by omega,by omega,h.2⟩

theorem shiftR (hx : 0 ≤ x) : x ∈ support (m >>> n) ↔ x + n ∈ support m := by
  simp only [support,Set.mem_ofPred_eq,Nat.testBit_shiftRight]
  rw [show (x+n).toNat=n+x.toNat by omega]
  constructor <;> intro h <;> exact ⟨by omega,h.2⟩

theorem clip : x ∈ support (m % (2^n)) ↔ x ∈ support m ∧ x < n := by
  simp only [support,Set.mem_ofPred_eq,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h',h''⟩; exact ⟨⟨h,h''⟩,by omega⟩
  · rintro ⟨⟨h,h''⟩,h'⟩; exact ⟨h,by omega,h''⟩

theorem single : x ∈ support (2^n) ↔ x=n := by
  simp only [support,Set.mem_ofPred_eq,Nat.testBit_two_pow,decide_eq_true_eq];omega

theorem below : x ∈ support (2^n-1) ↔ 0 ≤ x ∧ x<n := by
  simp only [support,Set.mem_ofPred_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega

theorem atMask (S : List ℕ) : x ∈ support (mask S) ↔ ∃ i ∈ S, x=i := by
  induction S with
  | nil => simp [mask]
  | cons i S ih => simp [mask,single,ih]

theorem atSum (S : List ℕ) : x ∈ support (csum m S) ↔ ∃ i ∈ S, x-i ∈ support m := by
  induction S with
  | nil => simp [csum]
  | cons i S ih => simp [csum,shiftL,ih]

theorem atOff (S : List ℕ) :
    x ∈ support (osum m S) ↔ ∃ i ∈ S, x-i ∈ support m ∧ x-i < i := by
  induction S with
  | nil => simp [osum]
  | cons i S ih => simp [osum,shiftL,clip,ih]

theorem sum (S : List ℕ) (m : ℕ) : support (csum m S) = sums (support (mask S)) (support m) := by
  ext z
  rw [atSum]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨_,(atMask S).mpr ⟨i,hi,rfl⟩,_,h,by omega⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (atMask S).mp hx
    exact ⟨i,hi,by simpa⟩

theorem diff (S : List ℕ) : support (osum (mask S) S) = off (support (mask S)) := by
  ext z
  rw [atOff]
  constructor
  · rintro ⟨i,hi,h,hlt⟩
    exact ⟨_,(atMask S).mpr ⟨i,hi,rfl⟩,_,h,hlt.ne',by omega⟩
  · rintro ⟨x,hx,y,hy,hne,rfl⟩
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨i,hi,rfl⟩ := (atMask S).mp hy
      exact ⟨i,hi,by simpa,by omega⟩
    · obtain ⟨i,hi,rfl⟩ := (atMask S).mp hx
      exact ⟨i,hi,by simpa,by omega⟩

end Finch.Words


namespace Finch.Words

def check (a b p : ℕ) (S T : List ℕ) : Bool :=
  let i := mask S
  let c := mask T
  let h := 2^p-1
  let l := 2^b-1
  let o := osum i S
  let r := csum i T
  let t := csum (c ||| i) T
  decide (0<a) && decide (a<b) && decide (b<p) &&
    (i &&& h == i) && (c &&& h == c) && (i &&& l == 2^a) &&
    (i &&& o == 0) && ((i ||| o ||| l) &&& h == h) &&
    (c &&& (t ||| (t >>> p) ||| (o >>> p)) == 0) &&
    ((c ||| r ||| (o >>> p)) &&& h == h) &&
    ((c ||| r ||| (r >>> p)) &&& h == h)

variable {m n : ℕ} {z : ℤ}

theorem avoid (h : m &&& n = 0) (hz : z ∈ support m) : z ∉ support n := by
  intro h'
  have hm : z ∈ support (m &&& n) := (meet _ _).symm ▸ (show z ∈ support m ∩ support n from ⟨hz,h'⟩)
  simp [h] at hm

theorem complete (h : m &&& n = n) (hz : z ∈ support n) : z ∈ support m := by
  have hm : z ∈ support (m &&& n) := by rwa [h]
  rw [meet] at hm
  exact hm.1

theorem restrict (h : m &&& n = m) (hz : z ∈ support m) : z ∈ support n := by
  have hm : z ∈ support (m &&& n) := by rwa [h]
  rw [meet] at hm
  exact hm.2

theorem certified (a b p : ℕ) (S T : List ℕ) (h : check a b p S T) : Target a b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hp⟩,hi⟩,hc⟩,hl⟩,ho⟩,hf⟩,hk⟩,he⟩,ht⟩ := h
  let I := support (mask S)
  let C := support (mask T)
  have low (x : ℤ) (hx : x < b) : x ∈ I ↔ x = a := by
    rw [←single,←hl,meet,Set.mem_inter_iff,below]
    exact ⟨fun h => ⟨h,h.1,hx⟩,fun h => h.1⟩
  have shield (x : ℤ) (hx : x ∈ C) : x ∉ sums C (C ∪ I) ∧ x+p ∉ sums C (C ∪ I) ∧ x+p ∉ off I := by
    have h := avoid hk hx
    rw [join,join,Set.mem_union,Set.mem_union,shiftR hx.1,shiftR hx.1,
      sum T,diff,join] at h
    exact ⟨fun hh => h (Or.inl (Or.inl hh)), fun hh => h (Or.inl (Or.inr hh)),
      fun hh => h (Or.inr hh)⟩
  apply Test.target (p:=p) (I:=I) (C:=C) (D:=∅) (P:=∅) (U:=I) (J:=C)
  constructor
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hp
  · intro x hx
    have h₀ := (below.mp (restrict hi hx)).2
    refine ⟨?_,h₀⟩
    by_cases h' : x < b
    · have := (low x h').mp hx;omega
    · omega
  · simp only [Set.union_empty]
    exact fun _ hx => below.mp (restrict hc hx)
  · exact low
  · intro x hx hx'
    have hz : x ∈ support (2^p-1) := below.mpr ⟨by omega,hx'⟩
    constructor
    · intro h
      rw [show I = support (mask S) from rfl,←diff]
      exact avoid ho h
    · intro h
      have h' := complete hf hz
      rw [join,join,Set.mem_union,Set.mem_union,below,diff] at h'
      rcases h' with (h'|h')|h'
      · exact h'
      · exact (h h').elim
      · omega
  · exact Set.subset_union_right
  · simp only [Set.union_empty];exact Set.subset_union_right
  · intro x hx hu
    simp only [Set.union_empty]
    by_cases h : x ∈ C
    · exact Or.inl h
    have hz : x ∈ support (2^p-1) := below.mpr ⟨hx,hu⟩
    have h₁ := complete he hz
    have h₂ := complete ht hz
    rw [join,join,Set.mem_union,Set.mem_union,shiftR hx,diff,sum] at h₁
    rw [join,join,Set.mem_union,Set.mem_union,shiftR hx,sum] at h₂
    change x ∉ support (mask T) at h
    exact Or.inr ⟨h₁.elim (fun t => Or.inr (t.resolve_left h)) Or.inl,
      h₂.elim (fun t => Or.inl (t.resolve_left h)) Or.inr⟩
  · exact fun x hx => (shield x hx).2.2
  · simp only [Set.union_empty]
    exact fun x hx => ⟨(shield x hx).1,(shield x hx).2.1⟩
  · simp [apart]
  · simp [apart]
  · simp [apart]
  · simp [apart]
  · simp
  · simp

end Finch.Words


namespace Finch.Diagrams

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny1_2 : Target 1 2 :=
  Words.certified 1 2 3 [1,2] [1] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny1_4 : Target 1 4 :=
  Words.certified 1 4 12 [1,4,6,8,11] [1,4,6,11] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny1_6 : Target 1 6 :=
  Words.certified 1 6 18 [1,6,8,10,12,15,17] [1,6,8,10,15,17] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_4 : Target 2 4 :=
  Words.certified 2 4 6 [2,4,5] [2,5] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_8 : Target 2 8 :=
  Words.certified 2 8 14 [2,8,9,12,13] [2,5,9,12] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_12 : Target 2 12 :=
  Words.certified 2 12 33 [2,12,13,16,17,20,21,24,27,31] [2,9,13,16,17,20,24,27,31] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_5 : Target 2 5 :=
  Words.certified 2 5 15 [2,5,6,9,10,13] [2,5,6,9,13] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_6 : Target 2 6 :=
  Words.certified 2 6 21 [2,6,7,10,11,14,15,19] [2,6,7,10,11,15,19] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_7 : Target 2 7 :=
  Words.certified 2 7 19 [2,7,8,11,12,16,17] [2,3,7,12,16,17] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny2_11 : Target 2 11 :=
  Words.certified 2 11 31 [2,11,12,15,16,19,20,24,25,29] [2,7,11,15,16,20,24,25,29] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_6 : Target 3 6 :=
  Words.certified 3 6 14 [3,6,7,8,12] [2,3,7,12] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_12 : Target 3 12 :=
  Words.certified 3 12 80 [3,12,13,14,18,19,20,24,28,29,35,45,50,51,56,60,61,66,67,77] [2,3,12,13,18,19,28,29,34,35,44,45,50,51,60,61,66,67,76,77] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_18 : Target 3 18 :=
  Words.certified 3 18 244 [3,18,19,20,24,25,26,30,31,32,36,40,41,47,53,69,74,75,80,82,86,90,91,96,97,103,119,124,125,140,141,146,147,152,153,163,169,174,175,190,191,196,197,202,212,213,218,219,224,225,240,241] [2,3,18,19,24,25,30,31,41,46,47,52,53,68,69,74,75,80,90,91,96,97,102,103,118,119,124,125,140,141,146,147,152,153,163,168,169,174,175,190,191,196,197,202,212,213,218,219,224,225,240,241] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_24 : Target 3 24 :=
  Words.certified 3 24 480 [3,24,25,26,30,31,32,36,37,38,42,43,44,48,52,53,59,65,71,93,98,99,104,106,110,116,120,121,126,127,133,139,155,161,166,167,184,188,189,194,195,200,201,206,217,223,229,234,235,251,256,257,262,263,268,274,284,285,291,296,297,302,313,319,324,325,330,331,342,347,352,353,358,359,364,370,381,387,392,393,398,409,415,420,421,426,427,432,438,443,449,454,455,460,466,477] [3,8,9,14,20,25,31,36,37,42,43,48,54,59,65,70,71,76,82,93,99,104,105,110,116,121,127,132,133,138,139,144,150,155,161,166,167,172,178,189,195,200,201,206,212,217,223,228,229,234,235,240,246,251,257,262,263,268,274,285,291,296,297,302,308,313,319,324,325,330,331,336,342,347,353,358,359,364,370,381,387,392,393,398,404,409,415,420,421,426,427,432,438,443,449,454,455,460,466,477] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_30 : Target 3 30 :=
  Words.certified 3 30 360 [3,30,31,32,36,37,38,42,43,44,48,49,50,54,55,56,60,64,65,71,77,83,89,117,122,123,128,130,134,140,146,150,151,156,157,163,169,175,191,197,203,208,209,226,232,236,237,242,243,248,249,254,260,271,277,283,289,294,295,311,317,322,323,328,329,334,340,346,357] [3,8,9,14,20,31,37,43,48,49,54,55,60,66,71,77,82,83,88,89,94,100,106,117,123,128,129,134,140,151,157,163,168,169,174,175,180,186,191,197,202,203,208,209,214,220,226,237,243,248,249,254,260,271,277,283,288,289,294,295,300,306,311,317,322,323,328,329,334,340,346,357] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_36 : Target 3 36 :=
  Words.certified 3 36 432 [3,36,37,38,42,43,44,48,49,50,54,55,56,60,61,62,66,67,68,72,76,77,83,89,95,101,107,141,146,147,152,154,158,164,170,176,180,181,186,187,193,199,205,211,227,233,239,245,250,251,268,274,280,284,285,290,291,296,297,302,308,314,325,331,337,343,349,354,355,371,377,383,388,389,394,395,400,406,412,418,429] [3,8,9,14,20,26,37,43,49,55,60,61,66,67,72,78,83,89,95,100,101,106,107,112,118,124,130,141,147,152,153,158,164,170,181,187,193,199,204,205,210,211,216,222,227,233,239,244,245,250,251,256,262,268,274,285,291,296,297,302,308,314,325,331,337,343,348,349,354,355,360,366,371,377,383,388,389,394,395,400,406,412,418,429] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_42 : Target 3 42 :=
  Words.certified 3 42 504 [3,42,43,44,48,49,50,54,55,56,60,61,62,66,67,68,72,73,74,78,79,80,84,88,89,95,101,107,113,119,125,165,170,171,176,178,182,188,194,200,206,210,211,216,217,223,229,235,241,247,263,269,275,281,287,292,293,310,316,322,328,332,333,338,339,344,345,350,356,362,368,379,385,391,397,403,409,414,415,431,437,443,449,454,455,460,461,466,472,478,484,490,501] [3,8,9,14,20,26,32,43,49,55,61,67,72,73,78,79,84,90,95,101,107,113,118,119,124,125,130,136,142,148,154,165,171,176,177,182,188,194,200,211,217,223,229,235,240,241,246,247,252,258,263,269,275,281,286,287,292,293,298,304,310,316,322,333,339,344,345,350,356,362,368,379,385,391,397,403,408,409,414,415,420,426,431,437,443,449,454,455,460,461,466,472,478,484,490,501] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_7 : Target 3 7 :=
  Words.certified 3 7 16 [3,7,8,9,13,14] [2,3,8,13,14] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_13 : Target 3 13 :=
  Words.certified 3 13 85 [3,13,14,15,19,20,21,25,26,30,31,37,42,48,53,54,59,60,64,65,70,71,76,82] [2,3,8,13,14,19,20,25,30,31,36,37,42,47,48,53,54,59,64,65,70,71,76,81,82] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_19 : Target 3 19 :=
  Words.certified 3 19 150 [3,19,20,21,25,26,27,31,32,33,37,38,42,43,49,55,66,72,77,78,83,84,89,90,94,95,100,101,106,107,112,118,124,129,130,135,141,146,147] [2,3,8,9,14,19,20,25,26,31,32,37,43,48,49,54,55,60,66,71,72,77,78,83,84,89,94,95,100,101,106,107,112,118,123,124,129,130,135,141,146,147] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_25 : Target 3 25 :=
  Words.certified 3 25 198 [3,25,26,27,31,32,33,37,38,39,43,44,45,49,50,54,55,61,67,73,90,96,101,102,107,108,113,114,119,120,124,125,130,131,136,137,142,143,148,154,160,166,171,172,177,183,189,194,195] [2,3,8,9,14,15,20,25,26,31,32,37,38,43,44,49,55,61,66,67,72,73,78,84,90,95,96,101,102,107,108,113,114,119,124,125,130,131,136,137,142,143,148,154,160,165,166,171,172,177,183,189,194,195] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_31 : Target 3 31 :=
  Words.certified 3 31 246 [3,31,32,33,37,38,39,43,44,45,49,50,51,55,56,57,61,62,66,67,73,79,85,91,114,120,125,126,131,132,137,138,143,144,149,150,154,155,160,161,166,167,172,173,178,179,184,190,196,202,208,213,214,219,225,231,237,242,243] [2,3,8,9,14,15,20,21,26,31,32,37,38,43,44,49,50,55,56,61,67,73,79,84,85,90,91,96,102,108,114,119,120,125,126,131,132,137,138,143,144,149,154,155,160,161,166,167,172,173,178,179,184,190,196,202,207,208,213,214,219,225,231,237,242,243] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_37 : Target 3 37 :=
  Words.certified 3 37 294 [3,37,38,39,43,44,45,49,50,51,55,56,57,61,62,63,67,68,69,73,74,78,79,85,91,97,103,109,138,144,149,150,155,156,161,162,167,168,173,174,179,180,184,185,190,191,196,197,202,203,208,209,214,215,220,226,232,238,244,250,255,256,261,267,273,279,285,290,291] [2,3,8,9,14,15,20,21,26,27,32,37,38,43,44,49,50,55,56,61,62,67,68,73,79,85,91,97,102,103,108,109,114,120,126,132,138,143,144,149,150,155,156,161,162,167,168,173,174,179,184,185,190,191,196,197,202,203,208,209,214,215,220,226,232,238,244,249,250,255,256,261,267,273,279,285,290,291] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny3_43 : Target 3 43 :=
  Words.certified 3 43 342 [3,43,44,45,49,50,51,55,56,57,61,62,63,67,68,69,73,74,75,79,80,81,85,86,90,91,97,103,109,115,121,127,162,168,173,174,179,180,185,186,191,192,197,198,203,204,209,210,214,215,220,221,226,227,232,233,238,239,244,245,250,251,256,262,268,274,280,286,292,297,298,303,309,315,321,327,333,338,339] [2,3,8,9,14,15,20,21,26,27,32,33,38,43,44,49,50,55,56,61,62,67,68,73,74,79,80,85,91,97,103,109,115,120,121,126,127,132,138,144,150,156,162,167,168,173,174,179,180,185,186,191,192,197,198,203,204,209,214,215,220,221,226,227,232,233,238,239,244,245,250,251,256,262,268,274,280,286,291,292,297,298,303,309,315,321,327,333,338,339] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_8 : Target 4 8 :=
  Words.certified 4 8 19 [4,8,9,10,11,16] [3,4,9,10,16] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_16 : Target 4 16 :=
  Words.certified 4 16 86 [4,16,17,18,19,24,25,26,27,32,38,39,47,60,61,67,68,69,75,81,82] [3,4,17,18,24,25,26,32,38,39,46,47,60,61,67,68,69,75,81,82] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_24 : Target 4 24 :=
  Words.certified 4 24 603 [4,24,25,26,27,32,33,34,35,40,41,42,43,48,54,55,63,71,92,93,99,100,101,107,108,110,115,121,122,129,130,138,159,160,166,167,168,174,182,188,189,196,197,204,205,219,226,227,233,234,235,241,249,255,256,263,264,271,272,285,286,293,294,300,301,302,308,316,322,323,330,331,338,352,353,360,361,367,368,369,375,383,389,390,397,398,405,419,420,427,428,434,435,436,442,449,450,456,457,464,465,472,486,487,494,495,501,502,509,516,517,523,524,531,532,539,553,554,561,562,568,569,576,583,584,590,591,598,599] [3,10,17,18,25,26,32,33,40,47,48,54,55,62,63,70,77,84,85,92,93,99,100,107,114,115,121,122,129,130,137,144,151,152,159,160,166,167,174,181,182,188,189,196,197,204,211,218,219,226,227,233,234,241,248,249,255,256,263,264,271,278,285,286,293,294,300,301,308,315,316,322,323,330,331,338,345,352,353,360,361,367,368,375,382,383,389,390,397,398,405,412,419,420,427,428,434,435,442,449,450,456,457,464,465,472,479,486,487,494,495,501,502,509,516,517,523,524,531,532,539,546,553,554,561,562,568,569,576,583,584,590,591,598,599] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_32 : Target 4 32 :=
  Words.certified 4 32 637 [4,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,70,71,79,87,95,124,125,131,132,133,139,140,142,147,148,155,161,162,169,170,178,186,208,215,216,222,223,224,230,238,246,252,253,260,261,268,269,276,277,291,298,299,306,307,313,314,315,321,329,337,343,344,351,352,359,360,367,381,382,389,390,397,398,404,405,406,412,420,427,428,434,435,442,443,450,458,472,473,480,481,488,489,495,496,503,510,511,518,519,525,526,533,534,541,549,556,563,564,571,572,579,586,587,594,601,602,609,610,616,617,624,625,632] [2,3,10,17,18,25,26,33,40,41,48,55,56,63,64,70,71,78,79,86,93,94,101,108,109,116,117,124,131,132,139,146,147,154,155,161,162,169,170,177,184,185,192,199,200,207,208,215,222,223,230,237,238,245,246,252,253,260,261,268,275,276,283,290,291,298,299,306,313,314,321,328,329,336,337,343,344,351,352,359,366,367,374,381,382,389,390,397,404,405,412,419,420,427,428,434,435,442,443,450,457,458,465,472,473,480,481,488,495,496,503,510,511,518,519,525,526,533,534,541,548,549,556,563,564,571,572,579,586,587,594,601,602,609,610,616,617,624,625,632] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_40 : Target 4 40 :=
  Words.certified 4 40 966 [4,40,41,42,43,48,49,50,51,56,57,58,59,64,65,66,67,72,73,74,75,80,86,87,95,103,111,119,156,157,163,164,165,171,172,174,179,180,187,188,195,201,202,209,210,218,226,234,256,264,271,272,278,279,280,286,294,302,303,310,316,317,324,325,332,333,340,341,348,349,363,371,379,386,387,393,394,395,401,409,417,425,431,432,439,440,447,448,455,456,463,464,478,485,486,493,494,501,502,508,509,510,516,524,532,540,546,547,554,555,562,563,570,578,592,593,600,601,608,609,616,617,623,624,625,631,639,646,647,654,655,661,662,669,670,677,685,693,707,708,715,716,723,724,731,738,739,746,753,754,761,762,769,770,776,777,784,785,792,800,807,808,815,822,823,830,831,838,846,853,854,861,868,869,876,877,884,885,891,892,899,900,907,914,915,922,923,930,937,938,945,946,953,961] [2,3,10,17,18,25,26,33,40,41,48,49,56,63,64,71,72,79,86,87,94,95,102,109,110,117,118,125,132,133,140,141,148,155,156,163,164,171,178,179,186,187,194,201,202,209,210,217,224,225,232,233,240,247,248,255,256,263,270,271,278,279,286,293,294,301,302,309,316,317,324,325,332,339,340,347,348,355,362,363,370,371,378,385,386,393,394,401,408,409,416,417,424,431,432,439,440,447,454,455,462,463,470,477,478,485,486,493,500,501,508,509,516,523,524,531,532,539,546,547,554,555,562,569,570,577,578,585,592,593,600,601,608,615,616,623,624,631,638,639,646,647,654,661,662,669,670,677,684,685,692,693,700,707,708,715,716,723,730,731,738,739,746,753,754,761,762,769,776,777,784,785,792,799,800,807,808,815,822,823,830,831,838,845,846,853,854,861,868,869,876,877,884,891,892,899,900,907,914,915,922,923,930,937,938,945,946,953,960,961] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_48 : Target 4 48 :=
  Words.certified 4 48 1158 [4,48,49,50,51,56,57,58,59,64,65,66,67,72,73,74,75,80,81,82,83,88,89,90,91,96,102,103,111,119,127,135,143,188,189,195,196,197,203,204,206,211,212,219,220,227,228,235,241,242,249,250,258,266,274,282,304,312,320,327,328,334,335,336,342,350,358,359,366,367,374,380,381,388,389,396,397,404,405,412,413,420,421,435,443,451,459,466,467,473,474,475,481,489,497,505,513,519,520,527,528,535,536,543,544,551,552,559,560,574,581,582,589,590,597,598,605,606,612,613,614,620,628,636,644,652,658,659,666,667,674,675,682,690,698,712,713,720,721,728,729,736,737,744,745,751,752,753,759,767,774,775,782,783,790,791,797,798,805,806,813,821,829,837,851,852,859,860,867,868,875,883,890,891,898,905,906,913,914,921,922,929,930,936,937,944,945,952,960,967,968,975,976,983,990,991,998,999,1006,1014,1022,1029,1030,1037,1044,1045,1052,1053,1060,1061,1068,1075,1076,1083,1084,1091,1098,1099,1106,1107,1114,1115,1122,1129,1130,1137,1138,1145,1153] [2,3,10,11,18,25,26,33,34,41,49,56,57,64,65,72,79,80,87,88,95,96,103,110,111,118,119,126,133,134,141,142,149,150,157,164,165,172,173,180,188,195,196,203,204,211,218,219,226,227,234,242,249,250,257,258,265,272,273,280,281,288,289,296,303,304,311,312,319,326,327,334,335,342,343,350,357,358,365,366,373,381,388,389,396,397,404,411,412,419,420,427,435,442,443,450,451,458,465,466,473,474,481,482,489,496,497,504,505,512,519,520,527,528,535,536,543,550,551,558,559,566,574,581,582,589,590,597,604,605,612,613,620,628,635,636,643,644,651,658,659,666,667,674,675,682,689,690,697,698,705,712,713,720,721,728,729,736,743,744,751,752,759,767,774,775,782,783,790,797,798,805,806,813,821,828,829,836,837,844,851,852,859,860,867,868,875,882,883,890,891,898,905,906,913,914,921,922,929,936,937,944,945,952,960,967,968,975,976,983,990,991,998,999,1006,1014,1021,1022,1029,1030,1037,1044,1045,1052,1053,1060,1061,1068,1075,1076,1083,1084,1091,1098,1099,1106,1107,1114,1115,1122,1129,1130,1137,1138,1145,1153] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem tiny4_56 : Target 4 56 :=
  Words.certified 4 56 1350 [4,56,57,58,59,64,65,66,67,72,73,74,75,80,81,82,83,88,89,90,91,96,97,98,99,104,105,106,107,112,118,119,127,135,143,151,159,167,220,221,227,228,229,235,236,238,243,244,251,252,259,260,267,268,275,281,282,289,290,298,306,314,322,330,352,360,368,376,383,384,390,391,392,398,406,414,415,422,423,430,431,438,444,445,452,453,460,461,468,469,476,477,484,485,492,493,507,515,523,531,539,546,547,553,554,555,561,569,577,585,593,601,607,608,615,616,623,624,631,632,639,640,647,648,655,656,670,677,678,685,686,693,694,701,702,709,710,716,717,718,724,732,740,748,756,764,770,771,778,779,786,787,794,802,810,818,832,833,840,841,848,849,856,857,864,865,872,873,879,880,881,887,895,902,903,910,911,918,919,926,927,933,934,941,942,949,957,965,973,981,995,996,1003,1004,1011,1012,1019,1027,1035,1042,1043,1050,1057,1058,1065,1066,1073,1074,1081,1082,1089,1090,1096,1097,1104,1105,1112,1120,1127,1128,1135,1136,1143,1144,1151,1158,1159,1166,1167,1174,1182,1190,1198,1205,1206,1213,1220,1221,1228,1229,1236,1237,1244,1252,1259,1260,1267,1268,1275,1282,1283,1290,1291,1298,1299,1306,1307,1314,1321,1322,1329,1330,1337,1345] [2,3,10,11,18,19,26,33,34,41,42,49,57,65,72,73,80,81,88,95,96,103,104,111,112,119,127,134,135,142,143,150,157,158,165,166,173,174,181,182,189,196,197,204,205,212,220,227,228,235,236,243,244,251,258,259,266,267,274,282,290,297,298,305,306,313,320,321,328,329,336,337,344,352,359,360,367,368,375,382,383,390,391,398,399,406,407,414,421,422,429,430,437,445,452,453,460,461,468,469,476,483,484,491,492,499,507,515,522,523,530,531,538,545,546,553,554,561,562,569,577,584,585,592,593,600,607,608,615,616,623,624,631,632,639,646,647,654,655,662,670,677,678,685,686,693,694,701,708,709,716,717,724,732,740,747,748,755,756,763,770,771,778,779,786,787,794,802,809,810,817,818,825,832,833,840,841,848,849,856,857,864,871,872,879,880,887,895,902,903,910,911,918,919,926,933,934,941,942,949,957,965,972,973,980,981,988,995,996,1003,1004,1011,1012,1019,1027,1034,1035,1042,1043,1050,1057,1058,1065,1066,1073,1074,1081,1082,1089,1096,1097,1104,1105,1112,1120,1127,1128,1135,1136,1143,1144,1151,1158,1159,1166,1167,1174,1182,1190,1197,1198,1205,1206,1213,1220,1221,1228,1229,1236,1237,1244,1252,1259,1260,1267,1268,1275,1282,1283,1290,1291,1298,1299,1306,1307,1314,1321,1322,1329,1330,1337,1345] (by decide +kernel)

end Finch.Diagrams


namespace Finch.Diagrams

def e := Plan.done
def f := Plan.tile

def pzero : Pattern :=
  ⟨⟨6,4,3⟩,⟨2,1,1⟩,cn 0,⟨3,2,1⟩,cn 0,⟨6,4,3⟩,
   [⟨cn 0,cn 0,⟨3,2,1⟩,⟨4,3,2⟩⟩],
   [⟨cn 0,cn 0,⟨2,2,1⟩,⟨3,3,2⟩⟩],
   [],
   [],
   [⟨cn 0,cn 0,⟨2,1,1⟩,⟨2,1,1⟩⟩,⟨cn 0,cn 0,⟨3,2,1⟩,⟨4,3,2⟩⟩],
   [⟨cn 0,cn 0,⟨2,2,1⟩,⟨3,3,2⟩⟩]⟩

def gzero : Guide :=
  ⟨[(f 1 0 e (f 3 0 e e))],
   [(f 1 0 e e),(f 2 0 e e)],
   [(f 2 0 e e)],
   [(f 2 0 e (f 1 0 e (f 0 0 e (f 3 0 e e))))],
   [(f 4 0 e (f 0 0 e (f 1 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uzero : pzero.Universal :=
  (pzero.done gzero (by decide +kernel))

def ps321 : Pattern :=
  ⟨cn 6,cn 3,cn 1,cn 2,cn 3,cn 6,
   [⟨cn 1,cn 2,cn 2,cn 4⟩,⟨cn 3,cn 3,cn 2,cn 3⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 2,cn 2,cn 3⟩,⟨cn 3,cn 3,cn 2,cn 3⟩],
   [],
   [⟨cn 0,cn 0,cn 2,cn 2⟩],
   [⟨cn 1,cn 2,cn 4,cn 4⟩],
   []⟩

def gs321 : Guide :=
  ⟨[(f 1 0 e (f 6 0 e e)),(f 6 (-1) e (f 1 0 e (f 4 0 e e))),(f 6 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 1 0 e (f 3 0 e e)),(f 2 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 0 e (f 0 0 e (f 9 1 e e))),(f 9 0 e (f 1 0 e (f 9 1 (f 14 0 e e) e))),(f 14 (-1) e (f 2 0 e (f 14 0 e e)))],
   [(f 17 0 e (f 3 0 e (f 0 0 e (f 17 1 e e)))),(f 20 0 e (f 1 0 e (f 20 1 (f 8 0 e e) e))),(f 8 (-1) e (f 2 0 e (f 8 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us321 : ps321.Universal :=
  (ps321.done gs321 (by decide +kernel))

def ps322 : Pattern :=
  ⟨cn 6,cn 3,cn 2,cn 2,cn 6,cn 6,
   [⟨cn 2,cn 4,cn 2,cn 4⟩,⟨cn 5,cn 5,cn 2,cn 3⟩,⟨cn 6,cn 6,cn 3,cn 3⟩],
   [⟨cn 0,cn 1,cn 3,cn 3⟩,⟨cn 2,cn 4,cn 2,cn 3⟩,⟨cn 5,cn 5,cn 2,cn 3⟩,⟨cn 6,cn 6,cn 3,cn 3⟩],
   [⟨cn 3,cn 3,cn 4,cn 4⟩],
   [⟨cn 0,cn 1,cn 2,cn 2⟩,⟨cn 6,cn 6,cn 2,cn 2⟩],
   [⟨cn 2,cn 4,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 3,cn 3⟩]⟩

def gs322 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 7 (-1) e (f 1 0 (f 2 0 e (f 4 0 e e)) (f 7 0 e e))),(f 4 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 1 0 e (f 4 0 e e)),(f 2 0 e e),(f 3 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 7 0 e (f 0 0 e (f 7 1 e e))),(f 13 0 (f 17 (-1) e (f 1 0 (f 2 0 e (f 21 0 e e)) (f 21 0 e e))) (f 7 0 (f 1 0 e (f 13 1 (f 4 0 e (f 9 1 e e)) e)) (f 0 0 e (f 13 1 e e)))),(f 21 (-1) e (f 6 0 e (f 3 0 e (f 21 0 e e))))],
   [(f 28 0 e (f 5 0 e (f 0 0 e (f 28 1 e e)))),(f 32 0 (f 8 (-1) e (f 1 0 (f 2 0 e (f 12 0 e e)) (f 12 0 e e))) (f 5 0 (f 1 0 e (f 32 1 (f 33 1 e e) e)) (f 0 0 e (f 28 1 e e)))),(f 12 (-1) e (f 6 0 e (f 3 0 e (f 12 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us322 : ps322.Universal :=
  (ps322.done gs322 (by decide +kernel))

def ps323 : Pattern :=
  ⟨cn 6,cn 3,cn 3,cn 2,cn 9,cn 6,
   [⟨cn 3,cn 6,cn 2,cn 4⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 9,cn 3,cn 3⟩],
   [⟨cn 0,cn 2,cn 3,cn 3⟩,⟨cn 3,cn 6,cn 2,cn 3⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 9,cn 3,cn 3⟩],
   [⟨cn 4,cn 5,cn 4,cn 4⟩],
   [⟨cn 0,cn 2,cn 2,cn 2⟩,⟨cn 8,cn 9,cn 2,cn 2⟩],
   [⟨cn 3,cn 6,cn 4,cn 4⟩],
   [⟨cn 1,cn 2,cn 3,cn 3⟩]⟩

def gs323 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 2 0 e (f 4 0 e e)) (f 8 0 e e))),(f 4 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 1 0 e (f 4 0 e e)),(f 2 0 e e),(f 3 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 7 0 e (f 0 0 e (f 7 1 e e))),(f 14 0 (f 18 (-1) e (f 1 0 (f 2 0 (f 6 0 e (f 3 0 e (f 22 0 e e))) (f 22 0 e e)) (f 4 0 (f 22 0 e e) (f 15 1 e e)))) (f 7 0 (f 1 0 e (f 14 1 (f 4 0 e (f 9 1 e e)) e)) (f 0 0 e (f 14 1 e e)))),(f 22 (-1) e (f 6 0 e (f 3 0 e (f 22 0 e e))))],
   [(f 28 0 e (f 5 0 e (f 0 0 e (f 28 1 e e)))),(f 32 0 (f 8 (-1) e (f 1 0 (f 2 0 (f 6 0 e (f 3 0 e (f 12 0 e e))) (f 12 0 e e)) (f 4 0 (f 12 0 e e) (f 8 0 e e)))) (f 5 0 (f 1 0 e (f 32 1 (f 33 1 e e) e)) (f 0 0 e (f 28 1 e e)))),(f 12 (-1) e (f 6 0 e (f 3 0 e (f 12 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us323 : ps323.Universal :=
  (ps323.done gs323 (by decide +kernel))

def ps324 : Pattern :=
  ⟨cn 6,cn 3,⟨4,1,0⟩,cn 2,⟨12,3,0⟩,cn 6,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 2,cn 4⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,⟨3,1,0⟩,cn 3,cn 3⟩,⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 2,cn 3⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 3,cn 3⟩],
   [⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 4,cn 4⟩],
   [⟨cn 0,⟨3,1,0⟩,cn 2,cn 2⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 2,cn 2⟩],
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 4,cn 4⟩],
   [⟨cn 1,⟨3,1,0⟩,cn 3,cn 3⟩]⟩

def gs324 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 2 0 e (f 4 0 e e)) (f 8 0 e e))),(f 4 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 1 0 e (f 4 0 e e)),(f 2 0 e e),(f 3 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 7 0 e (f 0 0 e (f 7 1 e e))),(f 7 0 (f 15 0 (f 22 (-1) e (f 2 0 (f 6 0 e (f 3 0 e (f 22 0 e e))) (f 22 0 e e))) (f 1 0 e (f 14 1 (f 4 0 (f 22 0 e e) (f 15 1 e e)) e))) (f 0 0 e (f 14 1 e e))),(f 22 (-1) e (f 6 0 e (f 3 0 e (f 22 0 e e))))],
   [(f 28 0 e (f 5 0 e (f 0 0 e (f 28 1 e e)))),(f 32 0 (f 8 (-1) e (f 1 0 (f 2 0 (f 6 0 e (f 3 0 e (f 12 0 e e))) (f 12 0 e e)) (f 4 0 (f 12 0 e e) (f 8 0 e e)))) (f 5 0 (f 1 0 e (f 32 1 (f 33 1 e e) e)) (f 0 0 e (f 28 1 e e)))),(f 12 (-1) e (f 6 0 e (f 3 0 e (f 12 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us324 : ps324.Universal :=
  (ps324.done gs324 (by decide +kernel))

def ps331 : Pattern :=
  ⟨cn 6,cn 3,cn 1,cn 3,cn 4,cn 2,
   [⟨cn 1,cn 2,cn 3,cn 5⟩,⟨cn 3,cn 3,cn 4,cn 5⟩],
   [⟨cn 0,cn 0,cn 3,cn 4⟩,⟨cn 1,cn 1,cn 3,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩,⟨cn 3,cn 3,cn 4,cn 5⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 5,cn 5⟩,⟨cn 2,cn 2,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩]⟩

def gs331 : Guide :=
  ⟨[(f 1 0 e e),(f 6 (-1) e (f 1 0 (f 4 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 14 (-1) e (f 3 0 e e)) (f 1 0 (f 11 (-1) e (f 2 0 e e)) (f 9 0 e e))),(f 14 (-1) e e)],
   [(f 23 (-1) e (f 0 0 e (f 21 0 e e))),(f 26 (-1) (f 8 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) (f 26 0 e e))),(f 8 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us331 : ps331.Universal :=
  (ps331.done gs331 (by decide +kernel))

def ps332 : Pattern :=
  ⟨cn 6,cn 3,cn 2,cn 3,cn 7,cn 2,
   [⟨cn 2,cn 4,cn 3,cn 5⟩,⟨cn 5,cn 5,cn 4,cn 5⟩,⟨cn 6,cn 6,cn 5,cn 5⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 3,cn 4⟩,⟨cn 2,cn 2,cn 3,cn 4⟩,⟨cn 3,cn 3,cn 3,cn 5⟩,⟨cn 4,cn 4,cn 4,cn 5⟩,⟨cn 5,cn 5,cn 4,cn 5⟩,⟨cn 6,cn 6,cn 5,cn 5⟩],
   [],
   [],
   [⟨cn 2,cn 2,cn 5,cn 5⟩,⟨cn 4,cn 4,cn 3,cn 3⟩],
   [⟨cn 1,cn 1,cn 3,cn 4⟩]⟩

def gs332 : Guide :=
  ⟨[(f 1 0 e e),(f 7 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 21 (-1) e (f 4 0 (f 5 0 (f 29 (-1) e (f 6 0 e e)) e) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 13 0 e e)) (f 8 0 e e))),(f 25 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 12 (-1) e (f 4 0 (f 5 0 (f 20 (-1) e (f 6 0 e e)) e) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 49 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us332 : ps332.Universal :=
  (ps332.done gs332 (by decide +kernel))

def ps333 : Pattern :=
  ⟨cn 6,cn 3,cn 3,cn 3,cn 10,cn 2,
   [⟨cn 3,cn 6,cn 3,cn 5⟩,⟨cn 7,cn 7,cn 4,cn 5⟩,⟨cn 8,cn 9,cn 5,cn 5⟩],
   [⟨cn 0,cn 1,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 3,cn 4⟩,⟨cn 3,cn 3,cn 3,cn 4⟩,⟨cn 4,cn 5,cn 3,cn 5⟩,⟨cn 6,cn 6,cn 4,cn 5⟩,⟨cn 7,cn 7,cn 4,cn 5⟩,⟨cn 8,cn 9,cn 5,cn 5⟩],
   [],
   [],
   [⟨cn 3,cn 3,cn 5,cn 5⟩,⟨cn 6,cn 6,cn 3,cn 3⟩],
   [⟨cn 1,cn 1,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 3,cn 4⟩]⟩

def gs333 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 5 0 (f 30 (-1) e (f 6 0 e e)) e) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 5 0 (f 20 (-1) e (f 6 0 e e)) e) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 49 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us333 : ps333.Universal :=
  (ps333.done gs333 (by decide +kernel))

def ps334 : Pattern :=
  ⟨cn 6,cn 3,⟨4,1,0⟩,cn 3,⟨13,3,0⟩,cn 2,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 3,cn 5⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 4,cn 5⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 5,cn 5⟩],
   [⟨cn 0,⟨2,1,0⟩,cn 3,cn 3⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 4⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 3,cn 4⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 3,cn 5⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 4,cn 5⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 4,cn 5⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 5,cn 5⟩],
   [],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 5,cn 5⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 3,cn 3⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 3,cn 3⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 4⟩]⟩

def gs334 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 5 0 (f 30 (-1) e (f 6 0 e e)) e) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 5 0 (f 20 (-1) e (f 6 0 e e)) e) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 49 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us334 : ps334.Universal :=
  (ps334.done gs334 (by decide +kernel))

def ps341 : Pattern :=
  ⟨cn 6,cn 3,cn 1,cn 4,cn 4,cn 4,
   [⟨cn 1,cn 2,cn 4,cn 6⟩,⟨cn 3,cn 3,cn 6,cn 7⟩],
   [⟨cn 0,cn 0,cn 3,cn 4⟩,⟨cn 1,cn 1,cn 4,cn 5⟩,⟨cn 2,cn 2,cn 5,cn 6⟩,⟨cn 3,cn 3,cn 6,cn 7⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 6,cn 6⟩,⟨cn 2,cn 2,cn 4,cn 4⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩]⟩

def gs341 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 2 (-1) e (f 3 (-1) e e))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 1 0 (f 11 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 14 (-1) e e))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 26 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 8 (-1) e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us341 : ps341.Universal :=
  (ps341.done gs341 (by decide +kernel))

def ps342 : Pattern :=
  ⟨cn 6,cn 3,cn 2,cn 4,cn 7,cn 4,
   [⟨cn 2,cn 4,cn 4,cn 6⟩,⟨cn 5,cn 5,cn 6,cn 7⟩,⟨cn 6,cn 6,cn 7,cn 7⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩,⟨cn 3,cn 3,cn 4,cn 6⟩,⟨cn 4,cn 4,cn 5,cn 6⟩,⟨cn 5,cn 5,cn 6,cn 7⟩,⟨cn 6,cn 6,cn 7,cn 7⟩],
   [],
   [],
   [⟨cn 2,cn 2,cn 6,cn 6⟩,⟨cn 4,cn 4,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 4,cn 4⟩]⟩

def gs342 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) e (f 4 (-1) e e)) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 25 (-1) e e)) (f 17 (-1) e (f 25 (-1) e e))) (f 28 (-1) e (f 21 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 8 0 e e))),(f 29 (-2) e (f 6 (-1) e (f 25 (-1) e e)))],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 16 (-1) e e)) (f 8 (-1) e (f 16 (-1) e e))) (f 60 (-1) e (f 57 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 52 0 e e))),(f 20 (-2) e (f 6 (-1) e (f 16 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us342 : ps342.Universal :=
  (ps342.done gs342 (by decide +kernel))

def ps343 : Pattern :=
  ⟨cn 6,cn 3,cn 3,cn 4,cn 10,cn 4,
   [⟨cn 3,cn 6,cn 4,cn 6⟩,⟨cn 7,cn 7,cn 6,cn 7⟩,⟨cn 8,cn 9,cn 7,cn 7⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 4,cn 4⟩,⟨cn 3,cn 3,cn 4,cn 5⟩,⟨cn 4,cn 4,cn 4,cn 6⟩,⟨cn 5,cn 6,cn 5,cn 6⟩,⟨cn 7,cn 7,cn 6,cn 7⟩,⟨cn 8,cn 9,cn 7,cn 7⟩],
   [⟨cn 5,cn 5,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 4,cn 4⟩],
   [⟨cn 3,cn 3,cn 6,cn 6⟩,⟨cn 5,cn 6,cn 4,cn 4⟩],
   [⟨cn 2,cn 2,cn 4,cn 4⟩]⟩

def gs343 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 24 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us343 : ps343.Universal :=
  (ps343.done gs343 (by decide +kernel))

def ps344 : Pattern :=
  ⟨cn 6,cn 3,⟨4,1,0⟩,cn 4,⟨13,3,0⟩,cn 4,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 4,cn 6⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 6,cn 7⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 7,cn 7⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 4⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 4,cn 5⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 4,cn 6⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 5,cn 6⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 6,cn 7⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 7,cn 7⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 4,cn 4⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 4,cn 4⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 6,cn 6⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 4,cn 4⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 4⟩]⟩

def gs344 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 18 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us344 : ps344.Universal :=
  (ps344.done gs344 (by decide +kernel))

def ps351 : Pattern :=
  ⟨cn 6,cn 3,cn 1,cn 5,cn 4,cn 6,
   [⟨cn 1,cn 2,cn 5,cn 7⟩,⟨cn 3,cn 3,cn 8,cn 9⟩],
   [⟨cn 0,cn 0,cn 3,cn 4⟩,⟨cn 1,cn 1,cn 5,cn 6⟩,⟨cn 2,cn 2,cn 6,cn 7⟩,⟨cn 3,cn 3,cn 8,cn 9⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 7,cn 7⟩,⟨cn 2,cn 2,cn 5,cn 5⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩]⟩

def gs351 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e e)) (f 9 (-1) e (f 11 (-1) e e))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e e)) (f 26 (-1) e (f 5 (-1) e e))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us351 : ps351.Universal :=
  (ps351.done gs351 (by decide +kernel))

def ps352 : Pattern :=
  ⟨cn 6,cn 3,cn 2,cn 5,cn 7,cn 6,
   [⟨cn 2,cn 4,cn 5,cn 7⟩,⟨cn 5,cn 5,cn 8,cn 9⟩,⟨cn 6,cn 6,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 5,cn 6⟩,⟨cn 3,cn 3,cn 5,cn 7⟩,⟨cn 4,cn 4,cn 7,cn 7⟩,⟨cn 5,cn 5,cn 8,cn 9⟩,⟨cn 6,cn 6,cn 9,cn 9⟩],
   [⟨cn 4,cn 4,cn 6,cn 6⟩],
   [⟨cn 1,cn 1,cn 5,cn 5⟩],
   [⟨cn 2,cn 2,cn 7,cn 7⟩,⟨cn 4,cn 4,cn 5,cn 6⟩],
   []⟩

def gs352 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 6 (-1) (f 22 (-2) e (f 4 (-1) e (f 22 (-1) e e))) (f 3 (-1) e (f 18 (-1) e (f 16 (-1) e e)))) (f 25 (-1) e (f 10 (-1) e e))) (f 14 (-1) e (f 2 0 e e))) (f 14 (-1) e (f 9 0 (f 1 0 e e) e))),(f 26 (-2) e (f 5 (-1) e (f 22 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 50 (-2) (f 13 (-2) e (f 4 (-1) e (f 13 (-1) e e))) (f 3 (-1) e (f 9 (-1) e (f 13 (-1) e e)))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) e))),(f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us352 : ps352.Universal :=
  (ps352.done gs352 (by decide +kernel))

def ps353 : Pattern :=
  ⟨cn 6,cn 3,cn 3,cn 5,cn 10,cn 6,
   [⟨cn 3,cn 6,cn 5,cn 7⟩,⟨cn 7,cn 7,cn 8,cn 9⟩,⟨cn 8,cn 9,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 3,cn 3,cn 5,cn 6⟩,⟨cn 4,cn 4,cn 5,cn 7⟩,⟨cn 5,cn 6,cn 7,cn 7⟩,⟨cn 7,cn 7,cn 8,cn 9⟩,⟨cn 8,cn 9,cn 9,cn 9⟩],
   [⟨cn 5,cn 5,cn 6,cn 6⟩],
   [⟨cn 1,cn 2,cn 5,cn 5⟩],
   [⟨cn 3,cn 3,cn 7,cn 7⟩,⟨cn 5,cn 6,cn 5,cn 6⟩],
   []⟩

def gs353 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 6 (-1) (f 17 (-2) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 3 (-1) (f 23 (-2) e (f 4 (-1) e (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e e)))) (f 3 (-1) e (f 19 (-1) e (f 17 (-1) e e)))) (f 26 (-1) e (f 10 (-1) e e))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 9 0 (f 1 0 e e) e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 50 (-2) (f 54 (-2) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 3 (-1) (f 13 (-2) e (f 4 (-1) e (f 13 (-1) e e))) (f 9 (-1) e (f 13 (-1) e e)))) (f 3 (-1) e (f 53 (-1) e (f 51 (-1) e e)))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) e))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us353 : ps353.Universal :=
  (ps353.done gs353 (by decide +kernel))

def ps354 : Pattern :=
  ⟨cn 6,cn 3,⟨4,1,0⟩,cn 5,⟨13,3,0⟩,cn 6,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 5,cn 7⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 8,cn 9⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 5,cn 6⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 5,cn 7⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 7,cn 7⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 8,cn 9⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 9,cn 9⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 6,cn 6⟩],
   [⟨cn 1,⟨3,1,0⟩,cn 5,cn 5⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 7,cn 7⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 5,cn 6⟩],
   []⟩

def gs354 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 8 (-1) (f 9 (-1) (f 1 (-1) (f 2 (-1) (f 6 (-1) (f 17 (-2) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 3 (-1) (f 23 (-2) e (f 4 (-1) e (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e e)))) (f 3 (-1) e (f 19 (-1) e (f 17 (-1) e e)))) (f 26 (-1) e (f 10 (-1) e e))) (f 15 (-1) e (f 2 0 e e))) (f 16 (-1) e (f 1 0 e e))) (f 15 (-1) e (f 7 0 e e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 50 (-2) (f 54 (-2) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 3 (-1) (f 13 (-2) e (f 4 (-1) e (f 13 (-1) e e))) (f 9 (-1) e (f 51 (-1) e e)))) (f 3 (-1) e (f 53 (-1) e (f 51 (-1) e e)))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) e))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us354 : ps354.Universal :=
  (ps354.done gs354 (by decide +kernel))

def ps411 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 1,cn 2,cn 5,
   [⟨cn 1,cn 1,cn 1,cn 4⟩,⟨cn 2,cn 2,cn 1,cn 2⟩],
   [⟨cn 0,cn 0,cn 3,cn 4⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,cn 2,cn 1,cn 2⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 1,cn 1⟩,⟨cn 1,cn 1,cn 4,cn 4⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩]⟩

def gs411 : Guide :=
  ⟨[(f 1 0 e (f 5 0 e e)),e,(f 5 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e (f 7 1 e e))),(f 7 0 e (f 1 0 e (f 9 0 e e))),(f 9 (-1) e (f 2 0 e (f 12 0 e e)))],
   [(f 16 0 e (f 0 0 e (f 19 1 e e))),(f 19 0 e (f 1 0 e (f 4 0 e e))),(f 4 (-1) e (f 2 0 e (f 7 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us411 : ps411.Universal :=
  (ps411.done gs411 (by decide +kernel))

def ps412 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 1,cn 5,cn 5,
   [⟨cn 2,cn 3,cn 1,cn 4⟩,⟨cn 4,cn 4,cn 1,cn 2⟩,⟨cn 5,cn 5,cn 0,cn 1⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 1,cn 1,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 2,cn 3⟩,⟨cn 3,cn 3,cn 1,cn 3⟩,⟨cn 4,cn 4,cn 1,cn 2⟩,⟨cn 5,cn 5,cn 0,cn 1⟩],
   [],
   [⟨cn 0,cn 0,cn 3,cn 3⟩],
   [⟨cn 2,cn 2,cn 1,cn 1⟩,⟨cn 2,cn 3,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 3,cn 3⟩]⟩

def gs412 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) e (f 1 0 (f 2 0 e (f 5 0 e e)) (f 8 0 e e))),(f 3 0 e (f 4 0 e e))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 0 e (f 0 0 e (f 14 1 e e))),(f 14 0 (f 18 (-1) e (f 3 0 (f 4 0 e (f 26 0 e e)) (f 22 0 e e))) (f 8 0 (f 2 0 e (f 15 1 e e)) (f 1 0 e (f 15 1 e e)))),(f 5 0 e (f 30 0 e e))],
   [(f 44 0 e (f 6 0 e (f 0 0 e (f 44 1 e e)))),(f 48 0 (f 8 (-1) e (f 3 0 (f 4 0 e (f 16 0 e e)) (f 12 0 e e))) (f 44 0 (f 2 0 e (f 46 1 e e)) (f 1 0 e (f 52 1 e e)))),(f 5 0 e (f 20 0 e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us412 : ps412.Universal :=
  (ps412.done gs412 (by decide +kernel))

def ps413 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 1,cn 8,cn 5,
   [⟨cn 3,cn 5,cn 1,cn 4⟩,⟨cn 6,cn 6,cn 1,cn 2⟩,⟨cn 7,cn 7,cn 0,cn 1⟩,⟨cn 8,cn 8,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 3,cn 3⟩,⟨cn 3,cn 3,cn 2,cn 3⟩,⟨cn 4,cn 4,cn 1,cn 3⟩,⟨cn 5,cn 6,cn 1,cn 2⟩,⟨cn 7,cn 7,cn 0,cn 1⟩,⟨cn 8,cn 8,cn 1,cn 1⟩],
   [⟨cn 5,cn 5,cn 3,cn 3⟩],
   [⟨cn 0,cn 1,cn 3,cn 3⟩,⟨cn 2,cn 2,cn 2,cn 2⟩,⟨cn 8,cn 8,cn 0,cn 0⟩],
   [⟨cn 3,cn 3,cn 1,cn 1⟩,⟨cn 3,cn 4,cn 4,cn 4⟩,⟨cn 5,cn 5,cn 3,cn 4⟩],
   [⟨cn 2,cn 2,cn 3,cn 3⟩]⟩

def gs413 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 3 0 e (f 5 0 e e)) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 (f 4 0 e (f 9 0 e e)) (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 (f 2 0 e e) e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 11 0 e (f 0 0 e (f 11 1 e e))),(f 19 0 (f 26 (-1) (f 5 0 e (f 41 0 e e)) (f 3 0 (f 4 0 e (f 7 0 (f 36 0 e e) (f 31 0 e e))) (f 22 1 e (f 21 1 e e)))) (f 12 0 (f 2 0 e (f 20 1 e e)) (f 11 0 (f 1 0 e (f 20 1 e e)) (f 20 1 e e)))),(f 10 0 e (f 6 0 e (f 41 0 e e)))],
   [(f 62 0 e (f 8 0 e (f 0 0 e (f 62 1 e e)))),(f 67 0 (f 12 (-1) (f 5 0 e (f 27 0 e e)) (f 3 0 (f 4 0 e (f 74 1 (f 22 0 e e) (f 12 0 e e))) (f 73 1 e (f 12 0 e e)))) (f 62 0 (f 9 0 (f 2 0 e (f 72 1 e e)) (f 1 0 e (f 64 1 e e))) (f 8 0 e (f 72 1 e e)))),(f 10 0 e (f 6 0 e (f 27 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us413 : ps413.Universal :=
  (ps413.done gs413 (by decide +kernel))

def ps414 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 1,⟨11,3,0⟩,cn 5,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 1,cn 4⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 1,cn 2⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 0,cn 1⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 3⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 1,cn 3⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 1,cn 2⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 0,cn 1⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩],
   [⟨⟨6,1,0⟩,⟨7,2,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,cn 1,cn 3,cn 3⟩,⟨cn 2,⟨2,1,0⟩,cn 2,cn 3⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 2,cn 2⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 0,cn 0⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 1,cn 1⟩,⟨⟨4,1,0⟩,⟨5,1,0⟩,cn 4,cn 4⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,cn 3,cn 4⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 3⟩]⟩

def gs414 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e)) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 (f 4 0 e (f 9 0 e e)) (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 (f 2 0 e e) e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 12 0 e (f 0 0 e (f 12 1 e e))),(f 12 0 (f 23 0 (f 28 (-1) (f 5 0 (f 11 0 e (f 6 0 e (f 43 0 e e))) (f 43 0 e e)) (f 4 0 e (f 38 0 e e))) (f 21 0 (f 3 0 (f 4 0 e (f 7 0 e (f 15 1 (f 26 1 e (f 28 0 e e)) (f 23 1 e e)))) (f 24 1 e (f 23 1 e e))) (f 13 0 (f 2 0 e (f 22 1 e e)) (f 1 0 e (f 22 1 e e))))) (f 22 1 e e)),(f 11 0 e (f 6 0 e (f 43 0 e e)))],
   [(f 63 0 e (f 8 0 e (f 0 0 e (f 63 1 e e)))),(f 68 0 (f 13 (-1) (f 5 0 (f 11 0 e (f 6 0 e (f 28 0 e e))) (f 28 0 e e)) (f 3 0 (f 4 0 e (f 7 0 (f 23 0 e e) (f 75 1 (f 80 1 e (f 13 0 e e)) (f 13 0 e e)))) (f 74 1 e (f 13 0 e e)))) (f 63 0 (f 9 0 (f 10 0 (f 2 0 e (f 73 1 e e)) (f 1 0 e (f 73 1 e e))) (f 73 1 e e)) (f 8 0 e (f 73 1 e e)))),(f 11 0 e (f 6 0 e (f 28 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us414 : ps414.Universal :=
  (ps414.done gs414 (by decide +kernel))

def ps421 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 2,cn 2,cn 7,
   [⟨cn 1,cn 1,cn 2,cn 5⟩,⟨cn 2,cn 2,cn 2,cn 4⟩],
   [⟨cn 0,cn 0,cn 3,cn 4⟩,⟨cn 1,cn 1,cn 3,cn 4⟩,⟨cn 2,cn 2,cn 2,cn 4⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 2,cn 2⟩,⟨cn 1,cn 1,cn 5,cn 5⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩]⟩

def gs421 : Guide :=
  ⟨[(f 1 0 e (f 5 0 e e)),e,(f 5 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e (f 7 1 e e))),(f 7 0 e (f 1 0 e (f 9 0 e e))),(f 9 (-1) e (f 2 0 e (f 10 0 e e)))],
   [(f 16 0 e (f 0 0 e (f 19 1 e e))),(f 19 0 e (f 1 0 e (f 4 0 e e))),(f 20 0 e (f 2 0 e (f 5 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us421 : ps421.Universal :=
  (ps421.done gs421 (by decide +kernel))

def ps422 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 2,cn 5,cn 7,
   [⟨cn 2,cn 3,cn 2,cn 5⟩,⟨cn 4,cn 4,cn 2,cn 4⟩,⟨cn 5,cn 5,cn 2,cn 3⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 1,cn 1,cn 3,cn 4⟩,⟨cn 2,cn 2,cn 3,cn 4⟩,⟨cn 3,cn 4,cn 2,cn 4⟩,⟨cn 5,cn 5,cn 2,cn 3⟩],
   [],
   [⟨cn 0,cn 0,cn 3,cn 3⟩],
   [⟨cn 2,cn 2,cn 2,cn 2⟩,⟨cn 2,cn 3,cn 5,cn 5⟩],
   [⟨cn 1,cn 1,cn 3,cn 4⟩]⟩

def gs422 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) e (f 1 0 (f 2 0 e (f 5 0 e e)) (f 8 0 e e))),(f 5 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 5 0 (f 3 0 e (f 6 0 e e)) (f 2 0 e (f 6 0 e e))),(f 3 0 e e),(f 4 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 (f 2 0 e e) e),(f 3 0 e e)],
   [(f 6 0 e (f 0 0 e (f 13 1 e e))),(f 13 0 (f 17 (-1) e (f 3 0 e (f 21 0 e e))) (f 1 0 (f 2 0 e (f 14 1 e e)) (f 13 1 e e))),(f 25 (-1) e (f 4 0 e (f 29 0 e e)))],
   [(f 39 0 e (f 5 0 e (f 0 0 e (f 39 1 e e)))),(f 39 0 (f 7 (-1) e (f 3 0 e (f 11 0 e e))) (f 1 0 (f 2 0 e (f 40 1 e e)) (f 39 1 e e))),(f 15 (-1) e (f 4 0 e (f 19 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us422 : ps422.Universal :=
  (ps422.done gs422 (by decide +kernel))

def ps423 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 2,cn 8,cn 7,
   [⟨cn 3,cn 5,cn 2,cn 5⟩,⟨cn 6,cn 6,cn 2,cn 4⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 8,cn 3,cn 3⟩],
   [⟨cn 0,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 3,cn 4⟩,⟨cn 3,cn 3,cn 3,cn 4⟩,⟨cn 4,cn 6,cn 2,cn 4⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 8,cn 3,cn 3⟩],
   [],
   [⟨cn 0,cn 1,cn 3,cn 3⟩,⟨cn 8,cn 8,cn 2,cn 2⟩],
   [⟨cn 3,cn 3,cn 2,cn 2⟩,⟨cn 3,cn 5,cn 5,cn 5⟩],
   [⟨cn 1,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 3,cn 4⟩]⟩

def gs423 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 6 (-1) e (f 3 0 e (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 3 0 e e),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 (f 2 0 e e) e),(f 3 0 e e),(f 4 0 e e)],
   [(f 8 0 e (f 0 0 e (f 8 1 e e))),(f 16 0 (f 23 (-1) e (f 3 0 (f 4 0 e (f 38 0 e e)) (f 19 1 (f 28 0 e e) e))) (f 8 0 (f 1 0 (f 2 0 e (f 17 1 e e)) (f 16 1 e e)) (f 0 0 e (f 16 1 e e)))),(f 38 (-1) e (f 7 0 e (f 5 0 e (f 38 0 e e))))],
   [(f 54 0 e (f 6 0 e (f 0 0 e (f 54 1 e e)))),(f 54 0 (f 9 (-1) e (f 3 0 (f 4 0 e (f 24 0 e e)) (f 60 1 (f 14 0 e e) e))) (f 6 0 (f 1 0 (f 2 0 e (f 55 1 e e)) (f 54 1 e e)) (f 0 0 e (f 54 1 e e)))),(f 24 (-1) e (f 7 0 e (f 5 0 e (f 24 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us423 : ps423.Universal :=
  (ps423.done gs423 (by decide +kernel))

def ps424 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 2,⟨11,3,0⟩,cn 7,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 2,cn 5⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 2,cn 4⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 4⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 3,cn 4⟩,⟨⟨5,1,0⟩,⟨8,2,0⟩,cn 2,cn 4⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩],
   [⟨⟨6,1,0⟩,⟨6,2,0⟩,cn 5,cn 5⟩],
   [⟨cn 0,⟨2,1,0⟩,cn 3,cn 3⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 2,cn 2⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 5,cn 5⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 3,cn 4⟩]⟩

def gs424 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 3 0 e e),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 (f 2 0 e e) e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 9 0 e (f 0 0 e (f 9 1 e e))),(f 9 0 (f 20 0 (f 30 (-1) e (f 3 0 (f 4 0 (f 8 0 e (f 5 0 e (f 40 0 e e))) (f 40 0 e e)) (f 30 0 e e))) (f 18 0 (f 3 0 e (f 21 1 (f 6 0 (f 30 0 e e) (f 20 1 e e)) e)) (f 1 0 (f 2 0 e (f 19 1 e e)) (f 18 1 e e)))) (f 0 0 e (f 18 1 e e))),(f 40 (-1) e (f 8 0 e (f 5 0 e (f 40 0 e e))))],
   [(f 55 0 e (f 7 0 e (f 0 0 e (f 55 1 e e)))),(f 55 0 (f 10 (-1) e (f 3 0 (f 4 0 (f 8 0 e (f 5 0 e (f 25 0 e e))) (f 25 0 e e)) (f 61 1 (f 6 0 (f 15 0 e e) (f 10 0 e e)) e))) (f 7 0 (f 1 0 (f 2 0 e (f 56 1 e e)) (f 55 1 e e)) (f 0 0 e (f 55 1 e e)))),(f 25 (-1) e (f 8 0 e (f 5 0 e (f 25 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us424 : ps424.Universal :=
  (ps424.done gs424 (by decide +kernel))

def ps431 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 3,cn 4,cn 1,
   [⟨cn 1,cn 2,cn 3,cn 6⟩,⟨cn 3,cn 3,cn 4,cn 5⟩],
   [⟨cn 0,cn 0,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 3,cn 5⟩,⟨cn 2,cn 2,cn 4,cn 5⟩,⟨cn 3,cn 3,cn 4,cn 5⟩],
   [],
   [⟨cn 0,cn 0,cn 3,cn 3⟩],
   [⟨cn 1,cn 2,cn 6,cn 6⟩,⟨cn 2,cn 2,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 5,cn 5⟩]⟩

def gs431 : Guide :=
  ⟨[(f 1 0 e (f 6 0 e e)),(f 6 (-1) e (f 1 0 (f 4 (-1) e (f 2 0 e (f 3 0 e e))) (f 4 0 e e))),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e (f 4 0 e e))) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 5 (-1) e (f 0 0 e (f 6 0 e e))),(f 10 (-1) (f 15 (-1) e (f 3 0 e (f 15 0 e e))) (f 1 0 (f 12 (-1) e (f 2 0 e (f 15 0 e e))) (f 10 0 e e))),(f 13 (-1) e e)],
   [(f 24 (-1) e (f 4 0 e (f 0 0 e (f 22 0 e e)))),(f 27 (-1) (f 9 (-1) e (f 3 0 e (f 9 0 e e))) (f 1 0 (f 6 (-1) e (f 2 0 e (f 9 0 e e))) (f 27 0 e e))),(f 7 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us431 : ps431.Universal :=
  (ps431.done gs431 (by decide +kernel))

def ps432 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 3,cn 7,cn 1,
   [⟨cn 2,cn 4,cn 3,cn 6⟩,⟨cn 5,cn 5,cn 4,cn 5⟩,⟨cn 6,cn 6,cn 5,cn 5⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 1,cn 1,cn 4,cn 5⟩,⟨cn 2,cn 2,cn 3,cn 5⟩,⟨cn 3,cn 3,cn 3,cn 6⟩,⟨cn 4,cn 4,cn 4,cn 5⟩,⟨cn 5,cn 5,cn 4,cn 5⟩,⟨cn 6,cn 6,cn 5,cn 5⟩],
   [],
   [],
   [⟨cn 2,cn 2,cn 6,cn 6⟩,⟨cn 4,cn 4,cn 3,cn 3⟩,⟨cn 4,cn 4,cn 6,cn 6⟩],
   [⟨cn 1,cn 1,cn 4,cn 5⟩]⟩

def gs432 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 7 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 7 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 21 (-1) e (f 4 0 (f 5 0 (f 29 (-1) e (f 6 0 e (f 25 0 e e))) (f 25 0 e e)) (f 25 0 e e))) (f 7 (-1) (f 2 0 (f 3 0 e (f 14 0 e e)) (f 13 0 e e)) (f 1 0 e (f 8 0 e e)))),(f 22 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 12 (-1) e (f 4 0 (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e)) (f 16 0 e e))) (f 48 (-1) (f 2 0 (f 3 0 e (f 8 0 e e)) (f 56 0 e e)) (f 1 0 e (f 49 0 e e)))),(f 13 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us432 : ps432.Universal :=
  (ps432.done gs432 (by decide +kernel))

def ps433 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 3,cn 10,cn 1,
   [⟨cn 3,cn 6,cn 3,cn 6⟩,⟨cn 7,cn 7,cn 4,cn 5⟩,⟨cn 8,cn 9,cn 5,cn 5⟩],
   [⟨cn 0,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩,⟨cn 3,cn 3,cn 3,cn 5⟩,⟨cn 4,cn 5,cn 3,cn 6⟩,⟨cn 6,cn 6,cn 4,cn 5⟩,⟨cn 7,cn 7,cn 4,cn 5⟩,⟨cn 8,cn 9,cn 5,cn 5⟩],
   [],
   [],
   [⟨cn 3,cn 3,cn 6,cn 6⟩,⟨cn 6,cn 6,cn 3,cn 3⟩,⟨cn 6,cn 6,cn 6,cn 6⟩],
   [⟨cn 1,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩]⟩

def gs433 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 8 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 3 0 (f 22 (-1) e (f 4 0 (f 5 0 (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 26 0 e e)) (f 26 0 e e))) (f 15 0 e e))) (f 7 (-1) (f 2 0 (f 3 0 e (f 15 0 e e)) (f 14 0 e e)) (f 0 0 (f 1 0 e (f 8 0 e e)) (f 7 0 e e)))),(f 23 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 3 0 (f 12 (-1) e (f 4 0 (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e)) (f 16 0 e e))) (f 8 0 e e))) (f 48 (-1) (f 2 0 (f 3 0 e (f 8 0 e e)) (f 56 0 e e)) (f 0 0 (f 1 0 e (f 49 0 e e)) (f 48 0 e e)))),(f 13 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us433 : ps433.Universal :=
  (ps433.done gs433 (by decide +kernel))

def ps434 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 3,⟨13,3,0⟩,cn 1,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 3,cn 6⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 4,cn 5⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 5,cn 5⟩],
   [⟨cn 0,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 5⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 3,cn 5⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 3,cn 6⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 4,cn 5⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 4,cn 5⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 5,cn 5⟩],
   [],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 6,cn 6⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 3,cn 3⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 6,cn 6⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 5⟩]⟩

def gs434 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 8 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 7 (-1) (f 15 (-1) (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 26 0 e e))) (f 2 0 (f 3 0 (f 22 (-1) e (f 4 0 e (f 26 0 e e))) (f 15 0 e e)) (f 14 0 e e))) (f 0 0 (f 1 0 e (f 8 0 e e)) (f 7 0 e e))),(f 23 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 48 (-1) (f 60 (-1) (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e))) (f 2 0 (f 3 0 (f 12 (-1) e (f 4 0 e (f 16 0 e e))) (f 8 0 e e)) (f 56 0 e e))) (f 0 0 (f 1 0 e (f 49 0 e e)) (f 48 0 e e))),(f 13 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us434 : ps434.Universal :=
  (ps434.done gs434 (by decide +kernel))

def ps441 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 4,cn 4,cn 3,
   [⟨cn 1,cn 2,cn 4,cn 7⟩,⟨cn 3,cn 3,cn 6,cn 7⟩],
   [⟨cn 0,cn 0,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 4,cn 6⟩,⟨cn 2,cn 2,cn 5,cn 7⟩,⟨cn 3,cn 3,cn 6,cn 7⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 7,cn 7⟩,⟨cn 2,cn 2,cn 4,cn 4⟩],
   [⟨cn 0,cn 0,cn 5,cn 5⟩]⟩

def gs441 : Guide :=
  ⟨[(f 1 0 e e),(f 6 (-1) e (f 1 0 (f 4 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 14 (-1) e (f 3 0 e e)) (f 1 0 (f 11 (-1) e (f 2 0 e e)) (f 9 0 e e))),(f 14 (-1) e e)],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 26 (-1) (f 8 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) (f 26 0 e e))),(f 8 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us441 : ps441.Universal :=
  (ps441.done gs441 (by decide +kernel))

def ps442 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 4,cn 7,cn 3,
   [⟨cn 2,cn 4,cn 4,cn 7⟩,⟨cn 5,cn 5,cn 6,cn 7⟩,⟨cn 6,cn 6,cn 7,cn 7⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 1,cn 1,cn 4,cn 5⟩,⟨cn 2,cn 2,cn 4,cn 6⟩,⟨cn 3,cn 3,cn 4,cn 7⟩,⟨cn 4,cn 4,cn 5,cn 7⟩,⟨cn 5,cn 5,cn 6,cn 7⟩,⟨cn 6,cn 6,cn 7,cn 7⟩],
   [],
   [],
   [⟨cn 2,cn 2,cn 7,cn 7⟩,⟨cn 4,cn 4,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 4,cn 5⟩]⟩

def gs442 : Guide :=
  ⟨[(f 1 0 e e),(f 7 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 21 (-1) e (f 4 0 (f 25 (-1) e (f 5 0 (f 29 (-1) e (f 6 0 e e)) e)) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 13 0 e e)) (f 8 0 e e))),(f 25 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us442 : ps442.Universal :=
  (ps442.done gs442 (by decide +kernel))

def ps443 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 4,cn 10,cn 3,
   [⟨cn 3,cn 6,cn 4,cn 7⟩,⟨cn 7,cn 7,cn 6,cn 7⟩,⟨cn 8,cn 9,cn 7,cn 7⟩],
   [⟨cn 0,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩,⟨cn 3,cn 3,cn 4,cn 6⟩,⟨cn 4,cn 5,cn 4,cn 7⟩,⟨cn 6,cn 6,cn 5,cn 7⟩,⟨cn 7,cn 7,cn 6,cn 7⟩,⟨cn 8,cn 9,cn 7,cn 7⟩],
   [],
   [],
   [⟨cn 3,cn 3,cn 7,cn 7⟩,⟨cn 6,cn 6,cn 4,cn 4⟩],
   [⟨cn 1,cn 1,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 4,cn 5⟩]⟩

def gs443 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us443 : ps443.Universal :=
  (ps443.done gs443 (by decide +kernel))

def ps444 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 4,⟨13,3,0⟩,cn 3,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 4,cn 7⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 6,cn 7⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 7,cn 7⟩],
   [⟨cn 0,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 5⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 4,cn 6⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 4,cn 7⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 5,cn 7⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 6,cn 7⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 7,cn 7⟩],
   [],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 7,cn 7⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 4,cn 4⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 4,cn 5⟩]⟩

def gs444 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us444 : ps444.Universal :=
  (ps444.done gs444 (by decide +kernel))

def ps451 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 5,cn 4,cn 5,
   [⟨cn 1,cn 2,cn 5,cn 8⟩,⟨cn 3,cn 3,cn 8,cn 9⟩],
   [⟨cn 0,cn 0,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 5,cn 7⟩,⟨cn 2,cn 2,cn 6,cn 8⟩,⟨cn 3,cn 3,cn 8,cn 9⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 8,cn 8⟩,⟨cn 2,cn 2,cn 5,cn 5⟩],
   [⟨cn 0,cn 0,cn 5,cn 5⟩]⟩

def gs451 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 2 (-1) e (f 3 (-1) e e))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 1 0 (f 11 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 14 (-1) e e))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 26 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 8 (-1) e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us451 : ps451.Universal :=
  (ps451.done gs451 (by decide +kernel))

def ps452 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 5,cn 7,cn 5,
   [⟨cn 2,cn 4,cn 5,cn 8⟩,⟨cn 5,cn 5,cn 8,cn 9⟩,⟨cn 6,cn 6,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 1,cn 1,cn 5,cn 5⟩,⟨cn 2,cn 2,cn 5,cn 7⟩,⟨cn 3,cn 3,cn 5,cn 8⟩,⟨cn 4,cn 4,cn 6,cn 8⟩,⟨cn 5,cn 5,cn 8,cn 9⟩,⟨cn 6,cn 6,cn 9,cn 9⟩],
   [],
   [],
   [⟨cn 2,cn 2,cn 8,cn 8⟩,⟨cn 4,cn 4,cn 5,cn 5⟩],
   [⟨cn 1,cn 1,cn 5,cn 5⟩]⟩

def gs452 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) e (f 4 (-1) e e)) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 25 (-1) e e)) (f 17 (-1) e (f 25 (-1) e e))) (f 28 (-1) e (f 21 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 8 0 e e))),(f 29 (-2) e (f 6 (-1) e (f 25 (-1) e e)))],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 16 (-1) e e)) (f 8 (-1) e (f 16 (-1) e e))) (f 60 (-1) e (f 57 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 52 0 e e))),(f 20 (-2) e (f 6 (-1) e (f 16 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us452 : ps452.Universal :=
  (ps452.done gs452 (by decide +kernel))

def ps453 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 5,cn 10,cn 5,
   [⟨cn 3,cn 6,cn 5,cn 8⟩,⟨cn 7,cn 7,cn 8,cn 9⟩,⟨cn 8,cn 9,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 5,cn 5⟩,⟨cn 3,cn 3,cn 5,cn 7⟩,⟨cn 4,cn 4,cn 5,cn 8⟩,⟨cn 5,cn 6,cn 6,cn 8⟩,⟨cn 7,cn 7,cn 8,cn 9⟩,⟨cn 8,cn 9,cn 9,cn 9⟩],
   [⟨cn 5,cn 5,cn 5,cn 5⟩],
   [⟨cn 1,cn 1,cn 5,cn 5⟩],
   [⟨cn 3,cn 3,cn 8,cn 8⟩,⟨cn 5,cn 6,cn 5,cn 5⟩],
   [⟨cn 2,cn 2,cn 5,cn 5⟩]⟩

def gs453 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 24 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us453 : ps453.Universal :=
  (ps453.done gs453 (by decide +kernel))

def ps454 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 5,⟨13,3,0⟩,cn 5,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 5,cn 8⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 8,cn 9⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 9,cn 9⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 5,cn 5⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 5,cn 7⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 5,cn 8⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 6,cn 8⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 8,cn 9⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 9,cn 9⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 5,cn 5⟩],
   [⟨cn 1,⟨2,1,0⟩,cn 5,cn 5⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 8,cn 8⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 5,cn 5⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,cn 5,cn 5⟩]⟩

def gs454 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 18 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us454 : ps454.Universal :=
  (ps454.done gs454 (by decide +kernel))

def ps461 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 6,cn 4,cn 7,
   [⟨cn 1,cn 2,cn 6,cn 9⟩,⟨cn 3,cn 3,cn 10,cn 11⟩],
   [⟨cn 0,cn 0,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 6,cn 8⟩,⟨cn 2,cn 2,cn 7,cn 9⟩,⟨cn 3,cn 3,cn 10,cn 11⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 9,cn 9⟩,⟨cn 2,cn 2,cn 6,cn 6⟩],
   [⟨cn 0,cn 0,cn 5,cn 5⟩]⟩

def gs461 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 5 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 9 (-1) e (f 11 (-1) e (f 2 0 e e)))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 26 (-1) e (f 5 (-1) e (f 2 0 e e)))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us461 : ps461.Universal :=
  (ps461.done gs461 (by decide +kernel))

def ps462 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 6,cn 7,cn 7,
   [⟨cn 2,cn 4,cn 6,cn 9⟩,⟨cn 5,cn 5,cn 10,cn 11⟩,⟨cn 6,cn 6,cn 11,cn 11⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 6,cn 8⟩,⟨cn 3,cn 3,cn 6,cn 9⟩,⟨cn 4,cn 4,cn 8,cn 9⟩,⟨cn 5,cn 5,cn 10,cn 11⟩,⟨cn 6,cn 6,cn 11,cn 11⟩],
   [⟨cn 4,cn 4,cn 7,cn 7⟩],
   [⟨cn 1,cn 1,cn 6,cn 6⟩],
   [⟨cn 2,cn 2,cn 9,cn 9⟩,⟨cn 4,cn 4,cn 6,cn 7⟩],
   []⟩

def gs462 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 22 (-2) e (f 4 (-1) e (f 22 (-1) e e))) (f 18 (-1) e (f 16 (-1) e e))) (f 25 (-1) e (f 10 (-1) e (f 6 0 e e)))) (f 14 (-1) e (f 2 0 e e))) (f 14 (-1) e (f 9 0 (f 1 0 e e) e))),(f 26 (-2) e (f 5 (-1) e (f 22 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) e (f 13 (-1) e e))) (f 9 (-1) e (f 13 (-1) e e))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us462 : ps462.Universal :=
  (ps462.done gs462 (by decide +kernel))

def ps463 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 6,cn 10,cn 7,
   [⟨cn 3,cn 6,cn 6,cn 9⟩,⟨cn 7,cn 7,cn 10,cn 11⟩,⟨cn 8,cn 9,cn 11,cn 11⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 3,cn 3,cn 6,cn 8⟩,⟨cn 4,cn 4,cn 6,cn 9⟩,⟨cn 5,cn 6,cn 8,cn 9⟩,⟨cn 7,cn 7,cn 10,cn 11⟩,⟨cn 8,cn 9,cn 11,cn 11⟩],
   [⟨cn 5,cn 5,cn 7,cn 7⟩],
   [⟨cn 1,cn 2,cn 6,cn 6⟩],
   [⟨cn 3,cn 3,cn 9,cn 9⟩,⟨cn 5,cn 6,cn 6,cn 7⟩],
   []⟩

def gs463 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 23 (-2) e (f 4 (-1) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e e))) (f 26 (-1) e (f 10 (-1) e (f 6 0 e e)))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 9 0 (f 1 0 e e) e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 13 (-1) e e))) (f 9 (-1) e (f 51 (-1) e e))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us463 : ps463.Universal :=
  (ps463.done gs463 (by decide +kernel))

def ps464 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 6,⟨13,3,0⟩,cn 7,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 6,cn 9⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 10,cn 11⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 11,cn 11⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 6,cn 8⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 6,cn 9⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 8,cn 9⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 10,cn 11⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 11,cn 11⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 7,cn 7⟩],
   [⟨cn 1,⟨3,1,0⟩,cn 6,cn 6⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 9,cn 9⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 6,cn 7⟩],
   []⟩

def gs464 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 8 (-1) (f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 23 (-2) e (f 4 (-1) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e e))) (f 26 (-1) e (f 10 (-1) e (f 6 0 e e)))) (f 15 (-1) e (f 2 0 e e))) (f 16 (-1) e (f 1 0 e e))) (f 15 (-1) e (f 9 0 e e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 13 (-1) e e))) (f 9 (-1) e (f 51 (-1) e e))) (f 53 (-1) e (f 50 (-1) e e))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us464 : ps464.Universal :=
  (ps464.done gs464 (by decide +kernel))

def ps471 : Pattern :=
  ⟨cn 8,cn 4,cn 1,cn 7,cn 4,cn 9,
   [⟨cn 1,cn 2,cn 7,cn 10⟩,⟨cn 3,cn 3,cn 12,cn 13⟩],
   [⟨cn 0,cn 0,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 7,cn 9⟩,⟨cn 2,cn 2,cn 8,cn 10⟩,⟨cn 3,cn 3,cn 12,cn 13⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 10,cn 10⟩,⟨cn 2,cn 2,cn 7,cn 7⟩],
   [⟨cn 0,cn 0,cn 5,cn 5⟩]⟩

def gs471 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 5 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e e)) (f 9 (-1) e (f 11 (-1) e e))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e e)) (f 26 (-1) e (f 5 (-1) e e))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us471 : ps471.Universal :=
  (ps471.done gs471 (by decide +kernel))

def ps472 : Pattern :=
  ⟨cn 8,cn 4,cn 2,cn 7,cn 7,cn 9,
   [⟨cn 2,cn 4,cn 7,cn 10⟩,⟨cn 5,cn 5,cn 12,cn 13⟩,⟨cn 6,cn 6,cn 13,cn 13⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 2,cn 2,cn 7,cn 9⟩,⟨cn 3,cn 3,cn 7,cn 10⟩,⟨cn 4,cn 4,cn 10,cn 10⟩,⟨cn 5,cn 5,cn 12,cn 13⟩,⟨cn 6,cn 6,cn 13,cn 13⟩],
   [⟨cn 4,cn 4,cn 7,cn 7⟩,⟨cn 4,cn 4,cn 9,cn 9⟩],
   [⟨cn 1,cn 1,cn 7,cn 7⟩],
   [⟨cn 2,cn 2,cn 10,cn 10⟩,⟨cn 4,cn 4,cn 7,cn 9⟩],
   []⟩

def gs472 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) (f 11 (-2) (f 23 (-2) e (f 4 (-1) e (f 23 (-1) e e))) (f 7 (-1) e (f 3 (-1) e (f 19 (-1) e (f 23 (-1) e e))))) (f 26 (-1) e (f 6 0 e e))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 10 0 (f 1 0 e e) e))),(f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 46 (-1) e (f 0 0 e (f 42 0 e e))),(f 46 (-1) (f 1 (-1) (f 2 (-1) (f 51 (-2) (f 14 (-2) e (f 4 (-1) e (f 14 (-1) e e))) (f 3 (-1) e (f 10 (-1) e (f 14 (-1) e e)))) (f 54 (-1) e (f 6 0 e e))) (f 50 (-1) e (f 2 0 e e))) (f 50 (-1) e (f 8 0 (f 1 0 e e) e))),(f 18 (-2) e (f 5 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us472 : ps472.Universal :=
  (ps472.done gs472 (by decide +kernel))

def ps473 : Pattern :=
  ⟨cn 8,cn 4,cn 3,cn 7,cn 10,cn 9,
   [⟨cn 3,cn 6,cn 7,cn 10⟩,⟨cn 7,cn 7,cn 12,cn 13⟩,⟨cn 8,cn 9,cn 13,cn 13⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨cn 3,cn 3,cn 7,cn 9⟩,⟨cn 4,cn 4,cn 7,cn 10⟩,⟨cn 5,cn 6,cn 10,cn 10⟩,⟨cn 6,cn 6,cn 7,cn 7⟩,⟨cn 7,cn 7,cn 12,cn 13⟩,⟨cn 8,cn 9,cn 13,cn 13⟩],
   [⟨cn 5,cn 5,cn 7,cn 7⟩,⟨cn 5,cn 5,cn 9,cn 9⟩],
   [],
   [⟨cn 3,cn 3,cn 10,cn 10⟩,⟨cn 5,cn 5,cn 7,cn 9⟩,⟨cn 6,cn 6,cn 8,cn 9⟩],
   []⟩

def gs473 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 8 0 (f 4 0 e (f 9 0 e (f 3 0 e e))) (f 3 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) (f 11 (-2) (f 18 (-2) (f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e))) (f 3 (-1) (f 24 (-2) e (f 5 (-1) e (f 24 (-1) e e))) (f 20 (-1) e (f 24 (-1) e e)))) (f 8 (-1) e (f 3 (-1) e (f 20 (-1) e (f 4 0 e e))))) (f 27 (-1) e (f 7 0 e e))) (f 16 (-1) e (f 2 0 e e))) (f 16 (-1) e (f 10 0 (f 1 0 e e) e))),(f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e)))],
   [(f 50 (-1) e (f 0 0 e (f 46 0 e e))),(f 50 (-1) (f 1 (-1) (f 2 (-1) (f 59 (-2) (f 63 (-2) (f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e))) (f 3 (-1) (f 14 (-2) e (f 5 (-1) e (f 14 (-1) e e))) (f 10 (-1) e (f 14 (-1) e e)))) (f 3 (-1) e (f 62 (-1) e (f 4 0 e e)))) (f 62 (-1) e (f 7 0 e e))) (f 58 (-1) e (f 2 0 e e))) (f 58 (-1) e (f 54 0 (f 1 0 e e) e))),(f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us473 : ps473.Universal :=
  (ps473.done gs473 (by decide +kernel))

def ps474 : Pattern :=
  ⟨cn 8,cn 4,⟨4,1,0⟩,cn 7,⟨13,3,0⟩,cn 9,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 7,cn 10⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 12,cn 13⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 13,cn 13⟩],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 7,cn 9⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 7,cn 10⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 10,cn 10⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,cn 7,cn 7⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 12,cn 13⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 13,cn 13⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 7,cn 7⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 9,cn 9⟩],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 10,cn 10⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,cn 7,cn 9⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,cn 8,cn 9⟩],
   []⟩

def gs474 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 8 0 (f 4 0 e (f 9 0 e (f 3 0 e e))) (f 3 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 9 (-1) (f 10 (-1) (f 1 (-1) (f 2 (-1) (f 11 (-2) (f 18 (-2) (f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e))) (f 3 (-1) (f 24 (-2) e (f 5 (-1) e (f 24 (-1) e e))) (f 20 (-1) e (f 4 0 (f 24 (-1) e e) e)))) (f 8 (-1) e (f 3 (-1) e (f 20 (-1) e (f 4 0 e e))))) (f 27 (-1) e (f 7 0 e e))) (f 16 (-1) e (f 2 0 e e))) (f 17 (-1) e (f 1 0 e e))) (f 16 (-1) e (f 10 0 e e))),(f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e)))],
   [(f 50 (-1) e (f 0 0 e (f 46 0 e e))),(f 50 (-1) (f 1 (-1) (f 2 (-1) (f 59 (-2) (f 63 (-2) (f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e))) (f 3 (-1) (f 14 (-2) e (f 5 (-1) e (f 14 (-1) e e))) (f 10 (-1) e (f 4 0 (f 14 (-1) e e) e)))) (f 3 (-1) e (f 62 (-1) e (f 4 0 e e)))) (f 62 (-1) e (f 7 0 e e))) (f 58 (-1) e (f 2 0 e e))) (f 58 (-1) e (f 54 0 (f 1 0 e e) e))),(f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem us474 : ps474.Universal :=
  (ps474.done gs474 (by decide +kernel))

def pl01 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,cn 0,cn 2,⟨4,1,0⟩,
   [⟨cn 1,cn 1,cn 0,⟨4,1,0⟩⟩,⟨cn 2,cn 2,cn 0,cn 0⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,cn 1,⟨3,1,0⟩⟩,⟨cn 2,cn 2,cn 0,cn 0⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 0,cn 0⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl01 : Guide :=
  ⟨[(f 1 0 e (f 4 0 e e)),e,(f 2 0 e (f 3 0 e e))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e (f 6 1 e e))),(f 7 (-1) e (f 1 0 e (f 8 0 e e))),(f 2 0 e (f 11 0 e e))],
   [(f 16 0 e (f 0 0 e (f 19 1 e e))),(f 19 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e (f 7 0 e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul01 : pl01.Universal :=
  (pl01.done gl01 (by decide +kernel))

def pl02 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,cn 0,cn 5,⟨4,1,0⟩,
   [⟨cn 2,cn 3,cn 0,⟨4,1,0⟩⟩,⟨cn 4,cn 4,cn 0,cn 0⟩,⟨cn 5,cn 5,cn (-2),cn (-1)⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,cn 1,⟨3,1,0⟩⟩,⟨cn 3,cn 3,cn 0,⟨3,1,0⟩⟩,⟨cn 4,cn 4,cn 0,cn 0⟩,⟨cn 5,cn 5,cn (-2),cn (-1)⟩],
   [],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 2,cn 2,cn 0,cn 0⟩,⟨cn 2,cn 3,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   []⟩

def gl02 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 1 0 (f 2 0 e (f 5 0 e (f 3 1 e e))) (f 7 0 e e)),(f 4 0 e e)],
   [(f 0 0 e e),(f 5 0 (f 2 0 e (f 6 0 e e)) (f 1 0 e (f 6 0 e e))),(f 3 0 e e),(f 4 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 6 0 e (f 0 0 e (f 12 1 e e))),(f 7 0 (f 12 0 (f 2 0 (f 3 0 e (f 20 0 e (f 4 1 e e))) (f 14 1 e (f 16 0 e e))) (f 1 0 e (f 13 1 e e))) (f 13 1 e e)),(f 24 0 e e)],
   [(f 35 0 e (f 5 0 e (f 0 0 e (f 35 1 e e)))),(f 35 0 (f 39 0 (f 2 0 (f 3 0 e (f 11 0 e (f 4 1 e e))) (f 44 1 e (f 7 0 e e))) (f 1 0 e (f 43 1 e e))) (f 43 1 e e)),(f 15 0 e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul02 : pl02.Universal :=
  (pl02.done gl02 (by decide +kernel))

def pl03 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,cn 0,cn 8,⟨4,1,0⟩,
   [⟨cn 3,cn 5,cn 0,⟨4,1,0⟩⟩,⟨cn 6,cn 6,cn 0,cn 0⟩,⟨cn 7,cn 7,cn (-2),cn (-1)⟩,⟨cn 8,cn 8,cn (-1),cn (-1)⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 3,cn 3,cn 1,⟨3,1,0⟩⟩,⟨cn 4,cn 4,cn 0,⟨3,1,0⟩⟩,⟨cn 5,cn 5,cn 0,⟨1,1,0⟩⟩,⟨cn 6,cn 6,cn 0,cn 0⟩,⟨cn 7,cn 7,cn (-2),cn (-1)⟩,⟨cn 8,cn 8,cn (-1),cn (-1)⟩],
   [⟨cn 5,cn 5,⟨2,1,0⟩,⟨2,1,0⟩⟩,⟨cn 5,cn 5,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 2,cn 2,⟨2,1,0⟩,⟨3,1,0⟩⟩,⟨cn 8,cn 8,cn (-2),cn (-2)⟩],
   [⟨cn 3,cn 3,cn 0,cn 0⟩,⟨cn 3,cn 4,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 5,cn 5,⟨2,1,0⟩,⟨4,1,0⟩⟩],
   []⟩

def gl03 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 1 0 (f 2 0 (f 5 0 e (f 4 1 e e)) (f 6 0 e (f 3 1 e e))) (f 8 0 e e)),(f 5 0 e e)],
   [(f 0 0 e e),(f 7 0 (f 2 0 (f 3 0 e (f 9 0 e e)) (f 8 0 e e)) (f 1 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 12 0 e (f 0 0 e (f 12 1 e e))),(f 13 0 (f 19 0 (f 2 0 (f 3 0 (f 4 0 (f 36 0 e (f 11 1 e (f 6 1 e e))) (f 31 0 e (f 5 1 e e))) (f 7 0 e (f 14 1 e (f 8 0 e (f 26 0 e e))))) (f 22 1 e (f 21 1 e e))) (f 1 0 e (f 20 1 e e))) (f 20 1 e e)),(f 36 0 e e)],
   [(f 58 0 e (f 9 0 e (f 0 0 e (f 58 1 e e)))),(f 63 0 (f 68 0 (f 2 0 (f 3 0 (f 4 0 (f 23 0 e (f 11 1 e (f 6 1 e e))) (f 18 0 e (f 5 1 e e))) (f 75 1 e (f 13 0 e e))) (f 74 1 e (f 13 0 e e))) (f 1 0 e (f 73 1 e e))) (f 58 0 (f 10 0 e (f 73 1 e e)) (f 73 1 e e))),(f 23 0 e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul03 : pl03.Universal :=
  (pl03.done gl03 (by decide +kernel))

def pl04 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,cn 0,⟨11,3,0⟩,⟨4,1,0⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,⟨4,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn (-2),cn (-1)⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn (-1),cn (-1)⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 1,⟨3,1,0⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 0,⟨3,1,0⟩⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,cn 0,⟨1,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn (-2),cn (-1)⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn (-1),cn (-1)⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,⟨2,1,0⟩,⟨2,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 2,⟨3,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn (-2),cn (-2)⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 0,cn 0⟩,⟨⟨4,1,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,⟨2,1,0⟩,⟨4,1,0⟩⟩],
   []⟩

def gl04 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 1 0 (f 2 0 (f 5 0 e (f 4 1 e e)) (f 6 0 e (f 3 1 e e))) (f 9 0 e e)),(f 5 0 e e)],
   [(f 0 0 e e),(f 7 0 (f 2 0 (f 3 0 e (f 9 0 e e)) (f 8 0 e e)) (f 1 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 12 0 e (f 0 0 e (f 12 1 e e))),(f 12 0 (f 13 0 (f 20 0 (f 2 0 (f 3 0 (f 4 0 (f 37 0 e (f 11 1 e (f 6 1 e e))) (f 32 0 e (f 5 1 e e))) (f 8 0 e (f 14 1 (f 25 1 e (f 27 0 e e)) (f 7 0 e (f 22 1 e e))))) (f 23 1 e (f 22 1 e e))) (f 1 0 e (f 21 1 e e))) (f 21 1 e e)) (f 21 1 e e)),(f 37 0 e e)],
   [(f 58 0 e (f 9 0 e (f 0 0 e (f 58 1 e e)))),(f 63 0 (f 68 0 (f 2 0 (f 3 0 (f 4 0 (f 23 0 e (f 11 1 e (f 6 1 e e))) (f 18 0 e (f 5 1 e e))) (f 8 0 e (f 75 1 (f 80 1 e (f 13 0 e e)) (f 13 0 e e)))) (f 74 1 e (f 13 0 e e))) (f 1 0 e (f 73 1 e e))) (f 58 0 (f 10 0 e (f 73 1 e e)) (f 73 1 e e))),(f 23 0 e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul04 : pl04.Universal :=
  (pl04.done gl04 (by decide +kernel))

def pl11 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,cn 1,cn 2,⟨6,1,0⟩,
   [⟨cn 1,cn 1,cn 1,⟨5,1,0⟩⟩,⟨cn 2,cn 2,cn 1,cn 2⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,cn 2,⟨4,1,0⟩⟩,⟨cn 2,cn 2,cn 1,cn 2⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 1,cn 1⟩,⟨cn 1,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl11 : Guide :=
  ⟨[(f 1 0 e (f 5 0 e e)),e,(f 5 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e (f 7 1 e e))),(f 7 0 e (f 1 0 e (f 9 0 e e))),(f 9 (-1) e (f 2 0 e (f 12 0 e e)))],
   [(f 16 0 e (f 0 0 e (f 19 1 e e))),(f 19 0 e (f 1 0 e (f 4 0 e e))),(f 4 (-1) e (f 2 0 e (f 7 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul11 : pl11.Universal :=
  (pl11.done gl11 (by decide +kernel))

def pl12 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,cn 1,cn 5,⟨6,1,0⟩,
   [⟨cn 2,cn 3,cn 1,⟨5,1,0⟩⟩,⟨cn 4,cn 4,cn 1,cn 2⟩,⟨cn 5,cn 5,cn 0,cn 1⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 2,cn 2,cn 2,⟨4,1,0⟩⟩,⟨cn 3,cn 3,cn 1,⟨4,1,0⟩⟩,⟨cn 4,cn 4,cn 1,cn 2⟩,⟨cn 5,cn 5,cn 0,cn 1⟩],
   [],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 2,cn 2,cn 1,cn 1⟩,⟨cn 2,cn 3,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl12 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) e (f 1 0 (f 2 0 e (f 5 0 e e)) (f 8 0 e e))),(f 3 0 e (f 4 0 e e))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 0 e (f 0 0 e (f 14 1 e e))),(f 8 0 (f 15 0 (f 18 (-1) e (f 4 0 e (f 26 0 e e))) (f 14 0 (f 3 0 e (f 22 0 e e)) (f 2 0 e (f 15 1 e e)))) (f 1 0 e (f 15 1 e e))),(f 5 0 e (f 30 0 e e))],
   [(f 44 0 e (f 6 0 e (f 0 0 e (f 44 1 e e)))),(f 44 0 (f 52 0 (f 8 (-1) e (f 4 0 e (f 16 0 e e))) (f 48 0 (f 3 0 e (f 12 0 e e)) (f 2 0 e (f 46 1 e e)))) (f 1 0 e (f 52 1 e e))),(f 5 0 e (f 20 0 e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul12 : pl12.Universal :=
  (pl12.done gl12 (by decide +kernel))

def pl13 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,cn 1,cn 8,⟨6,1,0⟩,
   [⟨cn 3,cn 5,cn 1,⟨5,1,0⟩⟩,⟨cn 6,cn 6,cn 1,cn 2⟩,⟨cn 7,cn 7,cn 0,cn 1⟩,⟨cn 8,cn 8,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 3,cn 3,cn 2,⟨4,1,0⟩⟩,⟨cn 4,cn 4,cn 1,⟨4,1,0⟩⟩,⟨cn 5,cn 5,cn 1,⟨3,1,0⟩⟩,⟨cn 6,cn 6,cn 1,cn 2⟩,⟨cn 7,cn 7,cn 0,cn 1⟩,⟨cn 8,cn 8,cn 1,cn 1⟩],
   [⟨cn 5,cn 5,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 0,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 8,cn 8,cn 0,cn 0⟩],
   [⟨cn 3,cn 3,cn 1,cn 1⟩,⟨cn 3,cn 4,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 5,cn 5,⟨4,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 2,cn 2,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl13 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 3 0 e (f 5 0 e e)) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 8 0 (f 3 0 (f 4 0 e (f 10 0 e e)) (f 9 0 e e)) (f 2 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e),(f 7 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 12 0 e (f 0 0 e (f 12 1 e e))),(f 13 0 (f 22 0 (f 27 (-1) (f 6 0 e (f 42 0 e e)) (f 5 0 e (f 37 0 e e))) (f 20 0 (f 3 0 (f 4 0 e (f 8 0 e (f 32 0 e e))) (f 23 1 e (f 22 1 e e))) (f 2 0 e (f 21 1 e e)))) (f 12 0 (f 1 0 e (f 21 1 e e)) (f 21 1 e e))),(f 11 0 e (f 7 0 e (f 42 0 e e)))],
   [(f 68 0 e (f 9 0 e (f 0 0 e (f 68 1 e e)))),(f 73 0 (f 88 0 (f 13 (-1) (f 6 0 e (f 28 0 e e)) (f 5 0 e (f 23 0 e e))) (f 78 0 (f 3 0 (f 4 0 e (f 85 1 e (f 13 0 e e))) (f 84 1 e (f 13 0 e e))) (f 2 0 e (f 83 1 e e)))) (f 68 0 (f 10 0 e (f 1 0 e (f 70 1 e e))) (f 9 0 e (f 83 1 e e)))),(f 11 0 e (f 7 0 e (f 28 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul13 : pl13.Universal :=
  (pl13.done gl13 (by decide +kernel))

def pl14 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,cn 1,⟨11,3,0⟩,⟨6,1,0⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 1,⟨5,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 1,cn 2⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 0,cn 1⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,⟨4,1,0⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 1,⟨4,1,0⟩⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,cn 1,⟨3,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 1,cn 2⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 0,cn 1⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩],
   [⟨⟨6,1,0⟩,⟨7,2,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 0,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 2,⟨2,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 0,cn 0⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 1,cn 1⟩,⟨⟨4,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨6,1,0⟩,⟨7,2,0⟩,⟨4,1,0⟩,⟨5,1,0⟩⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl14 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e)) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 8 0 (f 3 0 (f 4 0 e (f 10 0 e e)) (f 9 0 e e)) (f 2 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e),(f 7 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 13 0 e (f 0 0 e (f 13 1 e e))),(f 13 0 (f 24 0 (f 29 (-1) (f 6 0 (f 12 0 e (f 7 0 e (f 44 0 e e))) (f 44 0 e e)) (f 5 0 e (f 39 0 e e))) (f 14 0 (f 22 0 (f 3 0 (f 4 0 e (f 8 0 e (f 16 1 (f 27 1 e (f 29 0 e e)) (f 24 1 e e)))) (f 25 1 e (f 24 1 e e))) (f 2 0 e (f 23 1 e e))) (f 1 0 e (f 23 1 e e)))) (f 23 1 e e)),(f 12 0 e (f 7 0 e (f 44 0 e e)))],
   [(f 69 0 e (f 9 0 e (f 0 0 e (f 69 1 e e)))),(f 74 0 (f 89 0 (f 14 (-1) (f 6 0 (f 12 0 e (f 7 0 e (f 29 0 e e))) (f 29 0 e e)) (f 5 0 e (f 24 0 e e))) (f 79 0 (f 3 0 (f 4 0 e (f 8 0 e (f 86 1 (f 91 1 e (f 14 0 e e)) (f 14 0 e e)))) (f 85 1 e (f 14 0 e e))) (f 2 0 e (f 84 1 e e)))) (f 69 0 (f 10 0 (f 11 0 e (f 1 0 e (f 84 1 e e))) (f 84 1 e e)) (f 9 0 e (f 84 1 e e)))),(f 12 0 e (f 7 0 e (f 29 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul14 : pl14.Universal :=
  (pl14.done gl14 (by decide +kernel))

def pl21 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,cn 2,cn 2,⟨8,1,0⟩,
   [⟨cn 1,cn 1,cn 2,⟨6,1,0⟩⟩,⟨cn 2,cn 2,cn 2,cn 4⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,cn 3,⟨5,1,0⟩⟩,⟨cn 2,cn 2,cn 2,cn 4⟩],
   [],
   [],
   [⟨cn 1,cn 1,cn 2,cn 2⟩,⟨cn 1,cn 1,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩]⟩

def gl21 : Guide :=
  ⟨[(f 1 0 e (f 5 0 e e)),e,(f 5 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e (f 7 1 e e))),(f 7 0 e (f 1 0 e (f 9 0 e e))),(f 9 (-1) e (f 2 0 e (f 12 0 e e)))],
   [(f 16 0 e (f 0 0 e (f 19 1 e e))),(f 19 0 e (f 1 0 e (f 4 0 e e))),(f 4 (-1) e (f 2 0 e (f 7 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul21 : pl21.Universal :=
  (pl21.done gl21 (by decide +kernel))

def pl22 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,cn 2,cn 5,⟨8,1,0⟩,
   [⟨cn 2,cn 3,cn 2,⟨6,1,0⟩⟩,⟨cn 4,cn 4,cn 2,cn 4⟩,⟨cn 5,cn 5,cn 2,cn 3⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,cn 3,⟨5,1,0⟩⟩,⟨cn 3,cn 3,cn 2,⟨5,1,0⟩⟩,⟨cn 4,cn 4,cn 2,cn 4⟩,⟨cn 5,cn 5,cn 2,cn 3⟩],
   [],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 2,cn 2,cn 2,cn 2⟩,⟨cn 2,cn 3,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨4,1,0⟩,⟨5,1,0⟩⟩]⟩

def gl22 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) e (f 1 0 (f 2 0 e (f 5 0 e e)) (f 8 0 e e))),(f 5 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 0 e (f 0 0 e (f 14 1 e e))),(f 14 0 (f 18 (-1) e (f 3 0 (f 4 0 e (f 26 0 e e)) (f 22 0 e e))) (f 8 0 (f 2 0 e (f 15 1 e e)) (f 1 0 e (f 14 1 e e)))),(f 26 (-1) e (f 5 0 e (f 30 0 e e)))],
   [(f 44 0 e (f 6 0 e (f 0 0 e (f 44 1 e e)))),(f 48 0 (f 8 (-1) e (f 3 0 (f 4 0 e (f 16 0 e e)) (f 12 0 e e))) (f 44 0 (f 2 0 e (f 46 1 e e)) (f 1 0 e (f 45 1 e e)))),(f 16 (-1) e (f 5 0 e (f 20 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul22 : pl22.Universal :=
  (pl22.done gl22 (by decide +kernel))

def pl23 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,cn 2,cn 8,⟨8,1,0⟩,
   [⟨cn 3,cn 5,cn 2,⟨6,1,0⟩⟩,⟨cn 6,cn 6,cn 2,cn 4⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 8,cn 3,cn 3⟩],
   [⟨cn 0,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨cn 3,cn 3,cn 3,⟨5,1,0⟩⟩,⟨cn 4,cn 5,cn 2,⟨5,1,0⟩⟩,⟨cn 6,cn 6,cn 2,cn 4⟩,⟨cn 7,cn 7,cn 2,cn 3⟩,⟨cn 8,cn 8,cn 3,cn 3⟩],
   [],
   [⟨cn 0,cn 1,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 8,cn 8,cn 2,cn 2⟩],
   [⟨cn 3,cn 3,cn 2,cn 2⟩,⟨cn 3,cn 5,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨5,1,0⟩⟩]⟩

def gl23 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 6 (-1) e (f 3 0 e (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 e (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e)],
   [(f 9 0 e (f 0 0 e (f 9 1 e e))),(f 10 0 (f 19 0 (f 29 (-1) e (f 4 0 (f 5 0 e (f 39 0 e e)) (f 34 0 e e))) (f 17 0 (f 3 0 e (f 20 1 (f 29 0 e e) (f 19 1 e e))) (f 2 0 e (f 18 1 e e)))) (f 9 0 (f 1 0 e (f 17 1 e e)) (f 0 0 e (f 17 1 e e)))),(f 39 (-1) e (f 8 0 e (f 6 0 e (f 39 0 e e))))],
   [(f 60 0 e (f 7 0 e (f 0 0 e (f 60 1 e e)))),(f 60 0 (f 75 0 (f 15 (-1) e (f 4 0 (f 5 0 e (f 25 0 e e)) (f 20 0 e e))) (f 65 0 (f 3 0 e (f 71 1 (f 15 0 e e) (f 10 0 e e))) (f 2 0 e (f 62 1 e e)))) (f 7 0 (f 1 0 e (f 61 1 e e)) (f 0 0 e (f 60 1 e e)))),(f 25 (-1) e (f 8 0 e (f 6 0 e (f 25 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul23 : pl23.Universal :=
  (pl23.done gl23 (by decide +kernel))

def pl24 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,cn 2,⟨11,3,0⟩,⟨8,1,0⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 2,⟨6,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 2,cn 4⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨5,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 3,⟨5,1,0⟩⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 2,⟨5,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 2,cn 4⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,cn 2,cn 3⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩],
   [⟨⟨6,1,0⟩,⟨6,2,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,cn 2,cn 2⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨5,1,0⟩⟩]⟩

def gl24 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 e (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e)],
   [(f 10 0 e (f 0 0 e (f 10 1 e e))),(f 10 0 (f 21 0 (f 31 (-1) e (f 4 0 (f 5 0 (f 9 0 e (f 6 0 e (f 41 0 e e))) (f 41 0 e e)) (f 36 0 e e))) (f 11 0 (f 19 0 (f 3 0 e (f 22 1 (f 7 0 (f 31 0 e e) (f 21 1 e e)) (f 21 1 e e))) (f 2 0 e (f 20 1 e e))) (f 1 0 e (f 19 1 e e)))) (f 0 0 e (f 19 1 e e))),(f 41 (-1) e (f 9 0 e (f 6 0 e (f 41 0 e e))))],
   [(f 61 0 e (f 8 0 e (f 0 0 e (f 61 1 e e)))),(f 61 0 (f 76 0 (f 16 (-1) e (f 4 0 (f 5 0 (f 9 0 e (f 6 0 e (f 26 0 e e))) (f 26 0 e e)) (f 21 0 e e))) (f 66 0 (f 3 0 e (f 72 1 (f 7 0 (f 16 0 e e) (f 11 0 e e)) (f 11 0 e e))) (f 2 0 e (f 63 1 e e)))) (f 8 0 (f 1 0 e (f 62 1 e e)) (f 0 0 e (f 61 1 e e)))),(f 26 (-1) e (f 9 0 e (f 6 0 e (f 26 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul24 : pl24.Universal :=
  (pl24.done gl24 (by decide +kernel))

def pl31 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 1,⟨3,1,0⟩,cn 2,⟨11,4,1⟩,
   [⟨cn 1,cn 1,⟨3,1,0⟩,⟨8,3,1⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨7,2,1⟩,⟨7,2,1⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,1⟩,⟨4,2,1⟩⟩],
   [⟨cn 1,cn 1,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 1,cn 1,⟨7,2,1⟩,⟨8,3,1⟩⟩],
   [⟨cn 0,cn 0,⟨5,2,1⟩,⟨5,2,1⟩⟩]⟩

def gl31 : Guide :=
  ⟨[(f 1 0 e (f 5 0 e e)),e,(f 5 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 1 0 e (f 4 0 e e))),(f 2 0 e e)],
   [(f 3 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e),(f 1 0 e e)],
   [(f 5 0 e (f 0 0 e (f 9 1 e e))),(f 9 0 e (f 1 0 e (f 3 0 e (f 6 1 e (f 11 0 e e))))),(f 11 (-1) e (f 2 0 e (f 14 0 e e)))],
   [(f 18 0 e (f 4 0 e (f 0 0 e (f 21 1 e e)))),(f 21 0 e (f 1 0 e (f 22 1 e (f 6 0 e e)))),(f 6 (-1) e (f 2 0 e (f 9 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul31 : pl31.Universal :=
  (pl31.done gl31 (by decide +kernel))

def pl32 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 2,⟨3,1,0⟩,cn 5,⟨11,4,1⟩,
   [⟨cn 2,cn 3,⟨3,1,0⟩,⟨8,3,1⟩⟩,⟨cn 4,cn 4,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 5,cn 5,⟨4,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨cn 1,cn 1,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨6,2,1⟩⟩,⟨cn 3,cn 3,⟨3,1,0⟩,⟨6,2,1⟩⟩,⟨cn 4,cn 4,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 5,cn 5,⟨4,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 2,cn 2,⟨7,2,1⟩,⟨7,2,1⟩⟩,⟨cn 3,cn 3,⟨7,2,1⟩,⟨7,3,1⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,1⟩,⟨5,2,1⟩⟩,⟨cn 1,cn 1,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨cn 5,cn 5,⟨3,1,0⟩,⟨3,2,0⟩⟩],
   [⟨cn 2,cn 2,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 2,cn 3,⟨7,2,1⟩,⟨8,3,1⟩⟩],
   [⟨cn 1,cn 1,⟨5,2,1⟩,⟨6,2,1⟩⟩]⟩

def gl32 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) e (f 1 0 (f 2 0 e (f 5 0 e e)) (f 8 0 e e))),(f 5 (-1) e (f 3 0 e (f 4 0 e e)))],
   [(f 0 0 e e),(f 6 0 (f 3 0 e (f 7 0 e e)) (f 2 0 e (f 7 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 11 0 e (f 0 0 e (f 18 1 e e))),(f 18 0 (f 22 (-1) e (f 3 0 (f 4 0 e (f 30 0 e e)) (f 7 0 e (f 26 0 e e)))) (f 12 0 (f 2 0 e (f 6 0 e (f 13 1 e (f 19 1 e e)))) (f 1 0 e (f 18 1 e e)))),(f 30 (-1) e (f 10 0 e (f 5 0 e (f 34 0 e e))))],
   [(f 48 0 e (f 8 0 e (f 0 0 e (f 48 1 e e)))),(f 48 0 (f 56 0 (f 16 (-1) e (f 4 0 e (f 20 0 e e))) (f 52 0 (f 3 0 e (f 7 0 e (f 16 0 e e))) (f 2 0 e (f 53 1 e (f 12 0 e e))))) (f 9 0 e (f 1 0 e (f 49 1 e e)))),(f 20 (-1) e (f 10 0 e (f 5 0 e (f 24 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul32 : pl32.Universal :=
  (pl32.done gl32 (by decide +kernel))

def pl33 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 3,⟨3,1,0⟩,cn 8,⟨11,4,1⟩,
   [⟨cn 3,cn 5,⟨3,1,0⟩,⟨8,3,1⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 7,cn 7,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 8,cn 8,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 1,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 3,cn 3,⟨4,1,0⟩,⟨6,2,1⟩⟩,⟨cn 4,cn 5,⟨3,1,0⟩,⟨6,2,1⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 7,cn 7,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 8,cn 8,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 3,cn 3,⟨7,2,1⟩,⟨7,2,1⟩⟩,⟨cn 4,cn 5,⟨7,2,1⟩,⟨7,3,1⟩⟩],
   [⟨cn 0,cn 1,⟨4,1,1⟩,⟨5,2,1⟩⟩,⟨cn 2,cn 2,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨cn 7,cn 7,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨cn 8,cn 8,⟨3,1,0⟩,⟨4,2,0⟩⟩],
   [⟨cn 3,cn 3,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 3,cn 5,⟨7,2,1⟩,⟨8,3,1⟩⟩],
   [⟨cn 1,cn 1,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨5,2,1⟩,⟨6,2,1⟩⟩]⟩

def gl33 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 6 (-1) e (f 3 0 e (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 e (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 13 0 e (f 0 0 e (f 13 1 e e))),(f 14 0 (f 23 0 (f 33 (-1) e (f 4 0 (f 11 0 e (f 5 0 e (f 43 0 e e))) (f 38 0 e e))) (f 21 0 (f 3 0 e (f 8 0 e (f 24 1 (f 33 0 e e) (f 23 1 e e)))) (f 2 0 e (f 7 0 e (f 15 1 e (f 22 1 e e)))))) (f 13 0 (f 1 0 e (f 21 1 e e)) (f 0 0 e (f 21 1 e e)))),(f 43 (-1) e (f 12 0 e (f 6 0 e (f 43 0 e e))))],
   [(f 64 0 e (f 9 0 e (f 0 0 e (f 64 1 e e)))),(f 64 0 (f 79 0 (f 19 (-1) e (f 4 0 (f 11 0 e (f 5 0 e (f 29 0 e e))) (f 24 0 e e))) (f 69 0 (f 3 0 e (f 8 0 e (f 75 1 (f 19 0 e e) (f 14 0 e e)))) (f 2 0 e (f 70 1 e (f 14 0 e e))))) (f 9 0 (f 10 0 e (f 1 0 e (f 65 1 e e))) (f 0 0 e (f 64 1 e e)))),(f 29 (-1) e (f 12 0 e (f 6 0 e (f 29 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul33 : pl33.Universal :=
  (pl33.done gl33 (by decide +kernel))

def pl34 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,⟨4,1,0⟩,⟨3,1,0⟩,⟨11,3,0⟩,⟨11,4,1⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨3,1,0⟩,⟨8,3,1⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩,⟨6,2,1⟩⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,⟨3,1,0⟩,⟨6,2,1⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨7,2,1⟩,⟨7,2,1⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,⟨7,2,1⟩,⟨7,3,1⟩⟩,⟨⟨6,1,0⟩,⟨6,2,0⟩,⟨7,2,1⟩,⟨8,3,1⟩⟩,⟨⟨7,2,0⟩,⟨7,2,0⟩,⟨7,2,1⟩,⟨7,3,1⟩⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨4,1,1⟩,⟨5,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨⟨10,2,0⟩,⟨11,3,0⟩,⟨3,1,0⟩,⟨4,2,0⟩⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨7,2,1⟩,⟨8,3,1⟩⟩],
   [⟨cn 1,⟨2,1,0⟩,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,2,1⟩,⟨6,2,1⟩⟩]⟩

def gl34 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 7 0 (f 3 0 e (f 8 0 e e)) (f 2 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 15 0 e (f 0 0 e (f 15 1 e e))),(f 16 0 (f 26 0 (f 36 (-1) e (f 4 0 (f 13 0 (f 14 0 e (f 6 0 e (f 46 0 e e))) (f 5 0 e (f 46 0 e e))) (f 41 0 e e))) (f 24 0 (f 3 0 e (f 8 0 (f 9 0 (f 10 0 e (f 36 0 e e)) (f 26 1 e e)) (f 27 1 e (f 26 1 e e)))) (f 2 0 e (f 7 0 e (f 17 1 e (f 25 1 e e)))))) (f 15 0 (f 1 0 e (f 24 1 e e)) (f 0 0 e (f 24 1 e e)))),(f 46 (-1) e (f 14 0 e (f 6 0 e (f 46 0 e e))))],
   [(f 66 0 e (f 11 0 e (f 0 0 e (f 66 1 e e)))),(f 66 0 (f 81 0 (f 21 (-1) e (f 4 0 (f 13 0 (f 14 0 e (f 6 0 e (f 31 0 e e))) (f 5 0 e (f 31 0 e e))) (f 26 0 e e))) (f 71 0 (f 3 0 e (f 8 0 (f 9 0 (f 10 0 e (f 21 0 e e)) (f 16 0 e e)) (f 77 1 e (f 16 0 e e)))) (f 2 0 e (f 72 1 e (f 16 0 e e))))) (f 11 0 (f 12 0 e (f 1 0 e (f 67 1 e e))) (f 0 0 e (f 66 1 e e)))),(f 31 (-1) e (f 14 0 e (f 6 0 e (f 31 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ul34 : pl34.Universal :=
  (pl34.done gl34 (by decide +kernel))

def peq1 : Pattern :=
  ⟨⟨10,4,0⟩,⟨5,2,0⟩,cn 1,⟨3,1,0⟩,cn 3,⟨10,4,0⟩,
   [⟨cn 1,cn 1,⟨3,1,0⟩,⟨7,3,0⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 3,cn 3,⟨4,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 1,cn 1,⟨3,1,0⟩,⟨5,2,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 3,cn 3,⟨4,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,2,0⟩,⟨6,2,0⟩⟩,⟨cn 1,cn 1,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 3,cn 3,⟨3,1,0⟩,⟨3,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨6,2,0⟩,⟨7,3,0⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 2,cn 2,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,2,0⟩⟩,⟨cn 0,cn 0,⟨6,2,0⟩,⟨6,2,0⟩⟩]⟩

def geq1 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 7 (-1) e (f 2 0 e (f 4 0 e e))),(f 4 (-1) e (f 3 0 e (f 10 0 e e)))],
   [(f 0 0 e e),(f 1 0 e (f 4 0 e e)),(f 5 0 e (f 2 0 e (f 6 0 e e))),(f 3 0 e e)],
   [(f 4 0 e (f 0 0 e e)),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 5 0 e e),(f 1 0 e e)],
   [(f 15 0 e (f 0 0 e (f 4 0 e (f 10 1 e e)))),(f 16 0 (f 19 (-1) e (f 7 0 e (f 2 0 e (f 23 0 e e)))) (f 1 0 e (f 5 0 e (f 19 0 e e)))),(f 23 (-1) e (f 8 0 e (f 3 0 e (f 24 0 e e))))],
   [(f 34 0 e (f 6 0 e (f 0 0 e (f 4 0 e (f 35 1 e e))))),(f 38 0 (f 10 (-1) e (f 7 0 e (f 2 0 e (f 14 0 e e)))) (f 1 0 e (f 5 0 e (f 10 0 e e)))),(f 14 (-1) e (f 8 0 e (f 3 0 e (f 15 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ueq1 : peq1.Universal :=
  (peq1.done geq1 (by decide +kernel))

def peq2 : Pattern :=
  ⟨⟨10,4,0⟩,⟨5,2,0⟩,cn 2,⟨3,1,0⟩,cn 6,⟨10,4,0⟩,
   [⟨cn 2,cn 3,⟨3,1,0⟩,⟨7,3,0⟩⟩,⟨cn 4,cn 4,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 5,cn 5,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 6,cn 6,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 2,cn 3,⟨3,1,0⟩,⟨5,2,0⟩⟩,⟨cn 4,cn 4,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 5,cn 5,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 6,cn 6,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨6,2,0⟩,⟨6,2,0⟩⟩,⟨cn 2,cn 2,⟨6,2,0⟩,⟨6,3,0⟩⟩,⟨cn 3,cn 3,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨cn 1,cn 1,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 4,cn 4,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 5,cn 5,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨4,2,0⟩⟩],
   [⟨cn 2,cn 3,⟨6,2,0⟩,⟨7,3,0⟩⟩,⟨cn 4,cn 4,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 4,cn 4,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨4,2,0⟩,⟨4,2,0⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨6,2,0⟩⟩]⟩

def geq2 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 6 (-1) e (f 3 0 e (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 5 (-1) e (f 4 0 e (f 13 0 e e)))],
   [(f 0 0 e e),(f 2 0 e (f 6 0 e e)),(f 7 0 e (f 3 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 5 0 e (f 0 0 e e)),(f 6 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 15 0 e (f 0 0 e (f 22 1 e e))),(f 23 0 (f 29 (-1) (f 39 (-1) e (f 12 0 e (f 4 0 e (f 39 0 e e)))) (f 2 0 (f 11 0 e (f 3 0 e (f 39 0 e e))) (f 8 0 e (f 34 0 e e)))) (f 22 0 (f 2 0 e (f 7 0 e (f 25 1 e e))) (f 1 0 e (f 6 0 e (f 16 1 e e))))),(f 39 (-1) e (f 13 0 e (f 5 0 e (f 39 0 e e))))],
   [(f 60 0 e (f 9 0 e (f 0 0 e (f 56 1 e e)))),(f 65 0 (f 15 (-1) (f 25 (-1) e (f 12 0 e (f 4 0 e (f 25 0 e e)))) (f 2 0 (f 11 0 e (f 3 0 e (f 25 0 e e))) (f 8 0 e (f 20 0 e e)))) (f 10 0 (f 2 0 e (f 7 0 e (f 15 0 e e))) (f 1 0 e (f 6 0 e (f 61 1 e e))))),(f 25 (-1) e (f 13 0 e (f 5 0 e (f 25 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ueq2 : peq2.Universal :=
  (peq2.done geq2 (by decide +kernel))

def peq3 : Pattern :=
  ⟨⟨10,4,0⟩,⟨5,2,0⟩,cn 3,⟨3,1,0⟩,cn 9,⟨10,4,0⟩,
   [⟨cn 3,cn 5,⟨3,1,0⟩,⟨7,3,0⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨cn 7,cn 7,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 8,cn 9,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,2,0⟩,⟨5,2,0⟩⟩,⟨cn 1,cn 1,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 3,cn 5,⟨3,1,0⟩,⟨5,2,0⟩⟩,⟨cn 6,cn 6,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨cn 7,cn 7,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 8,cn 9,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 2,cn 2,⟨6,2,0⟩,⟨6,2,0⟩⟩,⟨cn 3,cn 4,⟨6,2,0⟩,⟨6,3,0⟩⟩,⟨cn 5,cn 5,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨3,1,0⟩,⟨4,2,0⟩⟩,⟨cn 1,cn 1,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨cn 2,cn 2,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 7,cn 7,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨cn 8,cn 9,⟨3,1,0⟩,⟨4,2,0⟩⟩],
   [⟨cn 3,cn 5,⟨6,2,0⟩,⟨7,3,0⟩⟩,⟨cn 6,cn 6,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨cn 6,cn 6,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨6,2,0⟩⟩]⟩

def geq3 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 7 0 e e)),(f 8 0 e (f 4 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 6 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 6 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 16 0 e (f 0 0 e (f 25 1 e e))),(f 26 0 (f 32 (-1) (f 47 (-1) e (f 14 0 (f 15 0 e (f 6 0 e (f 47 0 e e))) (f 5 0 e (f 47 0 e e)))) (f 3 0 (f 13 0 e (f 4 0 e (f 47 0 e e))) (f 8 0 (f 9 0 e (f 42 0 e e)) (f 37 0 e e)))) (f 17 0 (f 25 0 (f 3 0 e (f 8 0 e (f 28 1 e e))) (f 2 0 e (f 7 0 e (f 18 1 e e)))) (f 1 0 e (f 25 1 e e)))),(f 47 (-1) e (f 15 0 e (f 6 0 e (f 47 0 e e))))],
   [(f 72 0 e (f 10 0 e (f 0 0 e (f 67 1 e e)))),(f 77 0 (f 17 (-1) (f 32 (-1) e (f 14 0 (f 15 0 e (f 6 0 e (f 32 0 e e))) (f 5 0 e (f 32 0 e e)))) (f 3 0 (f 13 0 e (f 4 0 e (f 32 0 e e))) (f 8 0 (f 9 0 e (f 27 0 e e)) (f 22 0 e e)))) (f 11 0 (f 12 0 (f 3 0 e (f 8 0 e (f 78 1 e e))) (f 2 0 e (f 7 0 e (f 73 1 e e)))) (f 1 0 e (f 68 1 e e)))),(f 32 (-1) e (f 15 0 e (f 6 0 e (f 32 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ueq3 : peq3.Universal :=
  (peq3.done geq3 (by decide +kernel))

def peq4 : Pattern :=
  ⟨⟨10,4,0⟩,⟨5,2,0⟩,⟨4,1,0⟩,⟨3,1,0⟩,⟨12,3,0⟩,⟨10,4,0⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨3,1,0⟩,⟨7,3,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨3,1,0⟩,⟨6,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨cn 0,⟨1,1,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨3,1,0⟩,⟨5,2,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨4,1,0⟩,⟨5,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨6,2,0⟩,⟨6,2,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨6,2,0⟩,⟨6,3,0⟩⟩,⟨⟨5,1,0⟩,⟨5,2,0⟩,⟨6,2,0⟩,⟨7,3,0⟩⟩,⟨⟨6,2,0⟩,⟨6,2,0⟩,⟨6,2,0⟩,⟨6,3,0⟩⟩,⟨⟨7,2,0⟩,⟨7,2,0⟩,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 0,⟨1,1,0⟩,⟨3,1,0⟩,⟨4,2,0⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨3,1,0⟩,⟨3,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨3,1,0⟩,⟨4,2,0⟩⟩],
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨6,2,0⟩,⟨7,3,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨3,1,0⟩,⟨3,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨6,2,0⟩,⟨6,2,0⟩⟩],
   [⟨cn 1,⟨1,1,0⟩,⟨5,2,0⟩,⟨5,2,0⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨4,2,0⟩,⟨5,2,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,0⟩,⟨6,2,0⟩⟩]⟩

def geq4 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e (f 4 0 e (f 5 0 e e)))],
   [(f 0 0 e e),(f 3 0 e (f 7 0 e e)),(f 8 0 e (f 4 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 7 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 7 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 18 0 e (f 0 0 e (f 18 1 e e))),(f 19 0 (f 29 0 (f 44 (-1) e (f 15 0 (f 16 0 (f 17 0 e (f 6 0 e (f 49 0 e e))) (f 5 0 e (f 49 0 e e))) (f 4 0 e (f 49 0 e e)))) (f 27 0 (f 3 0 e (f 8 0 (f 9 0 (f 10 0 (f 11 0 e (f 44 0 e e)) (f 39 0 e e)) (f 29 1 e e)) (f 30 1 e e))) (f 2 0 e (f 7 0 e (f 20 1 e e))))) (f 18 0 (f 1 0 e (f 27 1 e e)) (f 0 0 e (f 27 1 e e)))),(f 49 (-1) e (f 17 0 e (f 6 0 e (f 49 0 e e))))],
   [(f 74 0 e (f 12 0 e (f 0 0 e (f 69 1 e e)))),(f 79 0 (f 19 (-1) (f 34 (-1) e (f 17 0 e (f 6 0 e (f 34 0 e e)))) (f 3 0 (f 15 0 (f 16 0 (f 17 0 e (f 6 0 e (f 34 0 e e))) (f 5 0 e (f 34 0 e e))) (f 4 0 e (f 34 0 e e))) (f 9 0 (f 10 0 (f 11 0 e (f 29 0 e e)) (f 24 0 e e)) (f 19 0 e e)))) (f 12 0 (f 13 0 (f 14 0 (f 3 0 e (f 8 0 e (f 80 1 e e))) (f 2 0 e (f 7 0 e (f 75 1 e e)))) (f 1 0 e (f 70 1 e e))) (f 0 0 e (f 69 1 e e)))),(f 34 (-1) e (f 17 0 e (f 6 0 e (f 34 0 e e))))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ueq4 : peq4.Universal :=
  (peq4.done geq4 (by decide +kernel))

def pmid1 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 1,⟨4,1,1⟩,cn 4,⟨1,0,1⟩,
   [⟨cn 1,cn 1,⟨4,1,1⟩,⟨9,3,2⟩⟩,⟨cn 2,cn 2,⟨4,1,1⟩,⟨8,2,2⟩⟩,⟨cn 3,cn 3,⟨6,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨7,2,1⟩⟩,⟨cn 1,cn 1,⟨4,1,1⟩,⟨7,2,2⟩⟩,⟨cn 2,cn 2,⟨5,1,1⟩,⟨7,2,2⟩⟩,⟨cn 3,cn 3,⟨6,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 1,cn 1,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 3,cn 3,⟨5,1,2⟩,⟨5,2,2⟩⟩],
   [⟨cn 1,cn 1,⟨8,2,2⟩,⟨9,3,2⟩⟩,⟨cn 2,cn 2,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 2,cn 2,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨5,2,1⟩⟩,⟨cn 0,cn 0,⟨7,2,1⟩,⟨7,2,1⟩⟩]⟩

def gmid1 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 7 (-1) (f 4 (-1) e (f 3 0 e (f 10 0 e e))) (f 2 0 e (f 4 0 e e))),(f 10 (-1) e e)],
   [(f 0 0 e e),(f 1 0 e (f 4 0 e e)),(f 5 0 e (f 2 0 e (f 6 0 e e))),(f 3 0 e e)],
   [(f 4 0 e (f 0 0 e (f 5 0 e e))),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 13 (-1) e (f 0 0 e (f 8 0 e e))),(f 14 (-1) (f 17 (-1) (f 21 (-1) e (f 6 0 e (f 3 0 e (f 22 0 e e)))) (f 2 0 e (f 21 0 e e))) (f 1 0 e (f 4 0 e (f 17 0 e e)))),(f 22 (-1) e e)],
   [(f 32 (-1) e (f 5 0 e (f 0 0 e (f 33 0 e e)))),(f 36 (-1) (f 8 (-1) (f 12 (-1) e (f 6 0 e (f 3 0 e (f 13 0 e e)))) (f 2 0 e (f 12 0 e e))) (f 1 0 e (f 4 0 e (f 8 0 e e)))),(f 13 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem umid1 : pmid1.Universal :=
  (pmid1.done gmid1 (by decide +kernel))

def pmid2 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 2,⟨4,1,1⟩,cn 7,⟨1,0,1⟩,
   [⟨cn 2,cn 3,⟨4,1,1⟩,⟨9,3,2⟩⟩,⟨cn 4,cn 4,⟨4,1,1⟩,⟨8,2,2⟩⟩,⟨cn 5,cn 5,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨cn 6,cn 6,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 1,cn 1,⟨5,1,1⟩,⟨7,2,1⟩⟩,⟨cn 2,cn 3,⟨4,1,1⟩,⟨7,2,2⟩⟩,⟨cn 4,cn 4,⟨5,1,1⟩,⟨7,2,2⟩⟩,⟨cn 5,cn 5,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨cn 6,cn 6,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 2,cn 2,⟨8,2,2⟩,⟨8,3,2⟩⟩,⟨cn 3,cn 3,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨cn 1,cn 1,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 5,cn 5,⟨5,1,2⟩,⟨5,2,2⟩⟩,⟨cn 6,cn 6,⟨5,1,2⟩,⟨6,2,2⟩⟩],
   [⟨cn 2,cn 3,⟨8,2,2⟩,⟨9,3,2⟩⟩,⟨cn 4,cn 4,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 4,cn 4,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,2,1⟩,⟨5,2,1⟩⟩,⟨cn 1,cn 1,⟨5,1,1⟩,⟨7,2,1⟩⟩]⟩

def gmid2 : Guide :=
  ⟨[(f 1 0 e (f 9 0 e e)),(f 9 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 13 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 9 0 e e))),(f 6 (-1) e e)],
   [(f 0 0 e e),(f 2 0 e (f 6 0 e e)),(f 7 0 e (f 3 0 e (f 8 0 e e))),(f 4 0 e e),(f 5 0 e e)],
   [(f 5 0 e (f 0 0 e e)),(f 6 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 13 (-1) e (f 0 0 e (f 20 0 e e))),(f 21 (-1) (f 27 (-1) (f 37 (-1) e (f 10 0 (f 11 0 e (f 5 0 e (f 37 0 e e))) (f 4 0 e (f 37 0 e e)))) (f 2 0 (f 32 (-1) e (f 3 0 e (f 37 0 e e))) (f 7 0 e (f 32 0 e e)))) (f 20 (-1) (f 2 0 e (f 6 0 e (f 23 0 e e))) (f 1 0 e (f 14 0 e e)))),(f 37 (-1) e e)],
   [(f 58 (-1) e (f 8 0 e (f 0 0 e (f 54 0 e e)))),(f 63 (-1) (f 13 (-1) (f 23 (-1) e (f 10 0 (f 11 0 e (f 5 0 e (f 23 0 e e))) (f 4 0 e (f 23 0 e e)))) (f 2 0 (f 18 (-1) e (f 3 0 e (f 23 0 e e))) (f 7 0 e (f 18 0 e e)))) (f 9 0 (f 2 0 e (f 6 0 e (f 13 0 e e))) (f 1 0 e (f 59 0 e e)))),(f 23 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem umid2 : pmid2.Universal :=
  (pmid2.done gmid2 (by decide +kernel))

def pmid3 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,cn 3,⟨4,1,1⟩,cn 10,⟨1,0,1⟩,
   [⟨cn 3,cn 5,⟨4,1,1⟩,⟨9,3,2⟩⟩,⟨cn 6,cn 6,⟨4,1,1⟩,⟨8,2,2⟩⟩,⟨cn 7,cn 7,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨cn 8,cn 9,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨cn 1,cn 1,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨5,1,1⟩,⟨7,2,1⟩⟩,⟨cn 3,cn 5,⟨4,1,1⟩,⟨7,2,2⟩⟩,⟨cn 6,cn 6,⟨5,1,1⟩,⟨7,2,2⟩⟩,⟨cn 7,cn 7,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨cn 8,cn 9,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 3,cn 4,⟨8,2,2⟩,⟨8,3,2⟩⟩,⟨cn 5,cn 5,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,cn 0,⟨4,1,1⟩,⟨5,2,1⟩⟩,⟨cn 1,cn 1,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨cn 2,cn 2,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 7,cn 7,⟨5,1,2⟩,⟨5,2,2⟩⟩,⟨cn 8,cn 9,⟨5,1,2⟩,⟨6,2,2⟩⟩],
   [⟨cn 3,cn 5,⟨8,2,2⟩,⟨9,3,2⟩⟩,⟨cn 6,cn 6,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨cn 6,cn 6,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 1,cn 1,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨cn 2,cn 2,⟨5,1,1⟩,⟨7,2,1⟩⟩]⟩

def gmid3 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e e)],
   [(f 0 0 e e),(f 3 0 e (f 7 0 e e)),(f 8 0 e (f 4 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 6 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 14 (-1) e (f 0 0 e (f 23 0 e e))),(f 24 (-1) (f 30 (-1) (f 45 (-1) e (f 12 0 (f 13 0 e (f 6 0 e (f 45 0 e e))) (f 5 0 e (f 45 0 e e)))) (f 3 0 (f 40 (-1) e (f 4 0 e (f 45 0 e e))) (f 7 0 (f 8 0 e (f 40 0 e e)) (f 35 0 e e)))) (f 15 (-1) (f 23 (-1) (f 3 0 e (f 7 0 e (f 26 0 e e))) (f 2 0 e (f 16 0 e e))) (f 1 0 e (f 23 0 e e)))),(f 45 (-1) e e)],
   [(f 70 (-1) e (f 9 0 e (f 0 0 e (f 65 0 e e)))),(f 75 (-1) (f 15 (-1) (f 30 (-1) e (f 12 0 (f 13 0 e (f 6 0 e (f 30 0 e e))) (f 5 0 e (f 30 0 e e)))) (f 3 0 (f 25 (-1) e (f 4 0 e (f 30 0 e e))) (f 7 0 (f 8 0 e (f 25 0 e e)) (f 20 0 e e)))) (f 10 0 (f 11 0 (f 3 0 e (f 7 0 e (f 76 0 e e))) (f 2 0 e (f 71 0 e e))) (f 1 0 e (f 66 0 e e)))),(f 30 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem umid3 : pmid3.Universal :=
  (pmid3.done gmid3 (by decide +kernel))

def pmid4 : Pattern :=
  ⟨⟨12,4,2⟩,⟨6,2,1⟩,⟨4,1,0⟩,⟨4,1,1⟩,⟨13,3,0⟩,⟨1,0,1⟩,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨4,1,1⟩,⟨9,3,2⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨4,1,1⟩,⟨8,2,2⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨cn 0,⟨1,1,0⟩,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,1⟩,⟨7,2,1⟩⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨4,1,1⟩,⟨7,2,2⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨5,1,1⟩,⟨7,2,2⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨6,2,2⟩,⟨7,2,2⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨7,2,2⟩,⟨7,2,2⟩⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨8,2,2⟩,⟨8,3,2⟩⟩,⟨⟨5,1,0⟩,⟨5,2,0⟩,⟨8,2,2⟩,⟨9,3,2⟩⟩,⟨⟨6,2,0⟩,⟨6,2,0⟩,⟨8,2,2⟩,⟨8,3,2⟩⟩,⟨⟨7,2,0⟩,⟨7,2,0⟩,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 0,⟨1,1,0⟩,⟨4,1,1⟩,⟨5,2,1⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨4,1,1⟩,⟨4,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨5,1,2⟩,⟨5,2,2⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨5,1,2⟩,⟨6,2,2⟩⟩],
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,⟨8,2,2⟩,⟨9,3,2⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨4,1,1⟩,⟨4,1,1⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨8,2,2⟩,⟨8,2,2⟩⟩],
   [⟨cn 1,⟨1,1,0⟩,⟨6,2,1⟩,⟨6,2,1⟩⟩,⟨⟨2,1,0⟩,⟨2,1,0⟩,⟨5,2,1⟩,⟨6,2,1⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,1⟩,⟨7,2,1⟩⟩]⟩

def gmid4 : Guide :=
  ⟨[(f 1 0 e (f 10 0 e e)),(f 10 (-1) (f 6 (-1) e (f 3 0 (f 5 (-1) e (f 4 0 e (f 5 0 e e))) (f 5 0 e e))) (f 1 0 (f 2 0 e (f 6 0 e e)) (f 10 0 e e))),(f 5 (-1) e e)],
   [(f 0 0 e e),(f 3 0 e (f 7 0 e e)),(f 8 0 e (f 4 0 e (f 9 0 e e))),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 5 0 e e) e),(f 6 0 e e),(f 7 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 16 (-1) e (f 0 0 e (f 16 0 e e))),(f 17 (-1) (f 27 (-1) (f 29 (-1) (f 47 (-1) e (f 14 0 (f 15 0 e (f 6 0 e (f 47 0 e e))) (f 5 0 e (f 47 0 e e)))) (f 42 (-1) e (f 4 0 e (f 47 0 e e)))) (f 25 (-1) (f 3 0 e (f 7 0 (f 8 0 (f 9 0 (f 10 0 e (f 42 0 e e)) (f 37 0 e e)) (f 27 0 e e)) (f 28 0 e e))) (f 2 0 e (f 18 0 e e)))) (f 16 (-1) (f 1 0 e (f 25 0 e e)) (f 0 0 e (f 25 0 e e)))),(f 47 (-1) e e)],
   [(f 72 (-1) e (f 11 0 e (f 0 0 e (f 67 0 e e)))),(f 77 (-1) (f 82 (-1) (f 83 (-1) (f 32 (-1) e (f 14 0 (f 15 0 e (f 6 0 e (f 32 0 e e))) (f 5 0 e (f 32 0 e e)))) (f 27 (-1) e (f 4 0 e (f 32 0 e e)))) (f 3 0 e (f 8 0 (f 9 0 (f 10 0 e (f 27 0 e e)) (f 22 0 e e)) (f 17 0 e e)))) (f 11 0 (f 12 0 (f 13 0 (f 3 0 e (f 7 0 e (f 78 0 e e))) (f 2 0 e (f 73 0 e e))) (f 1 0 e (f 68 0 e e))) (f 0 0 e (f 67 0 e e)))),(f 32 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem umid4 : pmid4.Universal :=
  (pmid4.done gmid4 (by decide +kernel))

def ph01 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,⟨4,1,0⟩,cn 4,⟨2,1,0⟩,
   [⟨cn 1,cn 2,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨cn 3,cn 3,⟨6,2,0⟩,⟨7,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 1,cn 1,⟨4,1,0⟩,⟨7,2,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨7,2,0⟩⟩,⟨cn 3,cn 3,⟨6,2,0⟩,⟨7,2,0⟩⟩],
   [],
   [⟨cn 0,cn 0,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 1,cn 2,⟨8,2,0⟩,⟨8,2,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨4,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh01 : Guide :=
  ⟨[(f 1 0 e (f 6 0 e e)),(f 6 (-1) e (f 1 0 (f 4 (-1) e (f 2 0 e (f 3 0 e e))) (f 4 0 e e))),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e (f 4 0 e e))) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 5 (-1) e (f 0 0 e (f 6 0 e e))),(f 10 (-1) (f 15 (-1) e (f 3 0 e (f 15 0 e e))) (f 1 0 (f 12 (-1) e (f 2 0 e (f 15 0 e e))) (f 10 0 e e))),(f 15 (-1) e e)],
   [(f 24 (-1) e (f 4 0 e (f 0 0 e (f 24 0 e e)))),(f 27 (-1) (f 9 (-1) e (f 3 0 e (f 9 0 e e))) (f 1 0 (f 6 (-1) e (f 2 0 e (f 9 0 e e))) (f 27 0 e e))),(f 9 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh01 : ph01.Universal :=
  (ph01.done gh01 (by decide +kernel))

def ph02 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,⟨4,1,0⟩,cn 7,⟨2,1,0⟩,
   [⟨cn 2,cn 4,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨cn 5,cn 5,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨cn 6,cn 6,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 2,cn 2,⟨4,1,0⟩,⟨7,2,0⟩⟩,⟨cn 3,cn 3,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨cn 4,cn 4,⟨5,1,0⟩,⟨7,2,0⟩⟩,⟨cn 5,cn 5,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨cn 6,cn 6,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [],
   [],
   [⟨cn 2,cn 2,⟨8,2,0⟩,⟨8,2,0⟩⟩,⟨cn 4,cn 4,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 4,cn 4,⟨8,2,0⟩,⟨8,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh02 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 7 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 7 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 21 (-1) e (f 4 0 (f 25 (-1) e (f 5 0 (f 29 (-1) e (f 6 0 e (f 25 0 e e))) (f 25 0 e e))) (f 25 0 e e))) (f 7 (-1) (f 2 0 (f 3 0 e (f 14 0 e e)) (f 13 0 e e)) (f 1 0 e (f 8 0 e e)))),(f 25 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e))) (f 16 0 e e))) (f 48 (-1) (f 2 0 (f 3 0 e (f 8 0 e e)) (f 56 0 e e)) (f 1 0 e (f 52 0 e e)))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh02 : ph02.Universal :=
  (ph02.done gh02 (by decide +kernel))

def ph03 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,⟨4,1,0⟩,cn 10,⟨2,1,0⟩,
   [⟨cn 3,cn 6,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨cn 7,cn 7,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨cn 8,cn 9,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [⟨cn 0,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 3,cn 3,⟨4,1,0⟩,⟨7,2,0⟩⟩,⟨cn 4,cn 5,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨cn 6,cn 6,⟨5,1,0⟩,⟨7,2,0⟩⟩,⟨cn 7,cn 7,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨cn 8,cn 9,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [],
   [],
   [⟨cn 3,cn 3,⟨8,2,0⟩,⟨8,2,0⟩⟩,⟨cn 6,cn 6,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨cn 6,cn 6,⟨8,2,0⟩,⟨8,2,0⟩⟩],
   [⟨cn 1,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh03 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 8 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 26 0 e e))) (f 26 0 e e))) (f 15 0 e e))) (f 7 (-1) (f 2 0 (f 3 0 e (f 15 0 e e)) (f 14 0 e e)) (f 0 0 (f 1 0 e (f 8 0 e e)) (f 7 0 e e)))),(f 26 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e))) (f 16 0 e e))) (f 8 0 e e))) (f 48 (-1) (f 2 0 (f 3 0 e (f 8 0 e e)) (f 56 0 e e)) (f 0 0 (f 1 0 e (f 52 0 e e)) (f 48 0 e e)))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh03 : ph03.Universal :=
  (ph03.done gh03 (by decide +kernel))

def ph04 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩,⟨13,3,0⟩,⟨2,1,0⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨4,1,0⟩,⟨7,2,0⟩⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,⟨4,1,0⟩,⟨8,2,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨5,1,0⟩,⟨7,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨6,2,0⟩,⟨7,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨7,2,0⟩,⟨7,2,0⟩⟩],
   [],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨8,2,0⟩,⟨8,2,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨4,1,0⟩,⟨4,1,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨8,2,0⟩,⟨8,2,0⟩⟩],
   [⟨cn 1,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh04 : Guide :=
  ⟨[(f 1 0 e (f 8 0 e e)),(f 8 (-1) (f 4 (-1) e (f 3 0 e (f 4 0 e e))) (f 1 0 (f 5 (-1) e (f 2 0 e (f 4 0 e e))) (f 8 0 e e))),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e (f 9 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e (f 26 0 e e))) (f 26 0 e e))) (f 26 0 e e))) (f 15 0 e e))) (f 7 (-1) (f 2 0 (f 3 0 e (f 15 0 e e)) (f 14 0 e e)) (f 0 0 (f 1 0 e (f 8 0 e e)) (f 7 0 e e)))),(f 26 (-1) e e)],
   [(f 48 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e (f 16 0 e e))) (f 16 0 e e))) (f 16 0 e e))) (f 8 0 e e))) (f 48 (-1) (f 2 0 (f 3 0 e (f 8 0 e e)) (f 56 0 e e)) (f 0 0 (f 1 0 e (f 52 0 e e)) (f 48 0 e e)))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh04 : ph04.Universal :=
  (ph04.done gh04 (by decide +kernel))

def ph11 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,⟨5,1,0⟩,cn 4,⟨4,1,0⟩,
   [⟨cn 1,cn 2,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨cn 3,cn 3,⟨8,2,0⟩,⟨9,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 1,cn 1,⟨5,1,0⟩,⟨8,2,0⟩⟩,⟨cn 2,cn 2,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 3,cn 3,⟨8,2,0⟩,⟨9,2,0⟩⟩],
   [],
   [],
   [⟨cn 1,cn 1,⟨9,2,0⟩,⟨9,2,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh11 : Guide :=
  ⟨[(f 1 0 e e),(f 6 (-1) e (f 1 0 (f 4 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 14 (-1) e (f 3 0 e e)) (f 1 0 (f 11 (-1) e (f 2 0 e e)) (f 9 0 e e))),(f 14 (-1) e e)],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 26 (-1) (f 8 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) (f 26 0 e e))),(f 8 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh11 : ph11.Universal :=
  (ph11.done gh11 (by decide +kernel))

def ph12 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,⟨5,1,0⟩,cn 7,⟨4,1,0⟩,
   [⟨cn 2,cn 4,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨cn 5,cn 5,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨cn 6,cn 6,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨8,2,0⟩⟩,⟨cn 3,cn 3,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨cn 4,cn 4,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 5,cn 5,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨cn 6,cn 6,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [],
   [],
   [⟨cn 2,cn 2,⟨9,2,0⟩,⟨9,2,0⟩⟩,⟨cn 4,cn 4,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh12 : Guide :=
  ⟨[(f 1 0 e e),(f 7 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 21 (-1) e (f 4 0 (f 25 (-1) e (f 5 0 (f 29 (-1) e (f 6 0 e e)) e)) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 13 0 e e)) (f 8 0 e e))),(f 25 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh12 : ph12.Universal :=
  (ph12.done gh12 (by decide +kernel))

def ph13 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,⟨5,1,0⟩,cn 10,⟨4,1,0⟩,
   [⟨cn 3,cn 6,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨cn 7,cn 7,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨cn 8,cn 9,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [⟨cn 0,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 3,cn 3,⟨5,1,0⟩,⟨8,2,0⟩⟩,⟨cn 4,cn 5,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨cn 6,cn 6,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 7,cn 7,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨cn 8,cn 9,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [],
   [],
   [⟨cn 3,cn 3,⟨9,2,0⟩,⟨9,2,0⟩⟩,⟨cn 6,cn 6,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh13 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh13 : ph13.Universal :=
  (ph13.done gh13 (by decide +kernel))

def ph14 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨5,1,0⟩,⟨13,3,0⟩,⟨4,1,0⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [⟨cn 0,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨5,1,0⟩,⟨8,2,0⟩⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,⟨5,1,0⟩,⟨9,2,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨8,2,0⟩,⟨9,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨9,2,0⟩,⟨9,2,0⟩⟩],
   [],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨9,2,0⟩,⟨9,2,0⟩⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩],
   [⟨cn 1,⟨2,1,0⟩,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨5,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh14 : Guide :=
  ⟨[(f 1 0 e e),(f 8 (-1) (f 4 (-1) e (f 3 0 e e)) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 4 (-1) e e)],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 (f 4 0 e e) e),(f 5 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 14 (-1) (f 18 (-1) (f 30 (-1) e (f 6 0 e e)) (f 3 0 (f 22 (-1) e (f 4 0 (f 26 (-1) e (f 5 0 (f 30 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 14 0 e e)) (f 8 0 e e)) (f 7 0 e e))),(f 26 (-1) e e)],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 8 (-1) (f 20 (-1) e (f 6 0 e e)) (f 3 0 (f 12 (-1) e (f 4 0 (f 16 (-1) e (f 5 0 (f 20 (-1) e (f 6 0 e e)) e)) e)) e)) (f 0 0 (f 1 0 (f 2 0 (f 3 0 e e) (f 56 0 e e)) (f 52 0 e e)) (f 48 0 e e))),(f 16 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh14 : ph14.Universal :=
  (ph14.done gh14 (by decide +kernel))

def ph21 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,⟨6,1,0⟩,cn 4,⟨6,1,0⟩,
   [⟨cn 1,cn 2,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨cn 3,cn 3,⟨10,2,0⟩,⟨11,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 1,cn 1,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 2,cn 2,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 3,cn 3,⟨10,2,0⟩,⟨11,2,0⟩⟩],
   [],
   [],
   [⟨cn 1,cn 1,⟨10,2,0⟩,⟨10,2,0⟩⟩,⟨cn 2,cn 2,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh21 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 2 (-1) e (f 3 (-1) e e))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 9 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 1 0 (f 11 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 14 (-1) e e))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 26 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 1 0 (f 5 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e (f 8 (-1) e e))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh21 : ph21.Universal :=
  (ph21.done gh21 (by decide +kernel))

def ph22 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,⟨6,1,0⟩,cn 7,⟨6,1,0⟩,
   [⟨cn 2,cn 4,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨cn 5,cn 5,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨cn 6,cn 6,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 1,cn 1,⟨6,1,0⟩,⟨6,1,0⟩⟩,⟨cn 2,cn 2,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 3,cn 3,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨cn 4,cn 4,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 5,cn 5,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨cn 6,cn 6,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [],
   [],
   [⟨cn 2,cn 2,⟨10,2,0⟩,⟨10,2,0⟩⟩,⟨cn 4,cn 4,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh22 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) e (f 4 (-1) e e)) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 7 (-1) e (f 0 0 e (f 7 0 e e))),(f 13 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 25 (-1) e e)) (f 17 (-1) e (f 25 (-1) e e))) (f 28 (-1) e (f 21 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 8 0 e e))),(f 29 (-2) e (f 6 (-1) e (f 25 (-1) e e)))],
   [(f 52 (-1) e (f 0 0 e (f 48 0 e e))),(f 56 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) e (f 16 (-1) e e)) (f 8 (-1) e (f 16 (-1) e e))) (f 60 (-1) e (f 57 (-1) e (f 4 0 e e)))) (f 1 0 (f 2 0 (f 3 0 e e) e) (f 52 0 e e))),(f 20 (-2) e (f 6 (-1) e (f 16 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh22 : ph22.Universal :=
  (ph22.done gh22 (by decide +kernel))

def ph23 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,⟨6,1,0⟩,cn 10,⟨6,1,0⟩,
   [⟨cn 3,cn 6,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨cn 7,cn 7,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨cn 8,cn 9,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨6,1,0⟩,⟨6,1,0⟩⟩,⟨cn 3,cn 3,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨cn 4,cn 4,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨cn 5,cn 6,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 7,cn 7,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨cn 8,cn 9,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [⟨cn 5,cn 5,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 3,cn 3,⟨10,2,0⟩,⟨10,2,0⟩⟩,⟨cn 5,cn 6,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 2,cn 2,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh23 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 24 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh23 : ph23.Universal :=
  (ph23.done gh23 (by decide +kernel))

def ph24 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨6,1,0⟩,⟨13,3,0⟩,⟨6,1,0⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨6,1,0⟩,⟨9,2,0⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,⟨6,1,0⟩,⟨10,2,0⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨10,2,0⟩,⟨11,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨11,2,0⟩,⟨11,2,0⟩⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨cn 1,⟨2,1,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨10,2,0⟩,⟨10,2,0⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩],
   [⟨⟨3,1,0⟩,⟨3,1,0⟩,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh24 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e)) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 2 0 (f 3 0 (f 8 0 e (f 4 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 16 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 32 (-2) e (f 6 (-1) e (f 28 (-1) e e))) (f 28 (-1) e e)) (f 20 (-1) e (f 18 (-1) e (f 4 0 (f 28 (-1) e e) e)))) (f 31 (-1) e (f 7 0 e (f 4 0 e e)))) (f 9 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 10 0 e e)) e)),(f 36 (-2) e (f 6 (-1) e (f 28 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 50 0 e e))),(f 58 (-1) (f 3 (-1) (f 4 (-1) (f 5 (-1) (f 22 (-2) e (f 6 (-1) e (f 18 (-1) e e))) (f 18 (-1) e e)) (f 10 (-1) e (f 63 (-1) e (f 4 0 (f 18 (-1) e e) e)))) (f 62 (-1) e (f 59 (-1) e (f 4 0 e e)))) (f 8 0 (f 1 0 (f 2 0 (f 3 0 e e) e) (f 54 0 e e)) (f 54 0 e e))),(f 26 (-2) e (f 6 (-1) e (f 18 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh24 : ph24.Universal :=
  (ph24.done gh24 (by decide +kernel))

def ph31 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,⟨7,1,0⟩,cn 4,⟨8,1,0⟩,
   [⟨cn 1,cn 2,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨cn 3,cn 3,⟨12,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 1,cn 1,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 2,cn 2,⟨8,1,0⟩,⟨11,2,0⟩⟩,⟨cn 3,cn 3,⟨12,2,0⟩,⟨13,2,0⟩⟩],
   [],
   [],
   [⟨cn 1,cn 1,⟨11,2,0⟩,⟨11,2,0⟩⟩,⟨cn 2,cn 2,⟨7,1,0⟩,⟨7,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh31 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 5 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 9 (-1) e (f 11 (-1) e (f 2 0 e e)))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 26 (-1) e (f 5 (-1) e (f 2 0 e e)))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh31 : ph31.Universal :=
  (ph31.done gh31 (by decide +kernel))

def ph32 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,⟨7,1,0⟩,cn 7,⟨8,1,0⟩,
   [⟨cn 2,cn 4,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨cn 5,cn 5,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨cn 6,cn 6,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 3,cn 3,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨cn 4,cn 4,⟨9,1,0⟩,⟨11,2,0⟩⟩,⟨cn 5,cn 5,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨cn 6,cn 6,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 4,cn 4,⟨8,1,0⟩,⟨8,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨7,1,0⟩,⟨7,1,0⟩⟩],
   [⟨cn 2,cn 2,⟨11,2,0⟩,⟨11,2,0⟩⟩,⟨cn 4,cn 4,⟨7,1,0⟩,⟨8,1,0⟩⟩],
   []⟩

def gh32 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 22 (-2) e (f 4 (-1) e (f 22 (-1) e e))) (f 18 (-1) e (f 22 (-1) e e))) (f 25 (-1) e (f 10 (-1) e (f 6 0 e (f 3 0 e e))))) (f 14 (-1) e (f 2 0 e e))) (f 14 (-1) e (f 9 0 (f 1 0 e e) e))),(f 26 (-2) e (f 5 (-1) e (f 22 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) e (f 13 (-1) e e))) (f 9 (-1) e (f 13 (-1) e e))) (f 53 (-1) e (f 50 (-1) e (f 3 0 e e)))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh32 : ph32.Universal :=
  (ph32.done gh32 (by decide +kernel))

def ph33 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,⟨7,1,0⟩,cn 10,⟨8,1,0⟩,
   [⟨cn 3,cn 6,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨cn 7,cn 7,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨cn 8,cn 9,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 3,cn 3,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨cn 4,cn 4,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨cn 5,cn 6,⟨9,1,0⟩,⟨11,2,0⟩⟩,⟨cn 7,cn 7,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨cn 8,cn 9,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 5,cn 5,⟨8,1,0⟩,⟨8,1,0⟩⟩],
   [⟨cn 1,cn 2,⟨7,1,0⟩,⟨7,1,0⟩⟩],
   [⟨cn 3,cn 3,⟨11,2,0⟩,⟨11,2,0⟩⟩,⟨cn 5,cn 6,⟨7,1,0⟩,⟨8,1,0⟩⟩],
   []⟩

def gh33 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 23 (-2) e (f 4 (-1) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e (f 3 0 (f 23 (-1) e e) e)))) (f 26 (-1) e (f 10 (-1) e (f 6 0 e (f 3 0 e e))))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 9 0 (f 1 0 e e) e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 13 (-1) e e))) (f 9 (-1) e (f 54 (-1) e (f 3 0 (f 13 (-1) e e) e)))) (f 53 (-1) e (f 50 (-1) e (f 3 0 e e)))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh33 : ph33.Universal :=
  (ph33.done gh33 (by decide +kernel))

def ph34 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨7,1,0⟩,⟨13,3,0⟩,⟨8,1,0⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨7,1,0⟩,⟨10,2,0⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,⟨7,1,0⟩,⟨11,2,0⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨9,1,0⟩,⟨11,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨12,2,0⟩,⟨13,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨13,2,0⟩,⟨13,2,0⟩⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨8,1,0⟩,⟨8,1,0⟩⟩],
   [⟨cn 1,⟨3,1,0⟩,⟨7,1,0⟩,⟨7,1,0⟩⟩],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨11,2,0⟩,⟨11,2,0⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨7,1,0⟩,⟨8,1,0⟩⟩],
   []⟩

def gh34 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e)],
   [(f 8 (-1) e (f 0 0 e (f 8 0 e e))),(f 8 (-1) (f 9 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 23 (-2) e (f 4 (-1) (f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 23 (-1) e e))) (f 19 (-1) e (f 17 (-1) e (f 3 0 (f 23 (-1) e e) e)))) (f 26 (-1) e (f 10 (-1) e (f 6 0 e (f 3 0 e e))))) (f 15 (-1) e (f 2 0 e e))) (f 16 (-1) e (f 1 0 e e))) (f 15 (-1) e (f 9 0 e e))),(f 31 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 45 (-1) e (f 0 0 e (f 41 0 e e))),(f 45 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 13 (-2) e (f 4 (-1) (f 17 (-2) e (f 5 (-1) e (f 13 (-1) e e))) (f 13 (-1) e e))) (f 9 (-1) e (f 54 (-1) e (f 3 0 (f 13 (-1) e e) e)))) (f 53 (-1) e (f 50 (-1) e (f 3 0 e e)))) (f 49 (-1) e (f 2 0 e e))) (f 49 (-1) e (f 7 0 (f 1 0 e e) (f 45 0 e e)))),(f 21 (-2) e (f 5 (-1) e (f 13 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh34 : ph34.Universal :=
  (ph34.done gh34 (by decide +kernel))

def ph41 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 1,⟨8,1,0⟩,cn 4,⟨10,1,0⟩,
   [⟨cn 1,cn 2,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨cn 3,cn 3,⟨14,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨6,1,0⟩⟩,⟨cn 1,cn 1,⟨8,1,0⟩,⟨11,2,0⟩⟩,⟨cn 2,cn 2,⟨9,1,0⟩,⟨12,2,0⟩⟩,⟨cn 3,cn 3,⟨14,2,0⟩,⟨15,2,0⟩⟩],
   [],
   [],
   [⟨cn 1,cn 1,⟨12,2,0⟩,⟨12,2,0⟩⟩,⟨cn 2,cn 2,⟨8,1,0⟩,⟨8,1,0⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,0⟩,⟨6,1,0⟩⟩]⟩

def gh41 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 5 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 9 (-1) e (f 11 (-1) e (f 2 0 e e)))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 26 (-1) e (f 5 (-1) e (f 2 0 e e)))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh41 : ph41.Universal :=
  (ph41.done gh41 (by decide +kernel))

def ph42 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 2,⟨8,1,0⟩,cn 7,⟨10,1,0⟩,
   [⟨cn 2,cn 4,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨cn 5,cn 5,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨cn 6,cn 6,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 2,cn 2,⟨8,1,0⟩,⟨11,2,0⟩⟩,⟨cn 3,cn 3,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨cn 4,cn 4,⟨11,1,0⟩,⟨12,2,0⟩⟩,⟨cn 5,cn 5,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨cn 6,cn 6,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 4,cn 4,⟨8,1,0⟩,⟨8,1,0⟩⟩,⟨cn 4,cn 4,⟨10,1,0⟩,⟨10,1,0⟩⟩],
   [⟨cn 1,cn 1,⟨8,1,0⟩,⟨8,1,0⟩⟩],
   [⟨cn 2,cn 2,⟨12,2,0⟩,⟨12,2,0⟩⟩,⟨cn 4,cn 4,⟨8,1,0⟩,⟨10,1,0⟩⟩],
   []⟩

def gh42 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 7 0 e (f 3 0 e e)) e) (f 6 0 e e)),(f 4 0 e e),(f 5 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) (f 7 (-1) (f 23 (-2) e (f 4 (-1) e (f 23 (-1) e e))) (f 3 (-1) e (f 19 (-1) e (f 23 (-1) e e)))) (f 26 (-1) e (f 6 0 e (f 11 (-1) e (f 7 0 e (f 3 0 e e)))))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 10 0 (f 1 0 e e) e))),(f 27 (-2) e (f 5 (-1) e (f 23 (-1) e e)))],
   [(f 46 (-1) e (f 0 0 e (f 42 0 e e))),(f 46 (-1) (f 1 (-1) (f 2 (-1) (f 51 (-2) (f 14 (-2) e (f 4 (-1) e (f 14 (-1) e e))) (f 3 (-1) e (f 10 (-1) e (f 14 (-1) e e)))) (f 54 (-1) e (f 51 (-1) e (f 3 0 e e)))) (f 50 (-1) e (f 2 0 e e))) (f 50 (-1) e (f 8 0 (f 1 0 e e) (f 46 0 e e)))),(f 18 (-2) e (f 5 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh42 : ph42.Universal :=
  (ph42.done gh42 (by decide +kernel))

def ph43 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,cn 3,⟨8,1,0⟩,cn 10,⟨10,1,0⟩,
   [⟨cn 3,cn 6,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨cn 7,cn 7,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨cn 8,cn 9,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨cn 3,cn 3,⟨8,1,0⟩,⟨11,2,0⟩⟩,⟨cn 4,cn 4,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨cn 5,cn 6,⟨11,1,0⟩,⟨12,2,0⟩⟩,⟨cn 6,cn 6,⟨8,1,0⟩,⟨8,1,0⟩⟩,⟨cn 7,cn 7,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨cn 8,cn 9,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 5,cn 5,⟨8,1,0⟩,⟨8,1,0⟩⟩,⟨cn 5,cn 5,⟨10,1,0⟩,⟨10,1,0⟩⟩],
   [],
   [⟨cn 3,cn 3,⟨12,2,0⟩,⟨12,2,0⟩⟩,⟨cn 5,cn 5,⟨8,1,0⟩,⟨10,1,0⟩⟩,⟨cn 6,cn 6,⟨9,1,0⟩,⟨10,1,0⟩⟩],
   []⟩

def gh43 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 8 0 (f 4 0 e (f 9 0 e (f 3 0 e e))) (f 3 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) (f 8 (-1) (f 18 (-2) (f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e))) (f 3 (-1) (f 24 (-2) e (f 5 (-1) e (f 24 (-1) e e))) (f 20 (-1) e (f 24 (-1) e e)))) (f 3 (-1) e (f 20 (-1) e (f 4 0 e (f 18 (-1) e (f 3 0 e e)))))) (f 27 (-1) e (f 7 0 e (f 11 (-1) e (f 8 0 e (f 3 0 e e)))))) (f 16 (-1) e (f 2 0 e e))) (f 16 (-1) e (f 10 0 (f 1 0 e e) e))),(f 32 (-2) e (f 6 (-1) e (f 24 (-1) e e)))],
   [(f 50 (-1) e (f 0 0 e (f 46 0 e e))),(f 50 (-1) (f 1 (-1) (f 2 (-1) (f 59 (-2) (f 63 (-2) (f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e))) (f 3 (-1) (f 14 (-2) e (f 5 (-1) e (f 14 (-1) e e))) (f 10 (-1) e (f 14 (-1) e e)))) (f 3 (-1) e (f 62 (-1) e (f 4 0 e (f 63 (-1) e (f 3 0 e e)))))) (f 62 (-1) e (f 59 (-1) e (f 3 0 e e)))) (f 58 (-1) e (f 2 0 e e))) (f 58 (-1) e (f 54 0 (f 1 0 e e) e))),(f 22 (-2) e (f 6 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh43 : ph43.Universal :=
  (ph43.done gh43 (by decide +kernel))

def ph44 : Pattern :=
  ⟨⟨10,2,0⟩,⟨5,1,0⟩,⟨4,1,0⟩,⟨8,1,0⟩,⟨13,3,0⟩,⟨10,1,0⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,0⟩,⟨5,1,0⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨8,1,0⟩,⟨11,2,0⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,⟨8,1,0⟩,⟨12,2,0⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨11,1,0⟩,⟨12,2,0⟩⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,⟨8,1,0⟩,⟨8,1,0⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨14,2,0⟩,⟨15,2,0⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨15,2,0⟩,⟨15,2,0⟩⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨8,1,0⟩,⟨8,1,0⟩⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨10,1,0⟩,⟨10,1,0⟩⟩],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨12,2,0⟩,⟨12,2,0⟩⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨8,1,0⟩,⟨10,1,0⟩⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,⟨9,1,0⟩,⟨10,1,0⟩⟩],
   []⟩

def gh44 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 8 0 (f 4 0 e (f 9 0 e (f 3 0 e e))) (f 3 0 e e)) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 9 (-1) (f 10 (-1) (f 1 (-1) (f 2 (-1) (f 8 (-1) (f 18 (-2) (f 28 (-2) e (f 6 (-1) e (f 24 (-1) e e))) (f 3 (-1) (f 24 (-2) e (f 5 (-1) e (f 24 (-1) e e))) (f 20 (-1) e (f 4 0 (f 24 (-1) e e) (f 18 (-1) e (f 3 0 e e)))))) (f 3 (-1) e (f 20 (-1) e (f 4 0 e (f 18 (-1) e (f 3 0 e e)))))) (f 27 (-1) e (f 7 0 e (f 11 (-1) e (f 8 0 e (f 3 0 e e)))))) (f 16 (-1) e (f 2 0 e e))) (f 17 (-1) e (f 1 0 e e))) (f 16 (-1) e (f 10 0 e e))),(f 32 (-2) e (f 6 (-1) e (f 24 (-1) e e)))],
   [(f 50 (-1) e (f 0 0 e (f 46 0 e e))),(f 50 (-1) (f 1 (-1) (f 2 (-1) (f 59 (-2) (f 63 (-2) (f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e))) (f 3 (-1) (f 14 (-2) e (f 5 (-1) e (f 14 (-1) e e))) (f 10 (-1) e (f 4 0 (f 14 (-1) e e) (f 63 (-1) e (f 3 0 e e)))))) (f 3 (-1) e (f 62 (-1) e (f 4 0 e (f 63 (-1) e (f 3 0 e e)))))) (f 62 (-1) e (f 59 (-1) e (f 3 0 e e)))) (f 58 (-1) e (f 2 0 e e))) (f 58 (-1) e (f 54 0 (f 1 0 e e) e))),(f 22 (-2) e (f 6 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uh44 : ph44.Universal :=
  (ph44.done gh44 (by decide +kernel))

def plast1 : Pattern :=
  ⟨⟨10,2,2⟩,⟨5,1,1⟩,cn 1,⟨9,2,1⟩,cn 4,⟨12,3,1⟩,
   [⟨cn 1,cn 2,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨cn 3,cn 3,⟨16,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨6,1,1⟩⟩,⟨cn 1,cn 1,⟨9,2,1⟩,⟨12,3,2⟩⟩,⟨cn 2,cn 2,⟨10,2,1⟩,⟨13,3,2⟩⟩,⟨cn 3,cn 3,⟨16,4,2⟩,⟨17,4,2⟩⟩],
   [],
   [],
   [⟨cn 1,cn 1,⟨13,3,2⟩,⟨13,3,2⟩⟩,⟨cn 2,cn 2,⟨9,2,1⟩,⟨9,2,1⟩⟩],
   [⟨cn 0,cn 0,⟨6,1,1⟩,⟨6,1,1⟩⟩]⟩

def glast1 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) e (f 6 (-1) e (f 1 0 (f 4 (-1) e e) e))),(f 4 (-2) e (f 2 (-1) e (f 3 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 5 0 e (f 2 0 e e)) (f 4 0 e e)),(f 3 0 e e)],
   [(f 0 0 e (f 3 0 e e)),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e)],
   [(f 4 (-1) e (f 0 0 e (f 5 0 e e))),(f 5 (-1) (f 1 (-1) (f 2 (-1) e (f 11 (-1) e (f 14 (-1) e e))) (f 9 (-1) e (f 11 (-1) e (f 2 0 e e)))) (f 9 (-1) e (f 1 0 e e))),(f 14 (-2) e (f 3 (-1) e (f 14 (-1) e e)))],
   [(f 23 (-1) e (f 0 0 e (f 23 0 e e))),(f 23 (-1) (f 1 (-1) (f 2 (-1) e (f 5 (-1) e (f 8 (-1) e e))) (f 26 (-1) e (f 5 (-1) e (f 2 0 e e)))) (f 26 (-1) e (f 1 0 e e))),(f 8 (-2) e (f 3 (-1) e (f 8 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ulast1 : plast1.Universal :=
  (plast1.done glast1 (by decide +kernel))

def plast2 : Pattern :=
  ⟨⟨10,2,2⟩,⟨5,1,1⟩,cn 2,⟨9,2,1⟩,cn 7,⟨12,3,1⟩,
   [⟨cn 2,cn 4,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨cn 5,cn 5,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨cn 6,cn 6,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨5,1,1⟩⟩,⟨cn 2,cn 2,⟨9,2,1⟩,⟨12,3,2⟩⟩,⟨cn 3,cn 3,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨cn 4,cn 4,⟨9,2,1⟩,⟨9,3,1⟩⟩,⟨cn 4,cn 4,⟨13,3,1⟩,⟨13,3,2⟩⟩,⟨cn 5,cn 5,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨cn 6,cn 6,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 4,cn 4,⟨10,3,1⟩,⟨10,3,1⟩⟩,⟨cn 4,cn 4,⟨12,3,1⟩,⟨12,3,1⟩⟩],
   [],
   [⟨cn 2,cn 2,⟨13,3,2⟩,⟨13,3,2⟩⟩,⟨cn 4,cn 4,⟨10,3,1⟩,⟨12,3,1⟩⟩],
   []⟩

def glast2 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) e (f 4 (-1) e e))) (f 7 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 3 0 e (f 8 0 e (f 4 0 e e))) e) (f 7 0 e e)),(f 5 0 e e),(f 6 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 9 (-1) e (f 0 0 e (f 9 0 e e))),(f 10 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 23 (-2) e (f 5 (-1) e (f 23 (-1) e e))) (f 7 (-1) e (f 11 (-2) e (f 8 (-1) e (f 4 (-1) e (f 19 (-1) e (f 23 (-1) e e))))))) (f 26 (-1) e (f 3 0 e (f 7 0 e (f 11 (-1) e (f 8 0 e (f 4 0 e e))))))) (f 15 (-1) e (f 2 0 e e))) (f 15 (-1) e (f 10 0 (f 1 0 e e) e))),(f 27 (-2) e (f 6 (-1) e (f 23 (-1) e e)))],
   [(f 54 (-1) e (f 0 0 e (f 46 0 e e))),(f 54 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 14 (-2) e (f 5 (-1) e (f 14 (-1) e e))) (f 59 (-2) e (f 4 (-1) e (f 10 (-1) e (f 14 (-1) e e))))) (f 62 (-1) e (f 3 0 e (f 59 (-1) e (f 4 0 e e))))) (f 58 (-1) e (f 2 0 e e))) (f 58 (-1) e (f 50 0 (f 1 0 e e) e))),(f 18 (-2) e (f 6 (-1) e (f 14 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ulast2 : plast2.Universal :=
  (plast2.done glast2 (by decide +kernel))

def plast3 : Pattern :=
  ⟨⟨10,2,2⟩,⟨5,1,1⟩,cn 3,⟨9,2,1⟩,cn 10,⟨12,3,1⟩,
   [⟨cn 3,cn 6,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨cn 7,cn 7,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨cn 8,cn 9,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨5,1,1⟩⟩,⟨cn 3,cn 3,⟨9,2,1⟩,⟨12,3,2⟩⟩,⟨cn 4,cn 4,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨cn 5,cn 5,⟨9,2,1⟩,⟨9,3,1⟩⟩,⟨cn 5,cn 6,⟨13,3,1⟩,⟨13,3,2⟩⟩,⟨cn 6,cn 6,⟨9,2,1⟩,⟨10,3,1⟩⟩,⟨cn 7,cn 7,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨cn 8,cn 9,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 5,cn 5,⟨10,3,1⟩,⟨10,3,1⟩⟩,⟨cn 5,cn 5,⟨12,3,1⟩,⟨12,3,1⟩⟩],
   [],
   [⟨cn 3,cn 3,⟨13,3,2⟩,⟨13,3,2⟩⟩,⟨cn 5,cn 5,⟨10,3,1⟩,⟨12,3,1⟩⟩,⟨cn 6,cn 6,⟨11,3,1⟩,⟨12,3,1⟩⟩],
   []⟩

def glast3 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 3 0 (f 5 0 e (f 10 0 e (f 4 0 e e))) (f 9 0 e (f 4 0 e e))) e) (f 8 0 e e)),(f 6 0 e e),(f 7 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 10 (-1) e (f 0 0 e (f 10 0 e e))),(f 11 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 5 (-1) (f 25 (-2) e (f 6 (-1) (f 29 (-2) e (f 7 (-1) e (f 25 (-1) e e))) (f 25 (-1) e e))) (f 19 (-2) e (f 4 (-1) e (f 21 (-1) e (f 25 (-1) e e))))) (f 8 (-1) e (f 12 (-2) e (f 9 (-1) e (f 4 (-1) e (f 21 (-1) e (f 5 0 e (f 19 (-1) e (f 4 0 e e))))))))) (f 28 (-1) e (f 3 0 e (f 8 0 e (f 12 (-1) e (f 9 0 e (f 4 0 e e))))))) (f 17 (-1) e (f 2 0 e e))) (f 17 (-1) e (f 11 0 (f 1 0 e e) e))),(f 29 (-2) e (f 7 (-1) e (f 25 (-1) e e)))],
   [(f 59 (-1) e (f 0 0 e (f 51 0 e e))),(f 59 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 5 (-1) (f 15 (-2) e (f 6 (-1) (f 19 (-2) e (f 7 (-1) e (f 15 (-1) e e))) (f 15 (-1) e e))) (f 72 (-2) e (f 4 (-1) e (f 11 (-1) e (f 15 (-1) e e))))) (f 68 (-2) e (f 4 (-1) e (f 71 (-1) e (f 5 0 e (f 72 (-1) e (f 4 0 e e))))))) (f 71 (-1) e (f 3 0 e (f 68 (-1) e (f 4 0 e e))))) (f 67 (-1) e (f 2 0 e e))) (f 67 (-1) e (f 63 0 (f 1 0 e e) e))),(f 19 (-2) e (f 7 (-1) e (f 15 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ulast3 : plast3.Universal :=
  (plast3.done glast3 (by decide +kernel))

def plast4 : Pattern :=
  ⟨⟨10,2,2⟩,⟨5,1,1⟩,⟨4,1,0⟩,⟨9,2,1⟩,⟨13,3,0⟩,⟨12,3,1⟩,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨cn 0,cn 0,⟨5,1,1⟩,⟨5,1,1⟩⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨9,2,1⟩,⟨12,3,2⟩⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,⟨9,2,1⟩,⟨13,3,2⟩⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨9,2,1⟩,⟨9,3,1⟩⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,⟨13,3,1⟩,⟨13,3,2⟩⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,⟨9,2,1⟩,⟨10,3,1⟩⟩,⟨⟨9,2,0⟩,⟨9,2,0⟩,⟨16,4,2⟩,⟨17,4,2⟩⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,⟨17,4,2⟩,⟨17,4,2⟩⟩],
   [⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨10,3,1⟩,⟨10,3,1⟩⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨12,3,1⟩,⟨12,3,1⟩⟩],
   [],
   [⟨⟨4,1,0⟩,⟨4,1,0⟩,⟨13,3,2⟩,⟨13,3,2⟩⟩,⟨⟨6,1,0⟩,⟨6,1,0⟩,⟨10,3,1⟩,⟨12,3,1⟩⟩,⟨⟨7,1,0⟩,⟨8,2,0⟩,⟨11,3,1⟩,⟨12,3,1⟩⟩],
   []⟩

def glast4 : Guide :=
  ⟨[(f 1 0 e e),(f 1 (-1) (f 5 (-2) e (f 2 (-1) (f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e))) (f 4 (-1) e e))) (f 8 (-1) e (f 1 0 (f 5 (-1) e e) e))),(f 4 (-2) e (f 3 (-1) e (f 4 (-1) e e)))],
   [(f 0 0 e e),(f 1 0 (f 2 0 (f 3 0 (f 5 0 e (f 10 0 e (f 4 0 e e))) (f 9 0 e (f 4 0 e e))) e) (f 8 0 e e)),(f 6 0 e e),(f 7 0 e e)],
   [(f 0 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e),(f 1 0 e e),(f 1 0 e e)],
   [(f 10 (-1) e (f 0 0 e (f 10 0 e e))),(f 11 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 5 (-1) (f 25 (-2) e (f 6 (-1) (f 29 (-2) e (f 7 (-1) e (f 25 (-1) e e))) (f 25 (-1) e e))) (f 19 (-2) e (f 4 (-1) e (f 21 (-1) e (f 5 0 (f 25 (-1) e e) (f 19 (-1) e (f 4 0 e e))))))) (f 8 (-1) e (f 12 (-2) e (f 9 (-1) e (f 4 (-1) e (f 21 (-1) e (f 5 0 e (f 19 (-1) e (f 4 0 e e))))))))) (f 28 (-1) e (f 3 0 e (f 8 0 e (f 12 (-1) e (f 9 0 e (f 4 0 e e))))))) (f 17 (-1) e (f 2 0 e e))) (f 17 (-1) e (f 11 0 (f 1 0 e e) e))),(f 29 (-2) e (f 7 (-1) e (f 25 (-1) e e)))],
   [(f 59 (-1) e (f 0 0 e (f 51 0 e e))),(f 59 (-1) (f 1 (-1) (f 2 (-1) (f 3 (-1) (f 5 (-1) (f 15 (-2) e (f 6 (-1) (f 19 (-2) e (f 7 (-1) e (f 15 (-1) e e))) (f 15 (-1) e e))) (f 72 (-2) e (f 4 (-1) e (f 11 (-1) e (f 5 0 (f 15 (-1) e e) (f 72 (-1) e (f 4 0 e e))))))) (f 68 (-2) e (f 4 (-1) e (f 71 (-1) e (f 5 0 e (f 72 (-1) e (f 4 0 e e))))))) (f 71 (-1) e (f 3 0 e (f 68 (-1) e (f 4 0 e e))))) (f 67 (-1) e (f 2 0 e e))) (f 67 (-1) e (f 63 0 (f 1 0 e e) e))),(f 19 (-2) e (f 7 (-1) e (f 15 (-1) e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ulast4 : plast4.Universal :=
  (plast4.done glast4 (by decide +kernel))

def pw10 : Pattern :=
  ⟨cn 2,cn 1,⟨4,1,0⟩,cn 0,⟨17,4,0⟩,cn 1,
   [⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨9,2,0⟩,⟨12,3,0⟩,cn 1,cn 1⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 0,cn 0⟩],
   [⟨cn 0,cn 1,cn 1,cn 1⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 1,cn 1⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 0,cn 0⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 1,cn 1⟩,⟨⟨4,1,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨9,2,0⟩,⟨12,3,0⟩,cn 1,cn 1⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 0,cn 0⟩],
   [⟨cn 0,cn 1,cn 1,cn 1⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨10,2,0⟩,⟨12,3,0⟩,cn 1,cn 1⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 0,cn 0⟩]⟩

def gw10 : Guide :=
  ⟨[(f 1 0 e (f 7 0 e e)),(f 1 0 (f 4 0 (f 3 0 e (f 9 0 e e)) (f 2 0 (f 10 0 e e) e)) (f 7 0 e e)),(f 3 0 e e)],
   [(f 0 0 e e),(f 5 0 e e),(f 6 0 e e),(f 3 0 e e)],
   [(f 4 0 e e),(f 1 0 e e),(f 2 0 e e),(f 3 0 e e)],
   [(f 10 0 e (f 0 0 e e)),(f 10 0 (f 1 0 (f 18 0 (f 3 0 e (f 16 0 e e)) (f 14 0 (f 2 0 (f 19 0 e e) e) e)) (f 11 1 e e)) (f 0 0 (f 5 0 e e) e)),(f 3 0 e e)],
   [(f 32 0 e (f 0 0 e e)),(f 29 0 (f 1 0 (f 9 0 (f 3 0 e (f 7 0 e e)) (f 5 0 (f 2 0 (f 10 0 e e) e) e)) (f 5 0 e e)) (f 0 0 (f 30 0 e e) e)),(f 3 0 e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw10 : pw10.Universal :=
  (pw10.done gw10 (by decide +kernel))

def pw20 : Pattern :=
  ⟨cn 4,cn 2,⟨4,1,0⟩,cn 0,⟨33,9,0⟩,cn 3,
   [⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 1⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩,⟨⟨14,4,0⟩,⟨15,4,0⟩,cn 2,cn 2⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 1,cn 2⟩,⟨⟨18,4,0⟩,⟨19,5,0⟩,cn 1,cn 1⟩,⟨⟨20,5,0⟩,⟨23,6,0⟩,cn 0,cn 0⟩,⟨⟨25,6,0⟩,⟨26,7,0⟩,cn 3,cn 3⟩,⟨⟨27,7,0⟩,⟨27,7,0⟩,cn 2,cn 3⟩,⟨⟨28,7,0⟩,⟨30,8,0⟩,cn 2,cn 2⟩,⟨⟨31,8,0⟩,⟨33,9,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨cn 2,⟨4,1,0⟩,cn 1,cn 1⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 0,cn 1⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩,⟨⟨13,3,0⟩,⟨15,4,0⟩,cn 2,cn 2⟩,⟨⟨16,4,0⟩,⟨16,4,0⟩,cn 1,cn 2⟩,⟨⟨17,4,0⟩,⟨19,5,0⟩,cn 1,cn 1⟩,⟨⟨20,5,0⟩,⟨23,6,0⟩,cn 0,cn 0⟩,⟨⟨24,6,0⟩,⟨26,7,0⟩,cn 3,cn 3⟩,⟨⟨27,7,0⟩,⟨27,7,0⟩,cn 2,cn 3⟩,⟨⟨28,7,0⟩,⟨30,8,0⟩,cn 2,cn 2⟩,⟨⟨31,8,0⟩,⟨33,9,0⟩,cn 1,cn 1⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 1⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩,⟨⟨14,4,0⟩,⟨15,4,0⟩,cn 2,cn 2⟩,⟨⟨16,4,0⟩,⟨17,4,0⟩,cn 1,cn 2⟩,⟨⟨18,4,0⟩,⟨19,5,0⟩,cn 1,cn 1⟩,⟨⟨20,5,0⟩,⟨23,6,0⟩,cn 0,cn 0⟩,⟨⟨25,6,0⟩,⟨26,7,0⟩,cn 3,cn 3⟩,⟨⟨27,7,0⟩,⟨27,7,0⟩,cn 2,cn 3⟩,⟨⟨28,7,0⟩,⟨30,8,0⟩,cn 2,cn 2⟩,⟨⟨31,8,0⟩,⟨33,9,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨cn 2,⟨4,1,0⟩,cn 1,cn 1⟩,⟨⟨5,1,0⟩,⟨5,1,0⟩,cn 0,cn 1⟩,⟨⟨6,1,0⟩,⟨8,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨11,3,0⟩,cn 3,cn 3⟩,⟨⟨13,3,0⟩,⟨15,4,0⟩,cn 2,cn 2⟩,⟨⟨16,4,0⟩,⟨16,4,0⟩,cn 1,cn 2⟩,⟨⟨17,4,0⟩,⟨19,5,0⟩,cn 1,cn 1⟩,⟨⟨20,5,0⟩,⟨23,6,0⟩,cn 0,cn 0⟩,⟨⟨24,6,0⟩,⟨26,7,0⟩,cn 3,cn 3⟩,⟨⟨27,7,0⟩,⟨27,7,0⟩,cn 2,cn 3⟩,⟨⟨28,7,0⟩,⟨30,8,0⟩,cn 2,cn 2⟩,⟨⟨31,8,0⟩,⟨33,9,0⟩,cn 1,cn 1⟩]⟩

def gw20 : Guide :=
  ⟨[(f 1 0 e (f 24 0 e e)),(f 1 0 (f 2 0 (f 12 0 (f 36 (-1) (f 7 0 (f 40 0 (f 41 (-1) e (f 11 0 e (f 42 0 e e))) (f 39 0 (f 9 0 (f 10 0 e (f 57 0 e e)) e) (f 38 0 (f 8 0 e e) e))) (f 38 0 e e)) (f 35 0 (f 5 0 (f 6 0 e (f 14 (-1) e (f 29 0 e e))) (f 28 0 e e)) (f 4 0 e (f 36 0 e e)))) (f 3 0 (f 36 0 e e) e)) (f 13 0 e (f 25 0 e (f 3 0 e e)))) (f 24 0 e e)),(f 42 (-1) e (f 11 0 e (f 42 0 e e)))],
   [(f 0 0 e e),(f 14 0 e e),(f 3 0 e e),(f 4 0 e e),(f 5 0 e e),(f 18 0 e e),(f 7 0 e e),(f 8 0 e e),(f 9 0 e e),(f 10 0 e e),(f 11 0 e e),(f 12 0 e e)],
   [(f 0 0 e e),(f 13 0 e e),(f 1 0 e e),(f 15 0 e e),(f 3 0 e e),(f 17 0 e e),(f 5 0 e e),(f 19 0 e e),(f 7 0 e e),(f 21 0 e e),(f 9 0 e e),(f 10 0 e e),(f 11 0 e e)],
   [(f 43 0 e (f 0 0 e (f 43 1 e e))),(f 44 0 (f 2 0 (f 3 0 (f 116 0 (f 140 (-1) (f 8 0 (f 188 0 (f 200 (-1) e (f 12 0 e (f 212 0 e e))) (f 176 0 (f 10 0 (f 11 0 e (f 146 0 e e)) e) (f 9 0 e e))) (f 164 0 e e)) (f 128 0 (f 6 0 (f 7 0 e (f 152 0 e e)) (f 75 1 e e)) (f 5 0 e (f 75 1 e e)))) (f 4 0 (f 140 0 e e) e)) (f 104 0 e (f 92 0 (f 4 0 e e) e))) (f 45 1 e e)) (f 43 0 (f 1 0 e (f 45 1 e e)) (f 45 1 e e))),(f 212 (-1) e (f 12 0 e (f 114 0 e e)))],
   [(f 290 0 e (f 0 0 e (f 192 1 e e))),(f 302 0 (f 2 0 (f 3 0 (f 38 0 (f 62 (-1) (f 8 0 (f 110 0 (f 122 (-1) e (f 12 0 e (f 134 0 e e))) (f 98 0 (f 10 0 (f 11 0 e (f 68 0 e e)) e) (f 9 0 e e))) (f 86 0 e e)) (f 50 0 (f 6 0 (f 7 0 e (f 74 0 e e)) (f 18 0 e e)) (f 5 0 e (f 40 0 e e)))) (f 4 0 (f 62 0 e e) e)) (f 26 0 e (f 14 0 (f 4 0 e e) e))) (f 14 0 e e)) (f 290 0 (f 1 0 e (f 204 1 e e)) (f 314 1 e e))),(f 134 (-1) e (f 12 0 e (f 36 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw20 : pw20.Universal :=
  (pw20.done gw20 (by decide +kernel))

def pw21 : Pattern :=
  ⟨cn 4,cn 2,⟨2,1,0⟩,cn 1,⟨6,3,0⟩,cn 3,
   [⟨⟨2,1,0⟩,⟨4,2,0⟩,cn 1,cn 2⟩,⟨⟨5,2,0⟩,⟨6,3,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,⟨1,1,0⟩,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨3,2,0⟩,cn 1,cn 2⟩,⟨⟨4,2,0⟩,⟨6,3,0⟩,cn 1,cn 1⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨4,2,0⟩,cn 1,cn 2⟩,⟨⟨5,2,0⟩,⟨6,3,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,⟨1,1,0⟩,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨3,2,0⟩,cn 1,cn 2⟩,⟨⟨4,2,0⟩,⟨6,3,0⟩,cn 1,cn 1⟩]⟩

def gw21 : Guide :=
  ⟨[(f 1 0 e (f 6 0 e e)),(f 6 (-1) (f 3 (-1) e (f 2 0 e (f 3 0 e e))) (f 1 0 (f 2 0 e (f 3 0 e e)) (f 6 0 e e))),(f 3 (-1) e (f 2 0 e (f 3 0 e e)))],
   [(f 0 0 e e),(f 4 0 e e),(f 2 0 e e)],
   [(f 3 0 e e),(f 1 0 e e),(f 5 0 e e)],
   [(f 3 0 e (f 0 0 e (f 3 1 e e))),(f 8 0 (f 13 (-1) e (f 2 0 e (f 13 0 e e))) (f 3 0 (f 1 0 (f 2 0 e (f 13 0 e e)) (f 8 1 e e)) (f 0 0 e (f 8 1 e e)))),(f 13 (-1) e (f 2 0 e (f 13 0 e e)))],
   [(f 16 0 e (f 0 0 e (f 16 1 e e))),(f 19 0 (f 7 (-1) e (f 2 0 e (f 7 0 e e))) (f 16 0 (f 1 0 (f 2 0 e (f 7 0 e e)) (f 4 0 e e)) (f 0 0 e (f 17 1 e e)))),(f 7 (-1) e (f 2 0 e (f 7 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw21 : pw21.Universal :=
  (pw21.done gw21 (by decide +kernel))

def pw22 : Pattern :=
  ⟨cn 4,cn 2,⟨2,1,0⟩,cn 2,⟨8,3,0⟩,cn 1,
   [⟨⟨2,1,0⟩,⟨5,2,0⟩,cn 2,cn 3⟩,⟨⟨6,2,0⟩,⟨7,3,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,⟨1,1,0⟩,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨4,2,0⟩,cn 2,cn 3⟩,⟨⟨5,2,0⟩,⟨7,3,0⟩,cn 3,cn 3⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨5,2,0⟩,cn 2,cn 3⟩,⟨⟨6,2,0⟩,⟨7,3,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,⟨1,1,0⟩,cn 2,cn 2⟩,⟨⟨2,1,0⟩,⟨4,2,0⟩,cn 2,cn 3⟩,⟨⟨5,2,0⟩,⟨7,3,0⟩,cn 3,cn 3⟩]⟩

def gw22 : Guide :=
  ⟨[(f 1 0 e e),(f 6 (-1) (f 3 (-1) e (f 2 0 e e)) (f 1 0 (f 3 (-1) e (f 2 0 e e)) e)),(f 3 (-1) e e)],
   [(f 0 0 e e),(f 4 0 e e),(f 2 0 e e)],
   [(f 3 0 e e),(f 1 0 e e),(f 5 0 e e)],
   [(f 3 (-1) e (f 0 0 e (f 3 0 e e))),(f 8 (-1) (f 13 (-1) e (f 2 0 e e)) (f 0 0 (f 1 0 (f 13 (-1) e (f 2 0 e e)) e) (f 3 0 e e))),(f 13 (-1) e e)],
   [(f 19 (-1) e (f 0 0 e (f 16 0 e e))),(f 19 (-1) (f 7 (-1) e (f 2 0 e e)) (f 0 0 (f 1 0 (f 7 (-1) e (f 2 0 e e)) e) (f 16 0 e e))),(f 7 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw22 : pw22.Universal :=
  (pw22.done gw22 (by decide +kernel))

def pw23 : Pattern :=
  ⟨cn 4,cn 2,⟨3,1,0⟩,cn 3,⟨32,9,0⟩,cn 1,
   [⟨⟨3,1,0⟩,⟨6,2,0⟩,cn 3,cn 3⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 1⟩,⟨⟨9,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩,⟨⟨13,4,0⟩,⟨14,4,0⟩,cn 2,cn 2⟩,⟨⟨15,4,0⟩,⟨16,4,0⟩,cn 2,cn 3⟩,⟨⟨17,4,0⟩,⟨18,5,0⟩,cn 3,cn 3⟩,⟨⟨19,5,0⟩,⟨22,6,0⟩,cn 0,cn 0⟩,⟨⟨24,6,0⟩,⟨25,7,0⟩,cn 1,cn 1⟩,⟨⟨26,7,0⟩,⟨26,7,0⟩,cn 1,cn 2⟩,⟨⟨27,7,0⟩,⟨28,8,0⟩,cn 2,cn 2⟩,⟨⟨29,8,0⟩,⟨29,8,0⟩,cn 2,cn 3⟩,⟨⟨30,8,0⟩,⟨31,9,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨cn 1,⟨4,1,0⟩,cn 3,cn 3⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 1⟩,⟨⟨9,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩,⟨⟨12,3,0⟩,⟨14,4,0⟩,cn 2,cn 2⟩,⟨⟨15,4,0⟩,⟨15,4,0⟩,cn 2,cn 3⟩,⟨⟨16,4,0⟩,⟨18,5,0⟩,cn 3,cn 3⟩,⟨⟨19,5,0⟩,⟨22,6,0⟩,cn 0,cn 0⟩,⟨⟨23,6,0⟩,⟨25,7,0⟩,cn 1,cn 1⟩,⟨⟨26,7,0⟩,⟨26,7,0⟩,cn 1,cn 2⟩,⟨⟨27,7,0⟩,⟨28,8,0⟩,cn 2,cn 2⟩,⟨⟨29,8,0⟩,⟨29,8,0⟩,cn 2,cn 3⟩,⟨⟨30,8,0⟩,⟨31,9,0⟩,cn 3,cn 3⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨⟨3,1,0⟩,⟨6,2,0⟩,cn 3,cn 3⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 1⟩,⟨⟨9,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩,⟨⟨13,4,0⟩,⟨14,4,0⟩,cn 2,cn 2⟩,⟨⟨15,4,0⟩,⟨16,4,0⟩,cn 2,cn 3⟩,⟨⟨17,4,0⟩,⟨18,5,0⟩,cn 3,cn 3⟩,⟨⟨19,5,0⟩,⟨22,6,0⟩,cn 0,cn 0⟩,⟨⟨24,6,0⟩,⟨25,7,0⟩,cn 1,cn 1⟩,⟨⟨26,7,0⟩,⟨26,7,0⟩,cn 1,cn 2⟩,⟨⟨27,7,0⟩,⟨28,8,0⟩,cn 2,cn 2⟩,⟨⟨29,8,0⟩,⟨29,8,0⟩,cn 2,cn 3⟩,⟨⟨30,8,0⟩,⟨31,9,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 2,cn 2⟩,⟨cn 1,⟨4,1,0⟩,cn 3,cn 3⟩,⟨⟨5,1,0⟩,⟨7,2,0⟩,cn 0,cn 0⟩,⟨⟨8,2,0⟩,⟨8,2,0⟩,cn 0,cn 1⟩,⟨⟨9,2,0⟩,⟨11,3,0⟩,cn 1,cn 1⟩,⟨⟨12,3,0⟩,⟨14,4,0⟩,cn 2,cn 2⟩,⟨⟨15,4,0⟩,⟨15,4,0⟩,cn 2,cn 3⟩,⟨⟨16,4,0⟩,⟨18,5,0⟩,cn 3,cn 3⟩,⟨⟨19,5,0⟩,⟨22,6,0⟩,cn 0,cn 0⟩,⟨⟨23,6,0⟩,⟨25,7,0⟩,cn 1,cn 1⟩,⟨⟨26,7,0⟩,⟨26,7,0⟩,cn 1,cn 2⟩,⟨⟨27,7,0⟩,⟨28,8,0⟩,cn 2,cn 2⟩,⟨⟨29,8,0⟩,⟨29,8,0⟩,cn 2,cn 3⟩,⟨⟨30,8,0⟩,⟨31,9,0⟩,cn 3,cn 3⟩]⟩

def gw23 : Guide :=
  ⟨[(f 1 0 e e),(f 2 0 (f 3 0 (f 15 0 (f 43 (-1) (f 8 0 (f 58 0 (f 49 (-1) e (f 60 0 e (f 13 0 e e))) (f 45 (-1) (f 9 0 (f 10 0 (f 68 0 e (f 11 0 (f 12 0 e e) (f 47 0 e e))) (f 37 0 e e)) (f 46 (-1) e (f 36 0 e e))) (f 47 0 e e))) (f 45 (-1) e (f 56 0 e e))) (f 54 0 e (f 5 0 (f 6 0 (f 64 0 e (f 7 0 e e)) e) (f 42 0 e e)))) (f 4 0 (f 53 0 e (f 14 (-1) (f 5 0 e (f 41 0 e e)) (f 41 0 e e))) (f 14 (-1) e (f 31 0 e e)))) (f 30 0 e e)) (f 28 (-1) e (f 29 0 e (f 1 0 (f 41 0 e e) e)))),(f 48 (-1) e e)],
   [(f 0 0 e e),(f 15 0 e e),(f 16 0 e e),(f 3 0 e e),(f 4 0 e e),(f 5 0 e e),(f 20 0 e e),(f 7 0 e e),(f 8 0 e e),(f 9 0 e e),(f 10 0 e e),(f 11 0 e e),(f 12 0 e e),(f 13 0 e e)],
   [(f 0 0 e e),(f 15 0 e e),(f 2 0 e e),(f 3 0 e e),(f 4 0 e e),(f 19 0 e e),(f 6 0 e e),(f 21 0 e e),(f 8 0 e e),(f 23 0 e e),(f 10 0 e e),(f 11 0 e e),(f 12 0 e e),(f 13 0 e e)],
   [(f 69 0 e (f 0 0 e (f 49 0 e e))),(f 51 (-1) (f 2 0 (f 3 0 (f 149 0 (f 176 (-1) (f 8 0 (f 233 0 (f 260 (-1) e (f 261 0 e (f 13 0 e e))) (f 9 0 (f 10 0 (f 247 0 e (f 11 0 (f 12 0 e e) (f 232 0 e e))) (f 129 0 e e)) (f 218 (-1) e (f 141 0 e e)))) (f 204 (-1) e (f 205 0 e e))) (f 177 0 e (f 6 0 (f 191 0 e (f 7 0 e e)) e))) (f 4 0 (f 163 0 e (f 5 0 e (f 162 0 e e))) (f 134 (-1) e (f 99 0 e e)))) (f 81 0 e e)) (f 120 (-1) e (f 147 0 e (f 135 0 e e)))) (f 62 0 e (f 1 0 e e))),(f 246 (-1) e e)],
   [(f 352 0 e (f 0 0 e (f 351 0 e e))),(f 379 (-1) (f 2 0 (f 3 0 (f 44 0 (f 71 (-1) (f 8 0 (f 128 0 (f 155 (-1) e (f 156 0 e (f 13 0 e e))) (f 9 0 (f 10 0 (f 142 0 e (f 11 0 (f 12 0 e e) (f 127 0 e e))) (f 24 0 e e)) (f 113 (-1) e (f 36 0 e e)))) (f 99 (-1) e (f 100 0 e e))) (f 372 0 e (f 6 0 (f 386 0 e (f 7 0 e e)) e))) (f 4 0 (f 58 0 e (f 5 0 e (f 57 0 e e))) (f 29 (-1) e (f 18 0 e e)))) (f 17 0 e e)) (f 15 (-1) e (f 368 0 e (f 30 0 e e)))) (f 380 0 e (f 1 0 e e))),(f 141 (-1) e e)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw23 : pw23.Universal :=
  (pw23.done gw23 (by decide +kernel))

def pw31 : Pattern :=
  ⟨cn 6,cn 3,⟨8,1,0⟩,cn 1,⟨64,8,0⟩,cn 6,
   [⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 1,cn 3⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 1,cn 2⟩,⟨⟨17,2,0⟩,⟨17,2,0⟩,cn 0,cn 1⟩,⟨⟨18,2,0⟩,⟨24,3,0⟩,cn 1,cn 1⟩,⟨⟨31,4,0⟩,⟨40,5,0⟩,cn 0,cn 0⟩,⟨⟨32,4,0⟩,⟨39,5,0⟩,cn 5,cn 5⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 4,cn 5⟩,⟨⟨48,6,0⟩,⟨55,7,0⟩,cn 4,cn 4⟩,⟨⟨56,7,0⟩,⟨56,7,0⟩,cn 3,cn 4⟩,⟨⟨57,7,0⟩,⟨63,8,0⟩,cn 3,cn 3⟩,⟨⟨64,8,0⟩,⟨64,8,0⟩,cn 2,cn 3⟩],
   [⟨cn 0,⟨6,1,0⟩,cn 2,cn 3⟩,⟨⟨7,1,0⟩,⟨7,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 1,cn 2⟩,⟨⟨16,2,0⟩,⟨22,3,0⟩,cn 1,cn 1⟩,⟨⟨23,3,0⟩,⟨24,3,0⟩,cn 0,cn 1⟩,⟨⟨25,3,0⟩,⟨39,5,0⟩,cn 0,cn 0⟩,⟨⟨31,4,0⟩,⟨39,5,0⟩,cn 5,cn 5⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 4,cn 5⟩,⟨⟨48,6,0⟩,⟨54,7,0⟩,cn 4,cn 4⟩,⟨⟨55,7,0⟩,⟨56,7,0⟩,cn 3,cn 4⟩,⟨⟨57,7,0⟩,⟨63,8,0⟩,cn 3,cn 3⟩,⟨⟨64,8,0⟩,⟨64,8,0⟩,cn 2,cn 3⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 1,cn 3⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 1,cn 2⟩,⟨⟨17,2,0⟩,⟨17,2,0⟩,cn 0,cn 1⟩,⟨⟨18,2,0⟩,⟨24,3,0⟩,cn 1,cn 1⟩,⟨⟨31,4,0⟩,⟨40,5,0⟩,cn 0,cn 0⟩,⟨⟨32,4,0⟩,⟨39,5,0⟩,cn 5,cn 5⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 4,cn 5⟩,⟨⟨48,6,0⟩,⟨55,7,0⟩,cn 4,cn 4⟩,⟨⟨56,7,0⟩,⟨56,7,0⟩,cn 3,cn 4⟩,⟨⟨57,7,0⟩,⟨63,8,0⟩,cn 3,cn 3⟩,⟨⟨64,8,0⟩,⟨64,8,0⟩,cn 2,cn 3⟩],
   [⟨cn 0,⟨6,1,0⟩,cn 2,cn 3⟩,⟨⟨7,1,0⟩,⟨7,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 1,cn 2⟩,⟨⟨16,2,0⟩,⟨22,3,0⟩,cn 1,cn 1⟩,⟨⟨23,3,0⟩,⟨24,3,0⟩,cn 0,cn 1⟩,⟨⟨25,3,0⟩,⟨39,5,0⟩,cn 0,cn 0⟩,⟨⟨31,4,0⟩,⟨39,5,0⟩,cn 5,cn 5⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 4,cn 5⟩,⟨⟨48,6,0⟩,⟨54,7,0⟩,cn 4,cn 4⟩,⟨⟨55,7,0⟩,⟨56,7,0⟩,cn 3,cn 4⟩,⟨⟨57,7,0⟩,⟨63,8,0⟩,cn 3,cn 3⟩,⟨⟨64,8,0⟩,⟨64,8,0⟩,cn 2,cn 3⟩]⟩

def gw31 : Guide :=
  ⟨[(f 1 0 e (f 25 0 e e)),(f 25 (-1) (f 3 0 (f 12 (-1) (f 5 0 (f 40 (-1) (f 41 (-1) e (f 9 0 (f 10 0 e (f 58 0 e e)) (f 41 0 e e))) (f 39 0 e (f 7 0 (f 8 0 e (f 41 0 e e)) e))) (f 37 0 (f 46 0 (f 15 0 (f 55 0 e (f 38 0 (f 47 0 e (f 7 0 e e)) (f 6 0 e e))) (f 38 0 e (f 6 0 e e))) (f 38 0 e (f 6 0 e e))) (f 36 0 (f 6 0 e e) e))) (f 4 0 (f 37 0 e (f 13 0 e e)) (f 12 0 e e))) (f 12 0 e e)) (f 1 0 (f 2 0 e (f 13 0 e e)) (f 25 0 e e))),(f 50 (-1) e (f 11 0 e (f 43 0 e e)))],
   [(f 0 0 e e),(f 13 0 e e),(f 14 0 e e),(f 15 0 e e),(f 16 0 e e),(f 17 0 e e),(f 6 0 e e),(f 7 0 e e),(f 20 0 e e),(f 9 0 e e),(f 10 0 e e),(f 11 0 e e)],
   [(f 12 0 e e),(f 13 0 e e),(f 1 0 e e),(f 15 0 e e),(f 16 0 e e),(f 17 0 e e),(f 18 0 e e),(f 7 0 e e),(f 8 0 e e),(f 21 0 e e),(f 10 0 e e),(f 11 0 e e)],
   [(f 43 0 e (f 0 0 e (f 43 1 e e))),(f 44 0 (f 92 (-1) (f 4 0 (f 5 0 (f 164 (-1) (f 176 (-1) e (f 9 0 (f 10 0 e (f 178 0 e e)) (f 90 1 e e))) (f 152 0 (f 9 0 e (f 89 1 e e)) (f 7 0 (f 8 0 e (f 122 0 e e)) e))) (f 118 0 (f 140 0 e (f 6 0 e e)) (f 116 0 (f 140 0 e (f 6 0 e e)) e))) (f 116 0 e e)) (f 2 0 (f 3 0 e (f 116 0 e e)) (f 54 1 e e))) (f 43 0 (f 2 0 e (f 45 1 e e)) (f 0 0 (f 1 0 e (f 45 1 e e)) (f 43 1 e e)))),(f 200 (-1) e (f 11 0 e (f 102 0 e e)))],
   [(f 265 0 e (f 0 0 e (f 167 1 e e))),(f 277 0 (f 13 (-1) (f 4 0 (f 5 0 (f 85 (-1) (f 97 (-1) e (f 9 0 (f 10 0 e (f 99 0 e e)) (f 21 0 e e))) (f 73 0 (f 9 0 e (f 43 0 e e)) (f 7 0 (f 8 0 e (f 43 0 e e)) e))) (f 39 0 (f 61 0 e (f 6 0 e e)) (f 37 0 (f 61 0 e (f 6 0 e e)) e))) (f 37 0 e e)) (f 2 0 (f 3 0 e (f 37 0 e e)) (f 13 0 e e))) (f 265 0 (f 2 0 e (f 13 0 e e)) (f 0 0 (f 1 0 e (f 191 1 e e)) (f 189 1 e e)))),(f 121 (-1) e (f 11 0 e (f 23 0 e e)))]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem uw31 : pw31.Universal :=
  (pw31.done gw31 (by decide +kernel))

end Finch.Diagrams


namespace Finch.Diagrams

namespace L30

def e := Plan.done
def f := Plan.tile

def d : Pattern :=
  ⟨cn 6,cn 3,⟨8,1,0⟩,cn 0,⟨95,12,0⟩,cn 6,
   [⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 2⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 4,cn 5⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 5,cn 5⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 3,cn 3⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 2,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 4,cn 4⟩,⟨⟨33,4,0⟩,⟨39,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 0,cn 1⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 1,cn 1⟩,⟨⟨49,6,0⟩,⟨54,7,0⟩,cn 5,cn 5⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨58,7,0⟩,⟨62,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨78,10,0⟩,cn 1,cn 1⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 2⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 4,cn 5⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 5,cn 5⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 3,cn 3⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 2,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 4,cn 4⟩,⟨⟨33,4,0⟩,⟨39,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 0,cn 1⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 1,cn 1⟩,⟨⟨49,6,0⟩,⟨54,7,0⟩,cn 5,cn 5⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨58,7,0⟩,⟨62,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨78,10,0⟩,cn 1,cn 1⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩],
   [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩]⟩

def g : Guide :=
  ⟨[(f 1 0 e (f 43 0 e e)),(f 1 0 (f 2 0 (f 22 0 (f 66 (-1) (f 9 0 (f 69 (-1) (f 71 0 (f 108 (-1) (f 73 (-1) (f 75 (-1) (f 17 0 (f 113 (-1) (f 114 (-1) (f 79 0 e (f 20 0 (f 81 0 e e) (f 115 0 e e))) (f 77 0 (f 78 0 e (f 19 0 e e)) (f 18 0 e e))) (f 77 0 e (f 171 0 (f 18 0 e e) e))) (f 76 0 e e)) (f 74 (-1) (f 16 0 e (f 76 0 e e)) (f 76 0 e e))) (f 72 0 (f 14 0 (f 15 0 e (f 110 (-1) e (f 57 0 e e))) (f 74 0 e e)) (f 13 0 e (f 73 0 e e)))) (f 72 0 e (f 108 0 (f 13 0 e (f 73 0 e e)) e))) (f 70 0 (f 12 0 (f 108 0 e e) e) (f 11 0 e e))) (f 10 0 (f 71 0 e (f 70 0 e (f 69 0 (f 11 0 e e) e))) (f 68 0 e e))) (f 68 0 e e)) (f 64 0 (f 6 0 (f 8 0 e (f 24 (-1) (f 103 (-1) e (f 50 0 e e)) (f 7 0 e (f 50 0 e e)))) (f 84 0 e e)) (f 23 0 (f 5 0 e (f 65 0 e e)) (f 65 0 e e)))) (f 4 0 (f 65 0 e e) e)) (f 23 0 e (f 3 0 e e))) (f 43 0 e e)),(f 186 (-1) e (f 174 (-1) e (f 21 0 e (f 81 0 e e))))],
   [(f 0 0 e e),(f 29 0 e e),(f 5 0 e e),(f 31 0 e e),(f 32 0 e e),(f 9 0 e e),(f 34 0 e e),(f 35 0 e e),(f 36 0 e e),(f 37 0 e e),(f 38 0 e e),(f 39 0 e e),(f 16 0 e e),(f 41 0 e e),(f 42 0 e e),(f 20 0 e e),(f 44 0 e e),(f 22 0 e e),(f 24 0 e e),(f 25 0 e e),(f 26 0 e e),(f 27 0 e e)],
   [(f 0 0 e e),(f 23 0 e e),(f 24 0 e e),(f 1 0 e e),(f 1 0 e e),(f 27 0 e e),(f 4 0 e e),(f 29 0 e e),(f 30 0 e e),(f 31 0 e e),(f 32 0 e e),(f 8 0 e e),(f 34 0 e e),(f 35 0 e e),(f 36 0 e e),(f 11 0 e e),(f 38 0 e e),(f 39 0 e e),(f 14 0 e e),(f 14 0 e e),(f 15 0 e e),(f 16 0 e e),(f 44 0 e e),(f 45 0 e e),(f 18 0 e e),(f 19 0 e e),(f 20 0 e e),(f 21 0 e e)],
   [(f 87 0 e (f 180 0 e (f 0 0 e (f 87 1 e e)))),(f 87 0 (f 88 0 (f 4 0 (f 5 0 (f 305 (-1) (f 327 (-1) (f 369 0 (f 435 (-1) (f 457 (-1) (f 13 0 (f 14 0 (f 503 (-1) (f 525 (-1) (f 567 0 (f 633 (-1) (f 655 (-1) (f 22 0 (f 23 0 (f 701 (-1) (f 723 (-1) (f 765 0 e (f 26 0 (f 641 0 e e) (f 745 0 e e))) (f 721 0 (f 765 0 e (f 25 0 e e)) (f 24 0 e e))) (f 721 0 e (f 24 0 e e))) (f 743 0 e (f 721 0 e (f 699 0 (f 24 0 e e) e)))) (f 699 0 e e)) (f 21 0 e (f 635 (-1) (f 699 0 e e) (f 268 1 e e)))) (f 589 0 (f 19 0 (f 20 0 (f 635 (-1) e (f 268 1 e e)) (f 613 (-1) e (f 268 1 e e))) (f 316 0 e e)) (f 18 0 e (f 443 0 e e)))) (f 17 0 (f 443 0 e e) (f 547 0 e e))) (f 523 0 (f 567 0 e (f 16 0 e e)) (f 15 0 e e))) (f 523 0 e (f 15 0 e e))) (f 545 0 e (f 523 0 e (f 501 0 (f 15 0 e e) e)))) (f 501 0 e e)) (f 12 0 e (f 437 (-1) (f 501 0 e e) (f 223 1 e e)))) (f 391 0 (f 10 0 (f 11 0 (f 437 (-1) e (f 223 1 e e)) (f 415 (-1) e (f 201 1 e e))) (f 40 1 e e)) (f 9 0 e (f 40 1 e e)))) (f 8 0 (f 211 1 e e) (f 349 0 e e))) (f 325 0 (f 369 0 e (f 7 0 e e)) (f 6 0 e e))) (f 325 0 e (f 6 0 e e))) (f 347 0 e (f 325 0 e (f 303 0 (f 6 0 e e) e)))) (f 303 0 e e)) (f 3 0 e (f 206 1 (f 303 0 e e) (f 88 1 e e)))) (f 1 0 (f 2 0 (f 206 1 e (f 88 1 e e)) (f 123 0 e (f 87 1 e e))) (f 87 1 e e))),(f 787 0 e (f 27 0 e (f 641 0 e e)))],
   [(f 1151 1 e (f 0 0 e (f 878 1 e e))),(f 1195 0 (f 1217 0 (f 4 0 (f 5 0 (f 53 (-1) (f 75 (-1) (f 117 0 (f 183 (-1) (f 205 (-1) (f 13 0 (f 14 0 (f 251 (-1) (f 273 (-1) (f 315 0 (f 381 (-1) (f 403 (-1) (f 22 0 (f 23 0 (f 449 (-1) (f 471 (-1) (f 513 0 e (f 26 0 (f 389 0 e e) (f 493 0 e e))) (f 469 0 (f 513 0 e (f 25 0 e e)) (f 24 0 e e))) (f 469 0 e (f 24 0 e e))) (f 491 0 e (f 469 0 e (f 447 0 (f 24 0 e e) e)))) (f 447 0 e e)) (f 21 0 e (f 383 (-1) (f 447 0 e e) (f 107 0 e e)))) (f 337 0 (f 19 0 (f 20 0 (f 383 (-1) e (f 65 0 e e)) (f 361 (-1) e (f 43 0 e e))) (f 64 0 e e)) (f 18 0 e (f 191 0 e e)))) (f 17 0 (f 191 0 e e) (f 295 0 e e))) (f 271 0 (f 315 0 e (f 16 0 e e)) (f 15 0 e e))) (f 271 0 e (f 15 0 e e))) (f 293 0 e (f 271 0 e (f 249 0 (f 15 0 e e) e)))) (f 249 0 e e)) (f 12 0 e (f 185 (-1) (f 249 0 e e) (f 58 0 e e)))) (f 139 0 (f 10 0 (f 11 0 (f 185 (-1) e (f 36 0 e e)) (f 163 (-1) e (f 36 0 e e))) (f 56 0 e e)) (f 9 0 e (f 183 0 e e)))) (f 8 0 (f 119 0 e e) (f 97 0 e e))) (f 73 0 (f 117 0 e (f 7 0 e e)) (f 6 0 e e))) (f 73 0 e (f 6 0 e e))) (f 95 0 e (f 1135 1 (f 1157 1 e (f 6 0 e e)) e))) (f 51 0 e e)) (f 3 0 e (f 1197 0 (f 51 0 e e) (f 29 0 e e)))) (f 1 0 (f 2 0 (f 1197 0 e (f 730 1 e e)) (f 1175 0 e (f 72 0 e e))) (f 878 1 e e))),(f 535 0 e (f 27 0 e (f 389 0 e e)))]⟩

def zO : List Box := [⟨⟨48,6,0⟩,⟨56,7,0⟩,cn 0,cn 3⟩,⟨⟨121,15,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨66,8,0⟩,⟨79,10,0⟩,cn 3,cn 4⟩,⟨⟨112,14,0⟩,⟨126,16,0⟩,cn 1,cn 2⟩,⟨⟨95,12,0⟩,⟨108,14,0⟩,cn 4,cn 6⟩,⟨⟨63,8,0⟩,⟨70,9,0⟩,cn 4,cn 7⟩,⟨⟨105,13,0⟩,⟨119,15,0⟩,cn 3,cn 3⟩,⟨⟨80,10,0⟩,⟨93,12,0⟩,cn 1,cn 3⟩,⟨⟨72,9,0⟩,⟨85,11,0⟩,cn 2,cn 4⟩,⟨⟨145,18,0⟩,⟨157,20,0⟩,cn 1,cn 2⟩,⟨⟨80,10,0⟩,⟨94,12,0⟩,cn 1,cn 1⟩,⟨⟨57,7,0⟩,⟨69,9,0⟩,cn 5,cn 7⟩,⟨⟨88,11,0⟩,⟨102,13,0⟩,cn 5,cn 6⟩,⟨⟨104,13,0⟩,⟨112,14,0⟩,cn 3,cn 4⟩,⟨⟨81,10,0⟩,⟨96,12,0⟩,cn 2,cn 2⟩,⟨⟨113,14,0⟩,⟨127,16,0⟩,cn 2,cn 2⟩,⟨⟨90,11,0⟩,⟨104,13,0⟩,cn 0,cn 0⟩,⟨⟨99,12,0⟩,⟨109,14,0⟩,cn 4,cn 4⟩,⟨⟨105,13,0⟩,⟨118,15,0⟩,cn 2,cn 3⟩,⟨⟨135,17,0⟩,⟨143,18,0⟩,cn 3,cn 4⟩,⟨⟨120,15,0⟩,⟨128,16,0⟩,cn 0,cn 1⟩,⟨⟨97,12,0⟩,⟨111,14,0⟩,cn 5,cn 5⟩,⟨⟨126,16,0⟩,⟨140,18,0⟩,cn 5,cn 5⟩,⟨⟨17,2,0⟩,⟨29,4,0⟩,cn 0,cn 4⟩,⟨⟨71,9,0⟩,⟨80,10,0⟩,cn 2,cn 5⟩,⟨⟨87,11,0⟩,⟨94,12,0⟩,cn 0,cn 3⟩,⟨⟨25,3,0⟩,⟨38,5,0⟩,cn 5,cn 7⟩,⟨⟨119,15,0⟩,⟨121,15,0⟩,cn 0,cn 2⟩,⟨⟨158,20,0⟩,⟨165,21,0⟩,cn 5,cn 6⟩,⟨⟨144,18,0⟩,⟨150,19,0⟩,cn 2,cn 3⟩,⟨⟨89,11,0⟩,⟨95,12,0⟩,cn 0,cn 1⟩,⟨⟨75,9,0⟩,⟨88,11,0⟩,cn 3,cn 3⟩,⟨⟨51,6,0⟩,⟨63,8,0⟩,cn 1,cn 1⟩,⟨⟨131,16,0⟩,⟨142,18,0⟩,cn 4,cn 4⟩,⟨⟨138,17,0⟩,⟨148,19,0⟩,cn 3,cn 3⟩,⟨⟨148,18,0⟩,⟨158,20,0⟩,cn 1,cn 1⟩,⟨⟨94,12,0⟩,⟨102,13,0⟩,cn 4,cn 7⟩,⟨⟨24,3,0⟩,⟨31,4,0⟩,cn 4,cn 7⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 2,cn 5⟩,⟨⟨16,2,0⟩,⟨30,4,0⟩,cn 1,cn 3⟩,⟨⟨41,5,0⟩,⟨54,7,0⟩,cn 2,cn 4⟩,⟨⟨50,6,0⟩,⟨62,8,0⟩,cn 1,cn 3⟩,⟨⟨126,16,0⟩,⟨129,16,0⟩,cn 4,cn 6⟩,⟨⟨103,13,0⟩,⟨106,13,0⟩,cn 2,cn 4⟩,⟨⟨80,10,0⟩,⟨82,10,0⟩,cn 0,cn 2⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 2,cn 4⟩,⟨⟨34,4,0⟩,⟨41,5,0⟩,cn 3,cn 4⟩,⟨⟨128,16,0⟩,⟨135,17,0⟩,cn 4,cn 5⟩,⟨⟨50,6,0⟩,⟨57,7,0⟩,cn 0,cn 1⟩,⟨⟨152,19,0⟩,⟨159,20,0⟩,cn 0,cn 1⟩,⟨⟨168,21,0⟩,⟨174,22,0⟩,cn 3,cn 4⟩,⟨⟨65,8,0⟩,⟨71,9,0⟩,cn 4,cn 5⟩,⟨⟨60,7,0⟩,⟨73,9,0⟩,cn 0,cn 0⟩,⟨⟨36,4,0⟩,⟨47,6,0⟩,cn 4,cn 4⟩,⟨⟨160,20,0⟩,⟨171,22,0⟩,cn 5,cn 5⟩,⟨⟨154,19,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨170,21,0⟩,⟨179,23,0⟩,cn 3,cn 3⟩,⟨⟨164,20,0⟩,⟨173,22,0⟩,cn 4,cn 4⟩,⟨⟨177,22,0⟩,⟨186,24,0⟩,cn 2,cn 2⟩,⟨⟨33,4,0⟩,⟨39,5,0⟩,cn 5,cn 5⟩,⟨⟨66,8,0⟩,⟨77,10,0⟩,cn 4,cn 6⟩,⟨⟨89,11,0⟩,⟨100,13,0⟩,cn 5,cn 7⟩,⟨⟨24,3,0⟩,⟨31,4,0⟩,cn 0,cn 2⟩,⟨⟨41,5,0⟩,⟨48,6,0⟩,cn 4,cn 6⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 3,cn 5⟩,⟨⟨39,5,0⟩,⟨46,6,0⟩,cn 3,cn 5⟩,⟨⟨103,13,0⟩,⟨110,14,0⟩,cn 3,cn 5⟩,⟨⟨150,19,0⟩,⟨153,19,0⟩,cn 0,cn 2⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 4,cn 6⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 4,cn 6⟩,⟨⟨134,17,0⟩,⟨134,17,0⟩,cn 4,cn 6⟩,⟨⟨111,14,0⟩,⟨111,14,0⟩,cn 2,cn 4⟩,⟨⟨174,22,0⟩,⟨174,22,0⟩,cn 2,cn 4⟩,⟨⟨175,22,0⟩,⟨181,23,0⟩,cn 2,cn 3⟩,⟨⟨167,21,0⟩,⟨172,22,0⟩,cn 4,cn 5⟩,⟨⟨98,12,0⟩,⟨102,13,0⟩,cn 3,cn 4⟩,⟨⟨137,17,0⟩,⟨141,18,0⟩,cn 4,cn 5⟩,⟨⟨83,10,0⟩,⟨87,11,0⟩,cn 0,cn 1⟩,⟨⟨182,23,0⟩,⟨183,23,0⟩,cn 1,cn 2⟩,⟨⟨120,15,0⟩,⟨121,15,0⟩,cn 2,cn 3⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 4,cn 5⟩,⟨⟨112,14,0⟩,⟨112,14,0⟩,cn 4,cn 5⟩,⟨⟨184,23,0⟩,⟨189,24,0⟩,cn 1,cn 1⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 3,cn 3⟩,⟨⟨129,16,0⟩,⟨129,16,0⟩,cn 1,cn 1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem encO : enclosed d.m d.O zO :=
  packed 252 0x14b13b1270eb0e30cb0ca12a1160720e60da0720df0260da0df0c708f07608a0720c710f0270b604e0be08f02707708b13205a0060530270770b704f11a00605306f04b02708b04f08700600600f00f01b03708605a00600600e03e01a03605603204304e0be0aa00606e00e04a0ae01201203201e05a00605300f04a01a04601204307b02b07e02215303f13f01b14605604309203b06707f0620620d300605306f00f11e03601201207b06701f00a0220ce01600600f00f03f03604605603202b01f03b00a00a01601602e03f01b03704703204302b01f07f00b00b0d302e0830a700300300f04b0af12f0120321370b302302300b02e1120c30030030030bb01a04601205607a02a03a02200a0ce0160820c20020a200209a0ee14210a0120920f606601e0220620f201602e0a60020a20fe09a10606a0960fa04302b01f03b00a00a01602e0830030030d60ba0ee06a06a09605f05f09e1020eb0e31230e708e02608605a0aa03f01b04703a02a0b200a0160d714f09e05e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO0 : apartBoxes d.m [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 2⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 4,cn 5⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 5,cn 5⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 3,cn 3⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 2,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 4,cn 4⟩,⟨⟨33,4,0⟩,⟨39,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 0,cn 1⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 1,cn 1⟩,⟨⟨49,6,0⟩,⟨54,7,0⟩,cn 5,cn 5⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨58,7,0⟩,⟨62,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨78,10,0⟩,cn 1,cn 1⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩] zO :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO : apartBoxes d.m d.I zO :=
  loO0

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO0 : apartBoxes d.m [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩] (d.fall zO) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO : apartBoxes d.m d.C (d.fall zO) :=
  hiO0

def zE : List Box := [⟨⟨98,12,0⟩,⟨112,14,0⟩,cn 3,cn 4⟩,⟨⟨66,8,0⟩,⟨80,10,0⟩,cn 3,cn 4⟩,⟨⟨121,15,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨128,16,0⟩,⟨141,18,0⟩,cn 4,cn 5⟩,⟨⟨90,11,0⟩,⟨104,13,0⟩,cn 0,cn 0⟩,⟨⟨88,11,0⟩,⟨102,13,0⟩,cn 5,cn 6⟩,⟨⟨80,10,0⟩,⟨94,12,0⟩,cn 1,cn 2⟩,⟨⟨83,10,0⟩,⟨98,12,0⟩,cn 1,cn 1⟩,⟨⟨96,12,0⟩,⟨110,14,0⟩,cn 5,cn 5⟩,⟨⟨83,10,0⟩,⟨96,12,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨95,12,0⟩,cn 2,cn 2⟩,⟨⟨105,13,0⟩,⟨119,15,0⟩,cn 3,cn 3⟩,⟨⟨96,12,0⟩,⟨109,14,0⟩,cn 4,cn 5⟩,⟨⟨112,14,0⟩,⟨126,16,0⟩,cn 1,cn 2⟩,⟨⟨112,14,0⟩,⟨127,16,0⟩,cn 2,cn 2⟩,⟨⟨73,9,0⟩,⟨87,11,0⟩,cn 3,cn 3⟩,⟨⟨39,5,0⟩,⟨53,7,0⟩,cn 2,cn 4⟩,⟨⟨73,9,0⟩,⟨86,11,0⟩,cn 2,cn 3⟩,⟨⟨105,13,0⟩,⟨118,15,0⟩,cn 2,cn 3⟩,⟨⟨115,14,0⟩,⟨129,16,0⟩,cn 1,cn 1⟩,⟨⟨56,7,0⟩,⟨70,9,0⟩,cn 5,cn 6⟩,⟨⟨64,8,0⟩,⟨78,10,0⟩,cn 5,cn 5⟩,⟨⟨16,2,0⟩,⟨28,4,0⟩,cn 1,cn 3⟩,⟨⟨64,8,0⟩,⟨77,10,0⟩,cn 4,cn 5⟩,⟨⟨120,15,0⟩,⟨128,16,0⟩,cn 0,cn 1⟩,⟨⟨58,7,0⟩,⟨72,9,0⟩,cn 0,cn 0⟩,⟨⟨48,6,0⟩,⟨62,8,0⟩,cn 1,cn 2⟩,⟨⟨51,6,0⟩,⟨66,8,0⟩,cn 1,cn 1⟩,⟨⟨30,4,0⟩,⟨44,6,0⟩,cn 4,cn 6⟩,⟨⟨51,6,0⟩,⟨64,8,0⟩,cn 0,cn 1⟩,⟨⟨135,17,0⟩,⟨143,18,0⟩,cn 3,cn 4⟩,⟨⟨48,6,0⟩,⟨63,8,0⟩,cn 2,cn 2⟩,⟨⟨131,16,0⟩,⟨143,18,0⟩,cn 4,cn 4⟩,⟨⟨41,5,0⟩,⟨55,7,0⟩,cn 3,cn 3⟩,⟨⟨138,17,0⟩,⟨148,19,0⟩,cn 3,cn 3⟩,⟨⟨94,12,0⟩,⟨108,14,0⟩,cn 4,cn 6⟩,⟨⟨71,9,0⟩,⟨85,11,0⟩,cn 2,cn 4⟩,⟨⟨86,11,0⟩,⟨96,12,0⟩,cn 0,cn 2⟩,⟨⟨144,18,0⟩,⟨156,20,0⟩,cn 2,cn 2⟩,⟨⟨41,5,0⟩,⟨54,7,0⟩,cn 2,cn 3⟩,⟨⟨145,18,0⟩,⟨157,20,0⟩,cn 1,cn 2⟩,⟨⟨143,18,0⟩,⟨150,19,0⟩,cn 2,cn 3⟩,⟨⟨35,4,0⟩,⟨47,6,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨46,6,0⟩,cn 5,cn 5⟩,⟨⟨148,18,0⟩,⟨159,20,0⟩,cn 1,cn 1⟩,⟨⟨62,8,0⟩,⟨76,10,0⟩,cn 4,cn 6⟩,⟨⟨24,3,0⟩,⟨38,5,0⟩,cn 5,cn 6⟩,⟨⟨109,14,0⟩,⟨112,14,0⟩,cn 2,cn 4⟩,⟨⟨158,20,0⟩,⟨165,21,0⟩,cn 5,cn 6⟩,⟨⟨26,3,0⟩,⟨40,5,0⟩,cn 0,cn 0⟩,⟨⟨154,19,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨24,3,0⟩,⟨32,4,0⟩,cn 0,cn 2⟩,⟨⟨152,19,0⟩,⟨160,20,0⟩,cn 0,cn 1⟩,⟨⟨160,20,0⟩,⟨171,22,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨64,8,0⟩,cn 0,cn 2⟩,⟨⟨10,1,0⟩,⟨21,3,0⟩,cn 2,cn 4⟩,⟨⟨118,15,0⟩,⟨121,15,0⟩,cn 0,cn 2⟩,⟨⟨163,20,0⟩,⟨174,22,0⟩,cn 4,cn 4⟩,⟨⟨20,2,0⟩,⟨30,4,0⟩,cn 1,cn 1⟩,⟨⟨141,18,0⟩,⟨144,18,0⟩,cn 2,cn 4⟩,⟨⟨168,21,0⟩,⟨174,22,0⟩,cn 3,cn 4⟩,⟨⟨132,17,0⟩,⟨134,17,0⟩,cn 4,cn 6⟩,⟨⟨166,21,0⟩,⟨172,22,0⟩,cn 4,cn 5⟩,⟨⟨170,21,0⟩,⟨179,23,0⟩,cn 3,cn 3⟩,⟨⟨9,1,0⟩,⟨16,2,0⟩,cn 2,cn 5⟩,⟨⟨177,22,0⟩,⟨187,24,0⟩,cn 2,cn 2⟩,⟨⟨150,19,0⟩,⟨153,19,0⟩,cn 0,cn 2⟩,⟨⟨164,21,0⟩,⟨166,21,0⟩,cn 4,cn 6⟩,⟨⟨175,22,0⟩,⟨181,23,0⟩,cn 2,cn 3⟩,⟨⟨182,23,0⟩,⟨183,23,0⟩,cn 1,cn 2⟩,⟨cn 4,⟨13,2,0⟩,cn 4,cn 4⟩,⟨⟨184,23,0⟩,⟨189,24,0⟩,cn 1,cn 1⟩,⟨⟨30,4,0⟩,⟨38,5,0⟩,cn 4,cn 7⟩,⟨⟨126,16,0⟩,⟨130,16,0⟩,cn 4,cn 6⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 2⟩,⟨cn 1,cn 1,cn 5,cn 6⟩,⟨cn 2,⟨6,1,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨62,8,0⟩,cn 0,cn 3⟩,⟨⟨86,11,0⟩,⟨94,12,0⟩,cn 0,cn 3⟩,⟨⟨62,8,0⟩,⟨70,9,0⟩,cn 4,cn 7⟩,⟨⟨94,12,0⟩,⟨102,13,0⟩,cn 4,cn 7⟩,⟨⟨41,5,0⟩,⟨48,6,0⟩,cn 2,cn 5⟩,⟨⟨73,9,0⟩,⟨80,10,0⟩,cn 2,cn 5⟩,⟨⟨103,13,0⟩,⟨106,13,0⟩,cn 2,cn 4⟩,⟨⟨173,22,0⟩,⟨175,22,0⟩,cn 2,cn 4⟩,⟨⟨156,20,0⟩,⟨158,20,0⟩,cn 0,cn 2⟩,⟨cn 3,⟨7,1,0⟩,cn 4,cn 5⟩,⟨cn 1,cn 1,cn 0,cn 0⟩,⟨⟨191,24,0⟩,⟨191,24,0⟩,cn 0,cn 0⟩,⟨⟨22,3,0⟩,⟨30,4,0⟩,cn 0,cn 3⟩,⟨⟨48,6,0⟩,⟨60,8,0⟩,cn 1,cn 3⟩,⟨⟨80,10,0⟩,⟨92,12,0⟩,cn 1,cn 3⟩,⟨⟨25,3,0⟩,⟨36,5,0⟩,cn 5,cn 7⟩,⟨⟨57,7,0⟩,⟨68,9,0⟩,cn 5,cn 7⟩,⟨⟨89,11,0⟩,⟨100,13,0⟩,cn 5,cn 7⟩,⟨⟨39,5,0⟩,⟨47,6,0⟩,cn 3,cn 5⟩,⟨⟨71,9,0⟩,⟨79,10,0⟩,cn 3,cn 5⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 3,cn 5⟩,⟨⟨103,13,0⟩,⟨110,14,0⟩,cn 3,cn 5⟩,⟨cn 2,cn 2,cn 4,cn 6⟩,⟨⟨18,2,0⟩,⟨18,2,0⟩,cn 0,cn 2⟩,⟨⟨50,6,0⟩,⟨50,6,0⟩,cn 0,cn 2⟩,⟨⟨82,10,0⟩,⟨82,10,0⟩,cn 0,cn 2⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 3,cn 4⟩,⟨⟨19,2,0⟩,⟨23,3,0⟩,cn 0,cn 1⟩,⟨⟨111,14,0⟩,⟨112,14,0⟩,cn 4,cn 5⟩,⟨⟨120,15,0⟩,⟨121,15,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨114,14,0⟩,cn 4,cn 4⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec0 : enclosed d.m (cross [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩] (d.K ++ d.I)) zE :=
  packed 1200 0xfe0e60fa0d60d20b209a0a608200e00e04e06203a1ae04a02e02203201209603e0fe0e60fa0d60ca0d20b209a0a608a08200e00e00906204e03a04a02e00203202201202601e02a04603e0f20fa10e0c21560a20a60ee00e0f600a0360e204a1a60be00201608e02613a0060f20fa10e0c20d21560a20a60ee07a00e0f600a06212a03604a0be00203208e01602609601a0460920060e60d60c20cb0a209a08a07a00e00a00a03a03602e02200200201301601e16e0060e60d60c20cb0b20a209a08a07a08200e00a00a04e03603a02e00200202201601301e01a02a03e0060060d60cb0d30b30a608a08200e00a06304f02e04a00201303202201f02702a0920560d60cb0d30b309a0a608a08200e00e00a06304f03a04a02e00203202201302701f02a04603e00605e0560c20d310b0a30ee07a00e1260630e303700214e03214208e01601b19b04614a0520c20d310b0a30a60ee07a00e12600a0630e303704a0be00203208e01602709701b04609200605e0b60520cb0b30a309b07a08200e00a04f03703b00200202201f01601302b01b03e1820670cb0b30a309b08a07a08200e00a00a04f03703b02e00200202201601301f01b02b03e0060060560520670b309b0a708b00e00e00a06303b04b02f02203201302b02701f03f0470060b606f0b309b0a708b08200e00e00a06304f03b04b02f00203202201302701f02b04703f00605e05606707706f0a30a70ef07b0f600a0630e304b0bf00301608e02713b09701b00709305e13e06b0a30a70ef07b00e0f600a0630e303704b0bf00303208e01602709701b04709300705e0b60520770db06b09b08b07b08300a00a04f03702f00300301301601f03f01b02b00700705617607f09b08b07b08300e00a00a04f03703b02f00300302201601301f01b02b03f00700705605206706f06b07f08a08200e00e06204e03a04a00203202201e02602a09204603e05605e0660da08608a08200e00e00906204e03a04a02e00203202201202601e02a04603e00605e05606607606e07e09e08607a00e0f600a12a03604a0be03208e01601a09604614a0920060520b607613604207a00e0f600a06212a03604a0be00203208e01602609601a04609200605e0b60520760da06a09e04204208200e00a00a03603a02e00202201601302a01a03e05600600606705206e16a0aa08200e00a00a04e03603a02e00200202201601301e01a02a03e00600605605206706e06a07e0860420aa00e00a06304f04a02e00203201302701f03e04600606705e05606f07707e0420ae00e00a06304f03a04a02e00203202201302701f02a04603e00605e05606707706f07e09e0860aa0720ae00a0630e30370be00203208e02709701b00609205e13e0b605206b19709e1460ba00a0630e303704a0be00203208e01602709701b04609200605e0b60520770db06b09e0420420720720ba00a04f03703b00200202201601f01b02b00600605606f05206707f06b08617e0c700a04f03703b02e00200202201601301f01b02b03e00600605605206706f06b07f0860420aa0ae0ba0c704f03b04b02f03202201302702b04703f05605e06707f07706f08709f0aa0720eb04f03b04b02f00203202201302701f02b04703f00605e05606707706f07f09f0870aa0720ae0c70cf0eb03704b0bf00308e0160270970470930070520b60771370db06b04304307212205b03704b0bf00303208e01602709701b04709300705e0b60520770db06b09f0430430720720ba0cf0cf05b03b02f00300301601301f01b03f00700706705206f08706b07f0ab19f0ae17205b03b02f00300302201601301f01b02b03f00700705605206706f06b07f0870430ab0ae0ba0c70eb05b05b02e00203202202601e02a04600605e05606e07607e04209e0860ae0720c60ce0de02e00203202201202601e02a04603e00605e05606607606e07e09e0860aa0720ae0c60ce0ea05a05a0de00203208e01609601a04609205e0b605206a0da09e1460420420ba0720ce16610200203208e01602609601a04609200605e0b60520760da06a09e0420420720720ba0ce0ce05a05a0de10200202201601301a02a03e00605605206707e06a0860ae0420aa0c70ba0ea05a11a00202201601301e01a02a03e00600605605206706e06a07e0860420aa0ae0ba0c70ea05a05a0de10211a02201302701f04603e00605e06707706f08609e0aa0c70720ae0eb1a305a0de13202201302701f02a04603e00605e05606707706f07e09e0860aa0720ae0c70cf0eb05a05a0de11a15a13201602709701b09200605e0b60770db06b0420420721220720ba05b19305a10212e01602709701b04609200605e0b60520770db06b09e0420420720720ba0cf0cf05b05a0de10215a18e12e01301f01b02b00600605605206f06b07f0aa0420ae1220ba0c705b05b0de18615f01301f01b02b03e00600605605206706f06b07f0860420aa0ae0ba0c70eb05b05b0de10211a13212e15f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec24 : enclosed d.m (cross [⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩] (d.K ++ d.I)) zE :=
  packed 200 0x16311f1171070f20e60d60c20b30a309b08207a00e04f00a00a03b03702e18a01316311f1171070fe0f20e60d60c20cb0b30a309b08a07a08200e00a00a04f03703b02e00200202201601311f1071130ff0fa0d60cb0d309b0a708b00e00e00a03b06304f02f04b00208e01f11f1071130ff0e60fa0d60cb0d30b309b0a708b08200e00e00a06304f03b04b02f00203202201302701f1171131530f310e0c20d310b0a70ef07b00a1260631ab0e303700314f03214201b1171131530f30fa10e0c20d310b0a30a70ef07b00e0f600a0630e303704b0bf00303208e01602709701b1070ff0f30e70c20cb0b30a308b07b08300a00a04f02f03703b00300302217a02b1070ff0f30e70d60c20cb0b30a309b08b07b08300e00a00a04f03703b02f00300302201601301f01b02b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem encE : enclosed d.m d.events zE :=
  ec0.more (ec24)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE0 : apartBoxes d.m [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE : apartBoxes d.m d.C zE :=
  loE0

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE0 : apartBoxes d.m [⟨cn 0,cn 0,cn 3,cn 3⟩,⟨cn 1,cn 1,cn 2,cn 3⟩,⟨cn 2,⟨6,1,0⟩,cn 2,cn 2⟩,⟨⟨8,1,0⟩,⟨13,2,0⟩,cn 1,cn 1⟩,⟨⟨14,2,0⟩,⟨15,2,0⟩,cn 0,cn 1⟩,⟨⟨16,2,0⟩,⟨17,2,0⟩,cn 0,cn 0⟩,⟨⟨17,2,0⟩,⟨21,3,0⟩,cn 5,cn 5⟩,⟨⟨22,3,0⟩,⟨23,3,0⟩,cn 4,cn 5⟩,⟨⟨24,3,0⟩,⟨29,4,0⟩,cn 4,cn 4⟩,⟨⟨31,4,0⟩,⟨32,4,0⟩,cn 3,cn 3⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 2,cn 3⟩,⟨⟨34,4,0⟩,⟨38,5,0⟩,cn 2,cn 2⟩,⟨⟨40,5,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨47,6,0⟩,cn 0,cn 1⟩,⟨⟨48,6,0⟩,⟨49,6,0⟩,cn 0,cn 0⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 5,cn 5⟩,⟨⟨54,7,0⟩,⟨55,7,0⟩,cn 4,cn 5⟩,⟨⟨56,7,0⟩,⟨61,8,0⟩,cn 4,cn 4⟩,⟨⟨63,8,0⟩,⟨64,8,0⟩,cn 3,cn 3⟩,⟨⟨65,8,0⟩,⟨65,8,0⟩,cn 2,cn 3⟩,⟨⟨66,8,0⟩,⟨70,9,0⟩,cn 2,cn 2⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 1,cn 1⟩,⟨⟨78,10,0⟩,⟨79,10,0⟩,cn 0,cn 1⟩,⟨⟨80,10,0⟩,⟨81,10,0⟩,cn 0,cn 0⟩,⟨⟨81,10,0⟩,⟨85,11,0⟩,cn 5,cn 5⟩,⟨⟨86,11,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨88,11,0⟩,⟨93,12,0⟩,cn 4,cn 4⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE : apartBoxes d.m d.C (d.fall zE) :=
  hiE0

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okBase : d.base = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okSizes : d.sizes = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okVary : d.vary = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okFill : d.fill g = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem sol : d.Universal :=
  d.finish g okBase okSizes okVary okFill (encO.restrict loO) (encO.moved hiO)
      (encE.restrict loE) (encE.moved hiE)

end L30

end Finch.Diagrams


namespace Finch.Diagrams

namespace L40

def e := Plan.done
def f := Plan.tile

def d : Pattern :=
  ⟨cn 8,cn 4,⟨8,1,0⟩,cn 0,⟨192,24,0⟩,cn 6,
   [⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 3⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 6,cn 7⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 7,cn 7⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 4,cn 5⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 3,cn 5⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 6,cn 6⟩,⟨⟨33,4,0⟩,⟨38,5,0⟩,cn 3,cn 4⟩,⟨⟨39,5,0⟩,⟨39,5,0⟩,cn 3,cn 3⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 1,cn 2⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 2,cn 2⟩,⟨⟨50,6,0⟩,⟨56,7,0⟩,cn 0,cn 0⟩,⟨⟨54,7,0⟩,⟨54,7,0⟩,cn 7,cn 7⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 6,cn 7⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 6,cn 6⟩,⟨⟨58,7,0⟩,⟨61,8,0⟩,cn 6,cn 7⟩,⟨⟨62,8,0⟩,⟨62,8,0⟩,cn 6,cn 6⟩,⟨⟨63,8,0⟩,⟨70,9,0⟩,cn 4,cn 5⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 3,cn 3⟩,⟨⟨78,10,0⟩,⟨78,10,0⟩,cn 2,cn 3⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 1,cn 3⟩,⟨⟨80,10,0⟩,⟨86,11,0⟩,cn 1,cn 1⟩,⟨⟨86,11,0⟩,⟨93,12,0⟩,cn 7,cn 7⟩,⟨⟨87,11,0⟩,⟨94,12,0⟩,cn 0,cn 0⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨101,13,0⟩,cn 5,cn 6⟩,⟨⟨102,13,0⟩,⟨102,13,0⟩,cn 4,cn 6⟩,⟨⟨103,13,0⟩,⟨109,14,0⟩,cn 4,cn 4⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨117,15,0⟩,cn 2,cn 2⟩,⟨⟨119,15,0⟩,⟨126,16,0⟩,cn 0,cn 1⟩,⟨⟨125,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨132,17,0⟩,cn 6,cn 7⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨140,18,0⟩,cn 5,cn 5⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨148,19,0⟩,cn 3,cn 3⟩,⟨⟨149,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨156,20,0⟩,cn 1,cn 2⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨171,22,0⟩,cn 6,cn 6⟩,⟨⟨172,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩,⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩,⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩,⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩,⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩,⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩,⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩,⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩,⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩,⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩,⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩],
   [],
   [],
   [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 3⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 6,cn 7⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 7,cn 7⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 4,cn 5⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 3,cn 5⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 6,cn 6⟩,⟨⟨33,4,0⟩,⟨38,5,0⟩,cn 3,cn 4⟩,⟨⟨39,5,0⟩,⟨39,5,0⟩,cn 3,cn 3⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 1,cn 2⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 2,cn 2⟩,⟨⟨50,6,0⟩,⟨56,7,0⟩,cn 0,cn 0⟩,⟨⟨54,7,0⟩,⟨54,7,0⟩,cn 7,cn 7⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 6,cn 7⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 6,cn 6⟩,⟨⟨58,7,0⟩,⟨61,8,0⟩,cn 6,cn 7⟩,⟨⟨62,8,0⟩,⟨62,8,0⟩,cn 6,cn 6⟩,⟨⟨63,8,0⟩,⟨70,9,0⟩,cn 4,cn 5⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 3,cn 3⟩,⟨⟨78,10,0⟩,⟨78,10,0⟩,cn 2,cn 3⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 1,cn 3⟩,⟨⟨80,10,0⟩,⟨86,11,0⟩,cn 1,cn 1⟩,⟨⟨86,11,0⟩,⟨93,12,0⟩,cn 7,cn 7⟩,⟨⟨87,11,0⟩,⟨94,12,0⟩,cn 0,cn 0⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨101,13,0⟩,cn 5,cn 6⟩,⟨⟨102,13,0⟩,⟨102,13,0⟩,cn 4,cn 6⟩,⟨⟨103,13,0⟩,⟨109,14,0⟩,cn 4,cn 4⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨117,15,0⟩,cn 2,cn 2⟩,⟨⟨119,15,0⟩,⟨126,16,0⟩,cn 0,cn 1⟩,⟨⟨125,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨132,17,0⟩,cn 6,cn 7⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨140,18,0⟩,cn 5,cn 5⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨148,19,0⟩,cn 3,cn 3⟩,⟨⟨149,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨156,20,0⟩,cn 1,cn 2⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨171,22,0⟩,cn 6,cn 6⟩,⟨⟨172,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩,⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩],
   [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩,⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩,⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩,⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩,⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩,⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩,⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩,⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩,⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩,⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩]⟩

def g : Guide :=
  ⟨[(f 1 0 e (f 119 0 e e)),(f 1 0 (f 2 0 (f 56 0 (f 176 (-1) (f 177 (-1) (f 179 (-1) (f 12 0 (f 287 (-1) (f 184 0 (f 188 (-1) (f 190 (-1) (f 24 0 (f 196 0 (f 198 (-1) (f 199 (-1) (f 31 0 (f 203 0 (f 205 (-1) (f 207 (-1) (f 41 0 (f 42 0 (f 213 0 (f 214 0 (f 217 (-1) (f 220 (-1) e (f 218 (-1) (f 54 0 (f 55 0 e (f 224 0 e (f 220 0 e e))) (f 222 0 e e)) (f 53 0 e (f 222 0 e e)))) (f 216 (-1) (f 52 0 e (f 220 0 e e)) (f 50 0 (f 51 0 e (f 220 0 e e)) (f 218 0 e e)))) (f 48 0 (f 49 0 e (f 320 (-1) e (f 215 0 e e))) (f 216 0 e e))) (f 212 0 (f 46 0 (f 47 0 e (f 216 0 e e)) (f 215 0 e e)) (f 44 0 (f 45 0 e (f 317 0 e e)) e))) (f 212 0 e (f 210 0 e (f 506 0 (f 43 0 e e) e)))) (f 210 0 e (f 208 0 e e))) (f 206 (-1) (f 40 0 e (f 208 0 e e)) (f 38 0 (f 39 0 e (f 208 0 e e)) (f 310 (-1) e (f 156 0 e e))))) (f 36 0 (f 37 0 e (f 310 (-1) e (f 155 0 e e))) (f 206 0 e e))) (f 202 0 (f 34 0 (f 35 0 (f 206 0 e e) (f 308 0 e e)) (f 204 0 e e)) (f 499 0 (f 33 0 e e) (f 32 0 e e)))) (f 201 0 e (f 200 0 (f 32 0 e e) e))) (f 201 0 e (f 200 0 e e))) (f 29 0 (f 30 0 e (f 303 (-1) e (f 199 0 e e))) (f 199 0 e e))) (f 194 0 (f 27 0 (f 28 0 e (f 631 0 e e)) (f 195 0 e e)) (f 491 (-1) (f 26 0 e (f 195 0 e e)) (f 25 0 e (f 195 0 e e))))) (f 193 0 e (f 23 0 (f 195 0 e e) e))) (f 189 (-1) (f 21 0 (f 22 0 e (f 295 (-1) e (f 190 0 (f 192 0 e (f 23 0 e e)) e))) (f 190 0 e e)) (f 20 0 e (f 190 0 e e)))) (f 19 0 e (f 190 0 e e))) (f 183 0 (f 18 0 (f 190 0 e e) (f 186 0 e e)) (f 16 0 (f 17 0 e (f 185 0 e e)) e))) (f 183 0 e (f 15 0 (f 16 0 e e) (f 287 0 e e)))) (f 182 0 e (f 180 0 (f 181 0 (f 14 0 (f 15 0 e (f 287 0 e e)) e) (f 13 0 e e)) e))) (f 182 0 e (f 180 0 e e))) (f 10 0 (f 179 (-1) e (f 11 0 e (f 178 0 e e))) (f 178 0 e e))) (f 57 0 (f 174 0 (f 6 0 (f 8 0 (f 9 0 e (f 177 0 e e)) (f 58 (-1) (f 281 (-1) e (f 126 0 e e)) (f 7 0 e (f 126 0 e e)))) (f 228 0 e e)) (f 5 0 e (f 175 0 e e))) (f 175 0 e e))) (f 4 0 (f 175 0 e e) e)) (f 57 0 e (f 3 0 e e))) (f 119 0 e e)),(f 220 (-1) e (f 55 0 e (f 224 0 e e)))],
   [(f 79 0 e e),(f 80 0 e e),(f 5 0 e e),(f 82 0 e e),(f 83 0 e e),(f 84 0 e e),(f 85 0 e e),(f 86 0 e e),(f 87 0 e e),(f 88 0 e e),(f 89 0 e e),(f 90 0 e e),(f 91 0 e e),(f 22 0 e e),(f 22 0 e e),(f 22 0 e e),(f 95 0 e e),(f 96 0 e e),(f 97 0 e e),(f 98 0 e e),(f 99 0 e e),(f 100 0 e e),(f 101 0 e e),(f 102 0 e e),(f 103 0 e e),(f 38 0 e e),(f 105 0 e e),(f 106 0 e e),(f 107 0 e e),(f 45 0 e e),(f 109 0 e e),(f 110 0 e e),(f 51 0 e e),(f 112 0 e e),(f 54 0 e e),(f 114 0 e e),(f 58 0 e e),(f 116 0 e e),(f 60 0 e e),(f 61 0 e e),(f 119 0 e e),(f 64 0 e e),(f 65 0 e e),(f 66 0 e e),(f 67 0 e e),(f 124 0 e e),(f 69 0 e e),(f 70 0 e e),(f 71 0 e e),(f 72 0 e e),(f 73 0 e e),(f 74 0 e e),(f 75 0 e e),(f 76 0 e e),(f 77 0 e e),(f 78 0 e e)],
   [(f 56 0 e e),(f 57 0 e e),(f 58 0 e e),(f 59 0 e e),(f 1 0 e e),(f 61 0 e e),(f 62 0 e e),(f 63 0 e e),(f 64 0 e e),(f 65 0 e e),(f 66 0 e e),(f 67 0 e e),(f 68 0 e e),(f 69 0 e e),(f 8 0 e e),(f 71 0 e e),(f 72 0 e e),(f 73 0 e e),(f 74 0 e e),(f 75 0 e e),(f 76 0 e e),(f 77 0 e e),(f 78 0 e e),(f 16 0 e e),(f 80 0 e e),(f 81 0 e e),(f 18 0 e e),(f 18 0 e e),(f 84 0 e e),(f 85 0 e e),(f 86 0 e e),(f 87 0 e e),(f 88 0 e e),(f 22 0 e e),(f 90 0 e e),(f 91 0 e e),(f 23 0 e e),(f 93 0 e e),(f 94 0 e e),(f 26 0 e e),(f 26 0 e e),(f 97 0 e e),(f 28 0 e e),(f 99 0 e e),(f 100 0 e e),(f 29 0 e e),(f 30 0 e e),(f 103 0 e e),(f 104 0 e e),(f 31 0 e e),(f 31 0 e e),(f 107 0 e e),(f 33 0 e e),(f 33 0 e e),(f 34 0 e e),(f 35 0 e e),(f 112 0 e e),(f 113 0 e e),(f 36 0 e e),(f 37 0 e e),(f 116 0 e e),(f 39 0 e e),(f 40 0 e e),(f 40 0 e e),(f 41 0 e e),(f 42 0 e e),(f 43 0 e e),(f 44 0 e e),(f 45 0 e e),(f 125 0 e e),(f 47 0 e e),(f 48 0 e e),(f 49 0 e e),(f 50 0 e e),(f 51 0 e e),(f 52 0 e e),(f 53 0 e e),(f 54 0 e e),(f 55 0 e e)],
   [(f 245 0 e (f 0 0 e (f 247 1 e e))),(f 247 0 (f 4 0 (f 5 0 (f 1685 (-1) (f 1963 0 (f 2187 (-1) (f 2299 (-1) (f 19 0 (f 20 0 (f 2747 0 (f 2915 (-1) (f 3139 (-1) (f 34 0 (f 35 0 (f 3587 0 (f 3643 0 (f 3867 (-1) (f 3979 (-1) (f 49 0 (f 50 0 (f 4427 0 (f 4595 (-1) (f 4819 (-1) (f 64 0 (f 65 0 (f 5267 0 (f 5323 0 (f 5547 (-1) (f 5659 (-1) e (f 77 0 (f 78 0 e (f 5883 0 e (f 5273 0 e e))) (f 5771 0 e e))) (f 5435 (-1) (f 75 0 (f 76 0 e (f 5771 0 e e)) (f 5160 0 e e)) (f 73 0 (f 74 0 e (f 5659 0 e e)) (f 1677 1 e e)))) (f 71 0 (f 72 0 e (f 5381 (-1) e (f 137 1 e e))) (f 137 1 e e))) (f 5155 0 (f 69 0 (f 70 0 e (f 2226 0 e e)) (f 1659 1 e e)) (f 67 0 (f 68 0 e (f 5157 0 e e)) e))) (f 5155 0 e (f 5043 0 e (f 4931 0 (f 66 0 e e) e)))) (f 5043 0 e (f 4931 0 e e))) (f 4707 (-1) (f 62 0 (f 63 0 e (f 5043 0 e (f 4433 0 e e))) (f 4931 0 e e)) (f 60 0 (f 61 0 e (f 4931 0 e e)) (f 2773 0 e e)))) (f 4483 0 (f 58 0 (f 59 0 e (f 4597 (-1) e (f 1573 1 e e))) (f 1573 1 e e)) (f 56 0 (f 57 0 e (f 1573 1 e e)) (f 1509 1 e e)))) (f 4315 0 (f 54 0 (f 55 0 e (f 4429 0 e e)) (f 1507 1 e e)) (f 4203 0 (f 52 0 (f 53 0 e (f 1507 1 e e)) e) (f 51 0 e e)))) (f 4315 0 e (f 4203 0 e (f 51 0 e e)))) (f 4203 0 e (f 4091 0 e e))) (f 47 0 (f 48 0 e (f 4203 0 e (f 3593 0 e e))) (f 4091 0 e e))) (f 3755 (-1) (f 45 0 (f 46 0 e (f 3869 (-1) e (f 3923 0 e e))) (f 3480 0 e e)) (f 43 0 (f 44 0 e (f 3979 0 e e)) (f 1355 1 e e)))) (f 41 0 (f 42 0 e (f 3701 (-1) e (f 1329 1 e e))) (f 1353 1 e e))) (f 3475 0 (f 39 0 (f 40 0 e (f 1353 1 e e)) (f 1438 0 e e)) (f 37 0 (f 38 0 e (f 2924 0 e e)) e))) (f 3475 0 e (f 3363 0 e (f 36 0 e e)))) (f 3363 0 e (f 3251 0 e e))) (f 3027 (-1) (f 32 0 (f 33 0 e (f 3141 (-1) e (f 3195 0 e e))) (f 3251 0 e e)) (f 30 0 (f 31 0 e (f 3251 0 e e)) (f 1119 1 e e)))) (f 2803 0 (f 28 0 (f 29 0 e (f 2917 (-1) e (f 1050 1 e e))) (f 1117 1 e e)) (f 26 0 (f 27 0 e (f 1341 1 e e)) (f 1263 0 e e)))) (f 2635 0 (f 24 0 (f 25 0 e (f 2196 0 e e)) (f 1014 1 e e)) (f 22 0 (f 23 0 e (f 1014 1 e e)) e))) (f 2413 (-1) (f 2635 0 e (f 2523 0 e (f 21 0 e e))) (f 2411 0 (f 2523 0 e (f 21 0 e e)) e))) (f 2523 0 e (f 2411 0 e e))) (f 17 0 (f 18 0 e (f 2523 0 e (f 1913 0 e e))) (f 2411 0 e e))) (f 2075 (-1) (f 15 0 (f 16 0 e (f 2189 (-1) e (f 1105 1 e e))) (f 1105 1 e e)) (f 13 0 (f 14 0 e (f 2299 0 e e)) (f 688 1 e e)))) (f 1907 0 (f 11 0 (f 12 0 e (f 688 1 e e)) (f 107 1 e e)) (f 1795 0 (f 9 0 (f 10 0 e (f 686 1 e e)) (f 502 1 e e)) (f 8 0 e (f 684 1 e e))))) (f 1683 0 (f 1795 0 e (f 7 0 e e)) (f 6 0 e e))) (f 1795 0 e (f 1683 0 e (f 6 0 e e)))) (f 1683 0 e (f 249 1 e e))) (f 245 0 (f 2 0 (f 3 0 e (f 352 0 e (f 248 1 e e))) (f 249 1 e e)) (f 0 0 (f 1 0 e (f 249 1 e e)) (f 247 1 e e)))),(f 5659 (-1) e (f 78 0 e (f 5883 0 e e)))],
   [(f 8592 0 e (f 0 0 e (f 8704 1 e e))),(f 8704 0 (f 4 0 (f 5 0 (f 82 (-1) (f 360 0 (f 584 (-1) (f 696 (-1) (f 19 0 (f 20 0 (f 1144 0 (f 1312 (-1) (f 1536 (-1) (f 34 0 (f 35 0 (f 1984 0 (f 2040 0 (f 2264 (-1) (f 2376 (-1) (f 49 0 (f 50 0 (f 2824 0 (f 2992 (-1) (f 3216 (-1) (f 64 0 (f 65 0 (f 3664 0 (f 3720 0 (f 3944 (-1) (f 4056 (-1) e (f 77 0 (f 78 0 e (f 4280 0 e (f 3670 0 e e))) (f 4168 0 e e))) (f 3832 (-1) (f 75 0 (f 76 0 e (f 4168 0 e e)) (f 3557 0 e e)) (f 73 0 (f 74 0 e (f 4056 0 e e)) (f 129 0 e e)))) (f 71 0 (f 72 0 e (f 3778 (-1) e (f 127 0 e e))) (f 127 0 e e))) (f 3552 0 (f 69 0 (f 70 0 e (f 623 0 e e)) (f 235 0 e e)) (f 67 0 (f 68 0 e (f 3554 0 e e)) e))) (f 3552 0 e (f 3440 0 e (f 3328 0 (f 66 0 e e) e)))) (f 3440 0 e (f 3328 0 e e))) (f 3104 (-1) (f 62 0 (f 63 0 e (f 3440 0 e (f 2830 0 e e))) (f 3328 0 e e)) (f 60 0 (f 61 0 e (f 3328 0 e e)) (f 1170 0 e e)))) (f 2880 0 (f 58 0 (f 59 0 e (f 2994 (-1) e (f 115 0 e e))) (f 115 0 e e)) (f 56 0 (f 57 0 e (f 614 0 e e)) (f 225 0 e e)))) (f 2712 0 (f 54 0 (f 55 0 e (f 2826 0 e e)) (f 113 0 e e)) (f 2600 0 (f 52 0 (f 53 0 e (f 446 0 e e)) e) (f 51 0 e e)))) (f 2712 0 e (f 2600 0 e (f 51 0 e e)))) (f 2600 0 e (f 2488 0 e e))) (f 47 0 (f 48 0 e (f 2600 0 e (f 1990 0 e e))) (f 2488 0 e e))) (f 2152 (-1) (f 45 0 (f 46 0 e (f 2266 (-1) e (f 2320 0 e e))) (f 1877 0 e e)) (f 43 0 (f 44 0 e (f 2376 0 e e)) (f 218 0 e e)))) (f 41 0 (f 42 0 e (f 2098 (-1) e (f 107 0 e e))) (f 217 0 e e))) (f 1872 0 (f 39 0 (f 40 0 e (f 937 0 e e)) (f 105 0 e e)) (f 37 0 (f 38 0 e (f 1321 0 e e)) e))) (f 1872 0 e (f 1760 0 e (f 36 0 e e)))) (f 1760 0 e (f 1648 0 e e))) (f 1424 (-1) (f 32 0 (f 33 0 e (f 1538 (-1) e (f 1592 0 e e))) (f 1648 0 e e)) (f 30 0 (f 31 0 e (f 1648 0 e e)) (f 1037 0 e e)))) (f 1200 0 (f 28 0 (f 29 0 e (f 1314 (-1) e (f 153 0 e e))) (f 209 0 e e)) (f 26 0 (f 27 0 e (f 209 0 e e)) (f 97 0 e e)))) (f 1032 0 (f 24 0 (f 25 0 e (f 593 0 e e)) (f 205 0 e e)) (f 22 0 (f 23 0 e (f 481 0 e e)) e))) (f 810 (-1) (f 1032 0 e (f 920 0 e (f 21 0 e e))) (f 808 0 (f 920 0 e (f 21 0 e e)) e))) (f 920 0 e (f 808 0 e e))) (f 17 0 (f 18 0 e (f 920 0 e (f 310 0 e e))) (f 808 0 e e))) (f 472 (-1) (f 15 0 (f 16 0 e (f 586 (-1) e (f 640 0 e e))) (f 197 0 e e)) (f 13 0 (f 14 0 e (f 696 0 e e)) (f 85 0 e e)))) (f 304 0 (f 11 0 (f 12 0 e (f 584 0 e e)) (f 472 0 e e)) (f 192 0 (f 9 0 (f 10 0 e (f 306 0 e e)) (f 416 0 e e)) (f 8 0 e (f 194 0 e e))))) (f 80 0 (f 192 0 e (f 7 0 e e)) (f 6 0 e e))) (f 192 0 e (f 80 0 e (f 6 0 e e)))) (f 80 0 e (f 8816 1 e e))) (f 8592 0 (f 2 0 (f 3 0 e (f 8706 0 e (f 8760 1 e e))) (f 8816 1 e e)) (f 0 0 (f 1 0 e (f 8816 1 e e)) (f 8704 1 e e)))),(f 4056 (-1) e (f 78 0 e (f 4280 0 e e)))]⟩

def zO : List Box := [⟨⟨159,20,0⟩,⟨173,22,0⟩,cn 1,cn 3⟩,⟨⟨220,28,0⟩,⟨235,30,0⟩,cn 4,cn 5⟩,⟨⟨201,25,0⟩,⟨221,28,0⟩,cn 0,cn 1⟩,⟨⟨229,29,0⟩,⟨243,31,0⟩,cn 2,cn 3⟩,⟨⟨166,21,0⟩,⟨183,23,0⟩,cn 0,cn 1⟩,⟨⟨127,16,0⟩,⟨141,18,0⟩,cn 0,cn 4⟩,⟨⟨182,23,0⟩,⟨196,25,0⟩,cn 4,cn 6⟩,⟨⟨135,17,0⟩,⟨149,19,0⟩,cn 6,cn 8⟩,⟨⟨197,25,0⟩,⟨212,27,0⟩,cn 1,cn 2⟩,⟨⟨71,9,0⟩,⟨85,11,0⟩,cn 4,cn 8⟩,⟨⟨142,18,0⟩,⟨157,20,0⟩,cn 5,cn 6⟩,⟨⟨200,25,0⟩,⟨212,27,0⟩,cn 0,cn 2⟩,⟨⟨189,24,0⟩,⟨203,26,0⟩,cn 3,cn 4⟩,⟨⟨173,22,0⟩,⟨187,24,0⟩,cn 6,cn 8⟩,⟨⟨276,35,0⟩,⟨290,37,0⟩,cn 0,cn 1⟩,⟨⟨213,27,0⟩,⟨226,29,0⟩,cn 6,cn 7⟩,⟨⟨150,19,0⟩,⟨166,21,0⟩,cn 4,cn 5⟩,⟨⟨127,16,0⟩,⟨142,18,0⟩,cn 0,cn 1⟩,⟨⟨236,30,0⟩,⟨250,32,0⟩,cn 1,cn 2⟩,⟨⟨243,31,0⟩,⟨253,32,0⟩,cn 7,cn 8⟩,⟨⟨205,26,0⟩,⟨219,28,0⟩,cn 7,cn 8⟩,⟨⟨309,39,0⟩,⟨320,41,0⟩,cn 1,cn 2⟩,⟨⟨95,12,0⟩,⟨109,14,0⟩,cn 0,cn 3⟩,⟨⟨284,36,0⟩,⟨292,37,0⟩,cn 6,cn 8⟩,⟨⟨177,22,0⟩,⟨195,25,0⟩,cn 5,cn 6⟩,⟨⟨238,30,0⟩,⟨252,32,0⟩,cn 0,cn 1⟩,⟨⟨224,28,0⟩,⟨238,30,0⟩,cn 3,cn 4⟩,⟨⟨215,27,0⟩,⟨228,29,0⟩,cn 5,cn 6⟩,⟨⟨175,22,0⟩,⟨188,24,0⟩,cn 6,cn 7⟩,⟨⟨252,32,0⟩,⟨266,34,0⟩,cn 5,cn 6⟩,⟨⟨112,14,0⟩,⟨126,16,0⟩,cn 4,cn 5⟩,⟨⟨303,38,0⟩,⟨314,40,0⟩,cn 2,cn 3⟩,⟨⟨286,36,0⟩,⟨297,38,0⟩,cn 6,cn 7⟩,⟨⟨182,23,0⟩,⟨198,25,0⟩,cn 5,cn 5⟩,⟨⟨205,26,0⟩,⟨217,28,0⟩,cn 7,cn 9⟩,⟨⟨267,34,0⟩,⟨281,36,0⟩,cn 2,cn 3⟩,⟨⟨257,32,0⟩,⟨270,34,0⟩,cn 4,cn 5⟩,⟨⟨294,37,0⟩,⟨305,39,0⟩,cn 4,cn 5⟩,⟨⟨237,30,0⟩,⟨252,32,0⟩,cn 1,cn 1⟩,⟨⟨63,8,0⟩,⟨76,10,0⟩,cn 6,cn 10⟩,⟨⟨48,6,0⟩,⟨56,7,0⟩,cn 1,cn 5⟩,⟨⟨302,38,0⟩,⟨313,40,0⟩,cn 2,cn 4⟩,⟨⟨312,39,0⟩,⟨322,41,0⟩,cn 0,cn 1⟩,⟨⟨289,36,0⟩,⟨299,38,0⟩,cn 5,cn 6⟩,⟨⟨300,38,0⟩,⟨308,39,0⟩,cn 3,cn 4⟩,⟨⟨217,27,0⟩,⟨234,30,0⟩,cn 5,cn 5⟩,⟨⟨212,27,0⟩,⟨227,29,0⟩,cn 6,cn 6⟩,⟨⟨198,25,0⟩,⟨213,27,0⟩,cn 2,cn 2⟩,⟨⟨188,24,0⟩,⟨196,25,0⟩,cn 3,cn 7⟩,⟨⟨166,21,0⟩,⟨179,23,0⟩,cn 0,cn 3⟩,⟨⟨88,11,0⟩,⟨101,13,0⟩,cn 1,cn 4⟩,⟨⟨334,42,0⟩,⟨343,44,0⟩,cn 3,cn 5⟩,⟨⟨197,25,0⟩,⟨206,26,0⟩,cn 1,cn 3⟩,⟨⟨220,28,0⟩,⟨228,29,0⟩,cn 4,cn 6⟩,⟨⟨212,27,0⟩,⟨219,28,0⟩,cn 6,cn 8⟩,⟨⟨118,15,0⟩,⟨135,17,0⟩,cn 3,cn 4⟩,⟨⟨150,19,0⟩,⟨165,21,0⟩,cn 3,cn 4⟩,⟨⟨120,15,0⟩,⟨134,17,0⟩,cn 2,cn 3⟩,⟨⟨261,33,0⟩,⟨275,35,0⟩,cn 3,cn 4⟩,⟨⟨194,24,0⟩,⟨206,26,0⟩,cn 2,cn 3⟩,⟨⟨279,35,0⟩,⟨290,37,0⟩,cn 7,cn 8⟩,⟨⟨317,40,0⟩,⟨327,42,0⟩,cn 7,cn 8⟩,⟨⟨333,42,0⟩,⟨340,43,0⟩,cn 4,cn 5⟩,⟨⟨324,41,0⟩,⟨330,42,0⟩,cn 6,cn 7⟩,⟨⟨190,24,0⟩,⟨204,26,0⟩,cn 3,cn 3⟩,⟨⟨87,11,0⟩,⟨94,12,0⟩,cn 1,cn 6⟩,⟨⟨182,23,0⟩,⟨191,24,0⟩,cn 4,cn 8⟩,⟨⟨58,7,0⟩,⟨71,9,0⟩,cn 0,cn 3⟩,⟨⟨133,17,0⟩,⟨142,18,0⟩,cn 7,cn 10⟩,⟨⟨158,20,0⟩,⟨165,21,0⟩,cn 2,cn 5⟩,⟨⟨191,24,0⟩,⟨204,26,0⟩,cn 2,cn 4⟩,⟨⟨238,30,0⟩,⟨251,32,0⟩,cn 0,cn 2⟩,⟨⟨243,31,0⟩,⟨251,32,0⟩,cn 7,cn 9⟩,⟨⟨270,34,0⟩,⟨284,36,0⟩,cn 1,cn 2⟩,⟨⟨89,11,0⟩,⟨102,13,0⟩,cn 1,cn 2⟩,⟨⟨326,41,0⟩,⟨336,43,0⟩,cn 5,cn 6⟩,⟨⟨335,42,0⟩,⟨345,44,0⟩,cn 3,cn 4⟩,⟨⟨167,21,0⟩,⟨187,24,0⟩,cn 0,cn 0⟩,⟨⟨141,18,0⟩,⟨156,20,0⟩,cn 6,cn 6⟩,⟨⟨245,31,0⟩,⟨258,33,0⟩,cn 7,cn 7⟩,⟨⟨260,33,0⟩,⟨273,35,0⟩,cn 4,cn 4⟩,⟨⟨269,34,0⟩,⟨282,36,0⟩,cn 2,cn 2⟩,⟨⟨110,14,0⟩,⟨117,15,0⟩,cn 4,cn 9⟩,⟨⟨173,22,0⟩,⟨181,23,0⟩,cn 6,cn 10⟩,⟨⟨111,14,0⟩,⟨124,16,0⟩,cn 4,cn 7⟩,⟨⟨150,19,0⟩,⟨164,21,0⟩,cn 3,cn 5⟩,⟨⟨214,27,0⟩,⟨227,29,0⟩,cn 5,cn 7⟩,⟨⟨223,28,0⟩,⟨234,30,0⟩,cn 3,cn 5⟩,⟨⟨229,29,0⟩,⟨238,30,0⟩,cn 2,cn 4⟩,⟨⟨261,33,0⟩,⟨270,34,0⟩,cn 3,cn 5⟩,⟨⟨357,45,0⟩,⟨363,46,0⟩,cn 6,cn 8⟩,⟨⟨81,10,0⟩,⟨94,12,0⟩,cn 3,cn 4⟩,⟨⟨341,43,0⟩,⟨351,45,0⟩,cn 2,cn 3⟩,⟨⟨344,43,0⟩,⟨354,45,0⟩,cn 1,cn 2⟩,⟨⟨251,32,0⟩,⟨260,33,0⟩,cn 6,cn 7⟩,⟨⟨247,31,0⟩,⟨265,34,0⟩,cn 6,cn 6⟩,⟨⟨241,30,0⟩,⟨258,33,0⟩,cn 0,cn 0⟩,⟨⟨111,14,0⟩,⟨127,16,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨189,24,0⟩,cn 6,cn 6⟩,⟨⟨254,32,0⟩,⟨267,34,0⟩,cn 5,cn 5⟩,⟨⟨232,29,0⟩,⟨244,31,0⟩,cn 2,cn 2⟩,⟨⟨94,12,0⟩,⟨108,14,0⟩,cn 7,cn 10⟩,⟨⟨119,15,0⟩,⟨132,17,0⟩,cn 2,cn 5⟩,⟨⟨142,18,0⟩,⟨155,20,0⟩,cn 5,cn 8⟩,⟨⟨198,25,0⟩,⟨207,26,0⟩,cn 1,cn 4⟩,⟨⟨167,21,0⟩,⟨179,23,0⟩,cn 7,cn 9⟩,⟨⟨246,31,0⟩,⟨258,33,0⟩,cn 6,cn 8⟩,⟨⟨267,34,0⟩,⟨275,35,0⟩,cn 2,cn 4⟩,⟨⟨276,35,0⟩,⟨284,36,0⟩,cn 0,cn 2⟩,⟨⟨299,38,0⟩,⟨307,39,0⟩,cn 3,cn 5⟩,⟨⟨252,32,0⟩,⟨260,33,0⟩,cn 5,cn 7⟩,⟨⟨142,18,0⟩,⟨159,20,0⟩,cn 6,cn 7⟩,⟨⟨103,13,0⟩,⟨117,15,0⟩,cn 5,cn 6⟩,⟨⟨103,13,0⟩,⟨117,15,0⟩,cn 6,cn 7⟩,⟨⟨66,8,0⟩,⟨78,10,0⟩,cn 6,cn 7⟩,⟨⟨350,44,0⟩,⟨359,46,0⟩,cn 0,cn 1⟩,⟨⟨356,45,0⟩,⟨361,46,0⟩,cn 7,cn 8⟩,⟨⟨190,24,0⟩,⟨205,26,0⟩,cn 4,cn 4⟩,⟨⟨104,13,0⟩,⟨118,15,0⟩,cn 6,cn 6⟩,⟨⟨98,12,0⟩,⟨111,14,0⟩,cn 0,cn 0⟩,⟨⟨274,34,0⟩,⟨286,36,0⟩,cn 1,cn 1⟩,⟨⟨264,33,0⟩,⟨276,35,0⟩,cn 3,cn 3⟩,⟨⟨293,37,0⟩,⟨304,39,0⟩,cn 5,cn 5⟩,⟨⟨118,15,0⟩,⟨127,16,0⟩,cn 2,cn 6⟩,⟨⟨50,6,0⟩,⟨62,8,0⟩,cn 2,cn 5⟩,⟨⟨113,14,0⟩,⟨126,16,0⟩,cn 3,cn 5⟩,⟨⟨279,35,0⟩,⟨288,37,0⟩,cn 7,cn 9⟩,⟨⟨258,32,0⟩,⟨266,34,0⟩,cn 4,cn 6⟩,⟨⟨312,39,0⟩,⟨320,41,0⟩,cn 0,cn 2⟩,⟨⟨308,39,0⟩,⟨316,40,0⟩,cn 1,cn 3⟩,⟨⟨290,37,0⟩,⟨298,38,0⟩,cn 5,cn 7⟩,⟨⟨236,30,0⟩,⟨243,31,0⟩,cn 1,cn 3⟩,⟨⟨316,40,0⟩,⟨322,41,0⟩,cn 7,cn 9⟩,⟨⟨322,41,0⟩,⟨328,42,0⟩,cn 6,cn 8⟩,⟨⟨331,42,0⟩,⟨337,43,0⟩,cn 4,cn 6⟩,⟨⟨96,12,0⟩,⟨109,14,0⟩,cn 7,cn 8⟩,⟨⟨360,45,0⟩,⟨366,47,0⟩,cn 6,cn 7⟩,⟨⟨126,16,0⟩,⟨143,18,0⟩,cn 2,cn 2⟩,⟨⟨158,20,0⟩,⟨174,22,0⟩,cn 3,cn 3⟩,⟨⟨322,40,0⟩,⟨335,43,0⟩,cn 6,cn 6⟩,⟨⟨210,26,0⟩,⟨221,28,0⟩,cn 7,cn 7⟩,⟨⟨317,40,0⟩,⟨327,42,0⟩,cn 0,cn 0⟩,⟨⟨328,41,0⟩,⟨337,43,0⟩,cn 5,cn 5⟩,⟨⟨338,42,0⟩,⟨346,44,0⟩,cn 3,cn 3⟩,⟨⟨349,44,0⟩,⟨356,45,0⟩,cn 1,cn 1⟩,⟨⟨159,20,0⟩,⟨171,22,0⟩,cn 1,cn 5⟩,⟨⟨41,5,0⟩,⟨53,7,0⟩,cn 3,cn 7⟩,⟨⟨104,13,0⟩,⟨116,15,0⟩,cn 5,cn 9⟩,⟨⟨25,3,0⟩,⟨38,5,0⟩,cn 7,cn 10⟩,⟨⟨174,22,0⟩,⟨186,24,0⟩,cn 6,cn 9⟩,⟨⟨80,10,0⟩,⟨92,12,0⟩,cn 3,cn 6⟩,⟨⟨221,28,0⟩,⟨228,29,0⟩,cn 4,cn 7⟩,⟨⟨145,18,0⟩,⟨158,20,0⟩,cn 4,cn 6⟩,⟨⟨270,34,0⟩,⟨282,36,0⟩,cn 1,cn 3⟩,⟨⟨293,37,0⟩,⟨302,38,0⟩,cn 4,cn 6⟩,⟨⟨80,10,0⟩,⟨87,11,0⟩,cn 2,cn 4⟩,⟨⟨325,41,0⟩,⟨332,42,0⟩,cn 5,cn 7⟩,⟨⟨363,46,0⟩,⟨368,47,0⟩,cn 5,cn 7⟩,⟨⟨79,10,0⟩,⟨87,11,0⟩,cn 4,cn 5⟩,⟨⟨365,46,0⟩,⟨369,47,0⟩,cn 5,cn 6⟩,⟨⟨102,13,0⟩,⟨119,15,0⟩,cn 7,cn 7⟩,⟨⟨135,17,0⟩,⟨151,19,0⟩,cn 0,cn 0⟩,⟨⟨66,8,0⟩,⟨79,10,0⟩,cn 7,cn 7⟩,⟨⟨90,11,0⟩,⟨103,13,0⟩,cn 2,cn 2⟩,⟨⟨74,9,0⟩,⟨86,11,0⟩,cn 5,cn 5⟩,⟨⟨319,40,0⟩,⟨328,42,0⟩,cn 7,cn 7⟩,⟨⟨352,44,0⟩,⟨360,46,0⟩,cn 0,cn 0⟩,⟨⟨57,7,0⟩,⟨63,8,0⟩,cn 2,cn 2⟩,⟨⟨17,2,0⟩,⟨29,4,0⟩,cn 0,cn 6⟩,⟨⟨191,24,0⟩,⟨202,26,0⟩,cn 2,cn 6⟩,⟨⟨64,8,0⟩,⟨77,10,0⟩,cn 6,cn 9⟩,⟨⟨151,19,0⟩,⟨163,21,0⟩,cn 3,cn 6⟩,⟨⟨189,24,0⟩,⟨197,25,0⟩,cn 3,cn 6⟩,⟨⟨212,27,0⟩,⟨214,27,0⟩,cn 6,cn 9⟩,⟨⟨340,43,0⟩,⟨346,44,0⟩,cn 2,cn 4⟩,⟨⟨354,45,0⟩,⟨359,46,0⟩,cn 7,cn 9⟩,⟨⟨349,44,0⟩,⟨354,45,0⟩,cn 0,cn 2⟩,⟨⟨346,44,0⟩,⟨349,44,0⟩,cn 1,cn 3⟩,⟨⟨371,47,0⟩,⟨375,48,0⟩,cn 4,cn 5⟩,⟨⟨343,43,0⟩,⟨352,45,0⟩,cn 2,cn 2⟩,⟨⟨366,46,0⟩,⟨374,48,0⟩,cn 5,cn 5⟩,⟨⟨87,11,0⟩,⟨95,12,0⟩,cn 3,cn 3⟩,⟨⟨40,5,0⟩,⟨47,6,0⟩,cn 3,cn 8⟩,⟨⟨16,2,0⟩,⟨30,4,0⟩,cn 1,cn 5⟩,⟨⟨136,17,0⟩,⟨147,19,0⟩,cn 6,cn 10⟩,⟨⟨24,3,0⟩,⟨31,4,0⟩,cn 6,cn 10⟩,⟨⟨180,23,0⟩,⟨187,24,0⟩,cn 5,cn 9⟩,⟨⟨183,23,0⟩,⟨194,25,0⟩,cn 4,cn 7⟩,⟨⟨62,8,0⟩,⟨69,9,0⟩,cn 7,cn 10⟩,⟨⟨181,23,0⟩,⟨188,24,0⟩,cn 5,cn 8⟩,⟨⟨206,26,0⟩,⟨211,27,0⟩,cn 7,cn 10⟩,⟨⟨230,29,0⟩,⟨235,30,0⟩,cn 2,cn 5⟩,⟨⟨253,32,0⟩,⟨258,33,0⟩,cn 5,cn 8⟩,⟨⟨244,31,0⟩,⟨246,31,0⟩,cn 7,cn 10⟩,⟨⟨259,33,0⟩,⟨260,33,0⟩,cn 4,cn 7⟩,⟨⟨268,34,0⟩,⟨269,34,0⟩,cn 2,cn 5⟩,⟨⟨236,30,0⟩,⟨237,30,0⟩,cn 1,cn 4⟩,⟨⟨251,32,0⟩,⟨251,32,0⟩,cn 6,cn 9⟩,⟨⟨103,13,0⟩,⟨116,15,0⟩,cn 5,cn 7⟩,⟨⟨367,46,0⟩,⟨373,48,0⟩,cn 4,cn 6⟩,⟨⟨372,47,0⟩,⟨377,48,0⟩,cn 3,cn 5⟩,⟨⟨34,4,0⟩,⟨41,5,0⟩,cn 5,cn 6⟩,⟨⟨374,47,0⟩,⟨379,48,0⟩,cn 3,cn 4⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 1,cn 2⟩,⟨⟨36,4,0⟩,⟨47,6,0⟩,cn 6,cn 6⟩,⟨⟨33,4,0⟩,⟨39,5,0⟩,cn 7,cn 7⟩,⟨⟨378,48,0⟩,⟨380,48,0⟩,cn 3,cn 3⟩,⟨⟨150,19,0⟩,⟨159,20,0⟩,cn 3,cn 7⟩,⟨⟨197,25,0⟩,⟨205,26,0⟩,cn 1,cn 5⟩,⟨⟨141,18,0⟩,⟨149,19,0⟩,cn 5,cn 9⟩,⟨⟨165,21,0⟩,⟨173,22,0⟩,cn 0,cn 4⟩,⟨⟨39,5,0⟩,⟨46,6,0⟩,cn 4,cn 8⟩,⟨⟨86,11,0⟩,⟨93,12,0⟩,cn 2,cn 6⟩,⟨⟨157,20,0⟩,⟨164,21,0⟩,cn 2,cn 6⟩,⟨⟨134,17,0⟩,⟨134,17,0⟩,cn 7,cn 11⟩,⟨⟨168,21,0⟩,⟨179,23,0⟩,cn 7,cn 10⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 4,cn 7⟩,⟨⟨24,3,0⟩,⟨31,4,0⟩,cn 0,cn 3⟩,⟨⟨41,5,0⟩,⟨48,6,0⟩,cn 6,cn 9⟩,⟨⟨103,13,0⟩,⟨110,14,0⟩,cn 6,cn 9⟩,⟨⟨47,6,0⟩,⟨54,7,0⟩,cn 3,cn 6⟩,⟨⟨196,25,0⟩,⟨203,26,0⟩,cn 2,cn 5⟩,⟨⟨285,36,0⟩,⟨289,37,0⟩,cn 6,cn 9⟩,⟨⟨262,33,0⟩,⟨266,34,0⟩,cn 3,cn 6⟩,⟨⟨215,27,0⟩,⟨219,28,0⟩,cn 5,cn 8⟩,⟨⟨277,35,0⟩,⟨279,35,0⟩,cn 0,cn 3⟩,⟨⟨282,36,0⟩,⟨283,36,0⟩,cn 7,cn 10⟩,⟨⟨291,37,0⟩,⟨292,37,0⟩,cn 5,cn 8⟩,⟨⟨205,26,0⟩,⟨205,26,0⟩,cn 0,cn 3⟩,⟨⟨228,29,0⟩,⟨228,29,0⟩,cn 3,cn 6⟩,⟨⟨275,35,0⟩,⟨275,35,0⟩,cn 1,cn 4⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 7,cn 9⟩,⟨⟨379,48,0⟩,⟨379,48,0⟩,cn 2,cn 4⟩,⟨⟨92,11,0⟩,⟨95,12,0⟩,cn 4,cn 5⟩,⟨⟨208,26,0⟩,⟨210,26,0⟩,cn 2,cn 3⟩,⟨⟨380,48,0⟩,⟨382,48,0⟩,cn 2,cn 3⟩,⟨⟨222,28,0⟩,⟨223,28,0⟩,cn 7,cn 8⟩,⟨⟨214,27,0⟩,⟨215,27,0⟩,cn 1,cn 2⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 6,cn 7⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 5,cn 5⟩,⟨⟨222,28,0⟩,⟨222,28,0⟩,cn 0,cn 0⟩,⟨⟨383,48,0⟩,⟨383,48,0⟩,cn 2,cn 2⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem encO : enclosed d.m d.O zO :=
  packed 1603 0x3ae33a32a32a3222ca3222ca2d227e2ca31e27e2762222d227e27622216a1d227e27622216a1d22be1cf27622216a1d229b1cf24317722216a1d22be1cf2c31772c717316a1d229b1cf2431772cf17323f1331d22be1cf2c31772c71732bb1330cf0fb29b1cf2431772cf17323f1330cf0fb23b12f2421762ce17223e1320ce0fa23a12e22e0fe2961762c61722ba1320ce0fa21a12e2720fe2160f60aa1722ba1320ce0fa21a12e2720fe2160f62120ab05620623e1320ce0fa23a12e22e0fe2960f62370ab05707e07e0b21320ce0fa21a12e2720fe2160f62120ab20305707e0a61b60960ce0fa23a12e22e0fe2960f62370ab05705707f0a60b20961ea0ae0fa21a12e2720fe2160f62120ab20305720707f0b21b626a0ae20a08222e0fe2960f62370ab05705707f07f0a70b30971ea0ae08205e0f203b03b0fe2160f62120ab20305720707f0a70b31b70970ae20a05e0f21fa03b1b308f0f62120ab20305720707f0a70b31b709726b0af08205e1fa03b1b31272670eb1672370ab05705707f07f0a70b30970971eb0af08305e0f203b1e312714708f14309307705620607e0a60b21b609626a0ae20a08205e0f203a1b226608e1ae0ea1660761ba1aa04e0a60b20960961ea0ae08208205e0f203b03b1e314608e0ea14209218e07613e04e06709b00e0b21b609626a0ae20a08205e0f21fa03b1b312708e1ae1660921fe0761ba04e12211f04b1620061ea0ae08208205e0f203b03b1e312714708f1e714209207617e17a13e04e09b04b00f00f0060ba03e20a38e05e37a1fa38a1b338726739b1af30f1671fe30a3021aa31612230620f3132ff15f25e0da2b602f08205e0f21fa03b1b312726708f1af0eb1670930761ba1aa04e12206711f00f16315f00715a05208a0231a305e0f203b03b1e312714708f1e70eb14309318f17e17a04e18306709b04b00f06b0070b703e00b00b0bf11b0331e212614608e1e60ea14209218e07617e17a13e18206604a19200e00e06a0b606e03e23200a0be0ee1d601a06218a03b03b1e312714708f1e70eb14309318f07717f13e04e06709b04b19300f00700706f0bb05202f0231030c301b08703614608e1e60ea14209218e07617e17a13e04e18309a04a00e00e06a0060060ba03e05200b02210203208610a0720360121371ae30e16637e1fe30a1ba3021aa31612230611f20e3122fe15e3960d625e0da2b62fa02f1a20c22b210a2ea2561a60020c71160ea1660921fe0761ba17a1aa04e12206711f04b00e16215e0060d606e15a05208a02f02311a01a01a0722561a60130020030e22ae14209218e07617e17a13e04e18306709b04b19300e06a0060b606e0ba03e00b00b0230bf0320860620361a601301322a00304226202a0761ba17a1aa04e12206711f04b20f00f16306b0060d615a03e0da05208a0230d311b03301a0720360130c70030030420e302a19e01e01e13e04e18306709b04b19300f00f06b0070070b70ba03e05200b00b02f02310303301b0870721370130031170e304313a02b01e1120470470e704e12206711f04b20f00f16306b15f0070d706f03e0da08a00b02f0230d30330c301b0630360130c70031171570431be02b01e11201701719b07b13e04e18306709b04b19300f00f06b0070070b70ba03e05200b00b02f02310303301b0870721370130031170e304313a02b01e1120470470e71ef07b04e12206711f04b20f00f16306b15f0070d706f03e0da08a00b02f0230d30330c301b0630360130c70031171570431be02b01e11201701719b07b15307b18306709b04b19300f00f06b0070070b706f0bb23205200b02f0230bf0ef1d701b06318b14e01300322b15704302b01e13b2870170172270df1871c31871c309a04a19200e00e06a0060060b606e0ba03e23200a00a0220be0ee10203208606207203601200200204226202a13a28601e0460160e60de07a1da1c61da1c628200e06a0060060b606e0ba03e23205200b00b02f0be0ee0321d601a08606203614e01301300204204213a01e01e2872260470de1f607a1861c61df05b1df05b05b28e00e16206a15e0060d606e15a03e0da05208a00b0220d211a0320c201a01a0720361a60130020e215602a19e01e01e0160470e619a1f607a31a21e19621e19605b12a16e0060060b606e0ba03e23205200b00b02f0230bf10203201a08606218a0721370130030030e202a02a01e1120470470de2271ee1521c21da21e05b12b05b12b28f2d629227a0060d606e15a03e0da05208a00b02f0230d30ef0320c201a06210a0720360130c700300315602a19e01e1120170170de0e707a15231a1c619612b0cb12b0cb10716e0260261ca25e3b23c300b08a3b70bf3ab1a31a31d72a70872a610a10a13701301314e22b2470432471be2872e22270170df0171ee18728214a14a24e05b0cb3a716f10710725a02602609e09e0d625e15a3820da2b608a2fa02f3930d31a311b0c22b22ee10a2f60362560c70c72471172ae19e19e11235a0170171f619b15214a14a24e1960cb0cb0cb0cb26f25a02602609e2aa10f06e15a03e0da05208a00b02f0230d30ef11b03301a01a10a07203614e1a60030031170e32621be01e0470170170e707a0df1c214a24e21e05b10710710726f16f27a1ca02609e09e10f2f200b00b02f0230bf0ef1030331d701b08706318b03614e01301300300300304304302b13b01e0470170df1f707b1872821db1df05b12b28f16f29302729302702728a10f10f29f1f31f30a30a305208a00b02f0230d30ef11b0330c301b01b0630720361a60130c70030030e315726302b01e0470170e719b1f707b1c61c321e19605b12b26f27b0270270270271ca10f39e32f0a324b0a30a332702e0220be0ee1020321d601a08606218a07203613601200200200222a0e202a02a1be01e0462260e61ee1521c21da1de28205a0ca1062d627a0261ca0261ca28a09d29e32e0a20a224a24a2da3363ba1a23423762a62b20c22ee10a2f62ea25614e35e0c634a2461163562ae33e19e3462e211201619a1ee15214a24e36e05a1960ca10635225a0262aa09e2aa09e2f210e1f20a237224a36a2da34e2522e636608606218a07203614e13701301300300300322b04204202a13a1be01e01e0470170e70df07a1da1c61df05b12b28f16e2d72920261ca28a10f29f1f329f1f30a30a23323263362522522522e62a32a32de3623c633a3a22d231e16a16a29b2432c323f0cf23b21b22f2360562020a60a61ea08205e05e1471e71af18f1ff17f09a11e0060b60d600b0d310311b13618b00215602a13a04701718715314b1871de16e25a26e28a09e09e10f3333bf2de2a2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO0 : apartBoxes d.m [⟨cn 0,cn 0,cn 4,cn 4⟩,⟨⟨8,1,0⟩,⟨15,2,0⟩,cn 0,cn 3⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨16,2,0⟩,⟨16,2,0⟩,cn 6,cn 7⟩,⟨⟨17,2,0⟩,⟨23,3,0⟩,cn 7,cn 7⟩,⟨⟨31,4,0⟩,⟨31,4,0⟩,cn 4,cn 5⟩,⟨⟨32,4,0⟩,⟨32,4,0⟩,cn 3,cn 5⟩,⟨⟨33,4,0⟩,⟨33,4,0⟩,cn 6,cn 6⟩,⟨⟨33,4,0⟩,⟨38,5,0⟩,cn 3,cn 4⟩,⟨⟨39,5,0⟩,⟨39,5,0⟩,cn 3,cn 3⟩,⟨⟨40,5,0⟩,⟨41,5,0⟩,cn 1,cn 2⟩,⟨⟨42,5,0⟩,⟨47,6,0⟩,cn 2,cn 2⟩,⟨⟨50,6,0⟩,⟨56,7,0⟩,cn 0,cn 0⟩,⟨⟨54,7,0⟩,⟨54,7,0⟩,cn 7,cn 7⟩,⟨⟨55,7,0⟩,⟨55,7,0⟩,cn 6,cn 7⟩,⟨⟨56,7,0⟩,⟨57,7,0⟩,cn 6,cn 6⟩,⟨⟨58,7,0⟩,⟨61,8,0⟩,cn 6,cn 7⟩,⟨⟨62,8,0⟩,⟨62,8,0⟩,cn 6,cn 6⟩,⟨⟨63,8,0⟩,⟨70,9,0⟩,cn 4,cn 5⟩,⟨⟨72,9,0⟩,⟨77,10,0⟩,cn 3,cn 3⟩,⟨⟨78,10,0⟩,⟨78,10,0⟩,cn 2,cn 3⟩,⟨⟨79,10,0⟩,⟨79,10,0⟩,cn 1,cn 3⟩,⟨⟨80,10,0⟩,⟨86,11,0⟩,cn 1,cn 1⟩,⟨⟨86,11,0⟩,⟨93,12,0⟩,cn 7,cn 7⟩] zO :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO24 : apartBoxes d.m [⟨⟨87,11,0⟩,⟨94,12,0⟩,cn 0,cn 0⟩,⟨⟨95,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨101,13,0⟩,cn 5,cn 6⟩,⟨⟨102,13,0⟩,⟨102,13,0⟩,cn 4,cn 6⟩,⟨⟨103,13,0⟩,⟨109,14,0⟩,cn 4,cn 4⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨117,15,0⟩,cn 2,cn 2⟩,⟨⟨119,15,0⟩,⟨126,16,0⟩,cn 0,cn 1⟩,⟨⟨125,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨132,17,0⟩,cn 6,cn 7⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨140,18,0⟩,cn 5,cn 5⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨148,19,0⟩,cn 3,cn 3⟩,⟨⟨149,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨156,20,0⟩,cn 1,cn 2⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨171,22,0⟩,cn 6,cn 6⟩,⟨⟨172,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩] zO :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO48 : apartBoxes d.m [⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩,⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩] zO :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loO : apartBoxes d.m d.I zO :=
  loO0.append (loO24.append (loO48))

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO0 : apartBoxes d.m [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩,⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩,⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩,⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩] (d.fall zO) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO24 : apartBoxes d.m [⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩,⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩,⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩] (d.fall zO) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO48 : apartBoxes d.m [⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩,⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩] (d.fall zO) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO72 : apartBoxes d.m [⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩] (d.fall zO) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiO : apartBoxes d.m d.C (d.fall zO) :=
  hiO0.append (hiO24.append (hiO48.append (hiO72)))

def zE : List Box := [⟨⟨201,25,0⟩,⟨221,28,0⟩,cn 0,cn 1⟩,⟨⟨147,19,0⟩,⟨165,21,0⟩,cn 4,cn 5⟩,⟨⟨188,24,0⟩,⟨202,26,0⟩,cn 3,cn 4⟩,⟨⟨183,23,0⟩,⟨196,25,0⟩,cn 4,cn 5⟩,⟨⟨193,24,0⟩,⟨206,26,0⟩,cn 2,cn 3⟩,⟨⟨197,25,0⟩,⟨211,27,0⟩,cn 1,cn 2⟩,⟨⟨115,15,0⟩,⟨133,17,0⟩,cn 3,cn 4⟩,⟨⟨177,22,0⟩,⟨193,25,0⟩,cn 5,cn 6⟩,⟨⟨205,26,0⟩,⟨219,28,0⟩,cn 7,cn 8⟩,⟨⟨276,35,0⟩,⟨290,37,0⟩,cn 0,cn 1⟩,⟨⟨213,27,0⟩,⟨225,29,0⟩,cn 6,cn 7⟩,⟨⟨175,22,0⟩,⟨187,24,0⟩,cn 6,cn 7⟩,⟨⟨215,27,0⟩,⟨228,29,0⟩,cn 5,cn 6⟩,⟨⟨220,28,0⟩,⟨234,30,0⟩,cn 4,cn 5⟩,⟨⟨170,22,0⟩,⟨181,23,0⟩,cn 7,cn 8⟩,⟨⟨165,21,0⟩,⟨179,23,0⟩,cn 0,cn 1⟩,⟨⟨224,28,0⟩,⟨238,30,0⟩,cn 3,cn 4⟩,⟨⟨229,29,0⟩,⟨243,31,0⟩,cn 2,cn 3⟩,⟨⟨161,20,0⟩,⟨174,22,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨170,22,0⟩,cn 2,cn 3⟩,⟨⟨235,30,0⟩,⟨249,32,0⟩,cn 1,cn 2⟩,⟨⟨150,19,0⟩,⟨164,21,0⟩,cn 3,cn 4⟩,⟨⟨238,30,0⟩,⟨252,32,0⟩,cn 0,cn 1⟩,⟨⟨243,31,0⟩,⟨253,32,0⟩,cn 7,cn 8⟩,⟨⟨294,37,0⟩,⟨305,39,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨155,20,0⟩,cn 5,cn 6⟩,⟨⟨251,32,0⟩,⟨260,33,0⟩,cn 6,cn 7⟩,⟨⟨83,11,0⟩,⟨101,13,0⟩,cn 2,cn 3⟩,⟨⟨252,32,0⟩,⟨266,34,0⟩,cn 5,cn 6⟩,⟨⟨140,18,0⟩,⟨156,20,0⟩,cn 6,cn 7⟩,⟨⟨303,38,0⟩,⟨314,40,0⟩,cn 2,cn 3⟩,⟨⟨257,32,0⟩,⟨270,34,0⟩,cn 4,cn 5⟩,⟨⟨132,17,0⟩,⟨146,19,0⟩,cn 7,cn 8⟩,⟨⟨308,39,0⟩,⟨320,41,0⟩,cn 1,cn 2⟩,⟨⟨127,16,0⟩,⟨142,18,0⟩,cn 0,cn 1⟩,⟨⟨261,33,0⟩,⟨275,35,0⟩,cn 3,cn 4⟩,⟨⟨267,34,0⟩,⟨281,36,0⟩,cn 2,cn 3⟩,⟨⟨124,16,0⟩,⟨138,18,0⟩,cn 1,cn 2⟩,⟨⟨119,15,0⟩,⟨132,17,0⟩,cn 2,cn 3⟩,⟨⟨270,34,0⟩,⟨284,36,0⟩,cn 1,cn 2⟩,⟨⟨109,14,0⟩,⟨123,16,0⟩,cn 4,cn 5⟩,⟨⟨279,35,0⟩,⟨290,37,0⟩,cn 7,cn 8⟩,⟨⟨196,25,0⟩,⟨213,27,0⟩,cn 2,cn 2⟩,⟨⟨190,24,0⟩,⟨203,26,0⟩,cn 3,cn 3⟩,⟨⟨187,24,0⟩,⟨204,26,0⟩,cn 4,cn 4⟩,⟨⟨181,23,0⟩,⟨198,25,0⟩,cn 5,cn 5⟩,⟨⟨200,25,0⟩,⟨212,27,0⟩,cn 1,cn 1⟩,⟨⟨286,36,0⟩,⟨296,38,0⟩,cn 6,cn 7⟩,⟨⟨173,22,0⟩,⟨189,24,0⟩,cn 6,cn 6⟩,⟨⟨103,13,0⟩,⟨120,16,0⟩,cn 5,cn 6⟩,⟨⟨289,36,0⟩,⟨299,38,0⟩,cn 5,cn 6⟩,⟨⟨209,26,0⟩,⟨221,28,0⟩,cn 7,cn 7⟩,⟨⟨172,22,0⟩,⟨187,24,0⟩,cn 7,cn 7⟩,⟨⟨211,27,0⟩,⟨226,29,0⟩,cn 6,cn 6⟩,⟨⟨102,13,0⟩,⟨114,15,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨185,24,0⟩,cn 0,cn 0⟩,⟨⟨217,27,0⟩,⟨232,30,0⟩,cn 5,cn 5⟩,⟨⟨222,28,0⟩,⟨235,30,0⟩,cn 4,cn 4⟩,⟨⟨211,27,0⟩,⟨219,28,0⟩,cn 6,cn 8⟩,⟨⟨97,12,0⟩,⟨108,14,0⟩,cn 7,cn 8⟩,⟨⟨299,38,0⟩,⟨308,39,0⟩,cn 3,cn 4⟩,⟨⟨228,29,0⟩,⟨241,31,0⟩,cn 3,cn 3⟩,⟨⟨164,21,0⟩,⟨177,23,0⟩,cn 1,cn 1⟩,⟨⟨191,24,0⟩,⟨202,26,0⟩,cn 2,cn 6⟩,⟨⟨173,22,0⟩,⟨184,24,0⟩,cn 6,cn 8⟩,⟨⟨92,12,0⟩,⟨106,14,0⟩,cn 0,cn 1⟩,⟨⟨188,24,0⟩,⟨196,25,0⟩,cn 3,cn 7⟩,⟨⟨158,20,0⟩,⟨173,22,0⟩,cn 2,cn 2⟩,⟨⟨232,29,0⟩,⟨244,31,0⟩,cn 2,cn 2⟩,⟨⟨302,38,0⟩,⟨313,40,0⟩,cn 2,cn 4⟩,⟨⟨205,26,0⟩,⟨216,28,0⟩,cn 7,cn 9⟩,⟨⟨155,20,0⟩,⟨172,22,0⟩,cn 3,cn 3⟩,⟨⟨237,30,0⟩,⟨250,32,0⟩,cn 1,cn 1⟩,⟨⟨87,11,0⟩,⟨100,13,0⟩,cn 1,cn 2⟩,⟨⟨182,23,0⟩,⟨193,25,0⟩,cn 4,cn 6⟩,⟨⟨241,30,0⟩,⟨258,33,0⟩,cn 0,cn 0⟩,⟨⟨200,25,0⟩,⟨211,27,0⟩,cn 0,cn 2⟩,⟨⟨197,25,0⟩,⟨206,26,0⟩,cn 1,cn 3⟩,⟨⟨143,18,0⟩,⟨161,20,0⟩,cn 5,cn 5⟩,⟨⟨179,23,0⟩,⟨187,24,0⟩,cn 5,cn 9⟩,⟨⟨245,31,0⟩,⟨258,33,0⟩,cn 7,cn 7⟩,⟨⟨77,10,0⟩,⟨91,12,0⟩,cn 3,cn 4⟩,⟨⟨214,27,0⟩,⟨225,29,0⟩,cn 5,cn 7⟩,⟨⟨312,39,0⟩,⟨322,41,0⟩,cn 0,cn 1⟩,⟨⟨138,18,0⟩,⟨153,20,0⟩,cn 6,cn 6⟩,⟨⟨167,21,0⟩,⟨178,23,0⟩,cn 7,cn 9⟩,⟨⟨220,28,0⟩,⟨228,29,0⟩,cn 4,cn 6⟩,⟨⟨74,10,0⟩,⟨86,11,0⟩,cn 4,cn 5⟩,⟨⟨317,40,0⟩,⟨327,42,0⟩,cn 7,cn 8⟩,⟨⟨247,31,0⟩,⟨264,34,0⟩,cn 6,cn 6⟩,⟨⟨135,17,0⟩,⟨149,19,0⟩,cn 7,cn 7⟩,⟨⟨132,17,0⟩,⟨149,19,0⟩,cn 0,cn 0⟩,⟨⟨254,32,0⟩,⟨267,34,0⟩,cn 5,cn 5⟩,⟨⟨159,20,0⟩,⟨170,22,0⟩,cn 1,cn 5⟩,⟨⟨156,20,0⟩,⟨164,21,0⟩,cn 2,cn 6⟩,⟨⟨223,28,0⟩,⟨234,30,0⟩,cn 3,cn 5⟩,⟨⟨165,21,0⟩,⟨174,22,0⟩,cn 0,cn 2⟩,⟨⟨260,33,0⟩,⟨273,35,0⟩,cn 4,cn 4⟩,⟨⟨246,31,0⟩,⟨257,33,0⟩,cn 6,cn 8⟩,⟨⟨229,29,0⟩,⟨238,30,0⟩,cn 2,cn 4⟩,⟨⟨324,41,0⟩,⟨330,42,0⟩,cn 6,cn 7⟩,⟨⟨126,16,0⟩,⟨139,18,0⟩,cn 1,cn 1⟩,⟨⟨123,16,0⟩,⟨140,18,0⟩,cn 2,cn 2⟩,⟨⟨264,33,0⟩,⟨276,35,0⟩,cn 3,cn 3⟩,⟨⟨150,19,0⟩,⟨161,21,0⟩,cn 3,cn 5⟩,⟨⟨135,17,0⟩,⟨146,19,0⟩,cn 6,cn 8⟩,⟨⟨243,31,0⟩,⟨251,32,0⟩,cn 7,cn 9⟩,⟨⟨68,9,0⟩,⟨82,11,0⟩,cn 5,cn 6⟩,⟨⟨269,34,0⟩,⟨282,36,0⟩,cn 2,cn 2⟩,⟨⟨238,30,0⟩,⟨249,32,0⟩,cn 0,cn 2⟩,⟨⟨132,17,0⟩,⟨142,18,0⟩,cn 7,cn 10⟩,⟨⟨145,18,0⟩,⟨155,20,0⟩,cn 4,cn 6⟩,⟨⟨235,30,0⟩,⟨243,31,0⟩,cn 1,cn 3⟩,⟨⟨326,41,0⟩,⟨336,43,0⟩,cn 5,cn 6⟩,⟨⟨114,15,0⟩,⟨126,16,0⟩,cn 4,cn 4⟩,⟨⟨274,34,0⟩,⟨286,36,0⟩,cn 1,cn 1⟩,⟨⟨65,8,0⟩,⟨77,10,0⟩,cn 6,cn 7⟩,⟨⟨108,14,0⟩,⟨125,16,0⟩,cn 5,cn 5⟩,⟨⟨127,16,0⟩,⟨138,18,0⟩,cn 0,cn 4⟩,⟨⟨252,32,0⟩,⟨260,33,0⟩,cn 5,cn 7⟩,⟨⟨332,42,0⟩,⟨340,43,0⟩,cn 4,cn 5⟩,⟨⟨100,13,0⟩,⟨115,15,0⟩,cn 6,cn 6⟩,⟨⟨141,18,0⟩,⟨152,20,0⟩,cn 5,cn 7⟩,⟨⟨261,33,0⟩,⟨270,34,0⟩,cn 3,cn 5⟩,⟨⟨334,42,0⟩,⟨343,44,0⟩,cn 3,cn 5⟩,⟨⟨54,7,0⟩,⟨68,9,0⟩,cn 0,cn 1⟩,⟨⟨59,8,0⟩,⟨73,10,0⟩,cn 7,cn 8⟩,⟨⟨99,13,0⟩,⟨116,15,0⟩,cn 7,cn 7⟩,⟨⟨283,36,0⟩,⟨291,37,0⟩,cn 7,cn 7⟩,⟨⟨257,32,0⟩,⟨266,34,0⟩,cn 4,cn 6⟩,⟨⟨94,12,0⟩,⟨111,14,0⟩,cn 0,cn 0⟩,⟨⟨284,36,0⟩,⟨292,37,0⟩,cn 6,cn 8⟩,⟨⟨335,42,0⟩,⟨345,44,0⟩,cn 3,cn 4⟩,⟨⟨285,36,0⟩,⟨297,38,0⟩,cn 6,cn 6⟩,⟨⟨118,15,0⟩,⟨129,17,0⟩,cn 2,cn 4⟩,⟨⟨267,34,0⟩,⟨275,35,0⟩,cn 2,cn 4⟩,⟨⟨91,12,0⟩,⟨108,14,0⟩,cn 1,cn 1⟩,⟨⟨292,37,0⟩,⟨304,39,0⟩,cn 5,cn 5⟩,⟨⟨124,16,0⟩,⟨132,17,0⟩,cn 1,cn 5⟩,⟨⟨279,35,0⟩,⟨288,37,0⟩,cn 7,cn 9⟩,⟨⟨100,13,0⟩,⟨109,14,0⟩,cn 6,cn 8⟩,⟨⟨109,14,0⟩,⟨120,16,0⟩,cn 4,cn 6⟩,⟨⟨270,34,0⟩,⟨281,36,0⟩,cn 1,cn 3⟩,⟨⟨113,14,0⟩,⟨123,16,0⟩,cn 3,cn 5⟩,⟨⟨276,35,0⟩,⟨284,36,0⟩,cn 0,cn 2⟩,⟨⟨341,43,0⟩,⟨351,45,0⟩,cn 2,cn 3⟩,⟨⟨104,13,0⟩,⟨114,15,0⟩,cn 5,cn 9⟩,⟨⟨94,12,0⟩,⟨106,14,0⟩,cn 7,cn 10⟩,⟨⟨51,7,0⟩,⟨62,8,0⟩,cn 1,cn 2⟩,⟨⟨290,37,0⟩,⟨298,38,0⟩,cn 5,cn 7⟩,⟨⟨46,6,0⟩,⟨59,8,0⟩,cn 2,cn 3⟩,⟨⟨82,11,0⟩,⟨93,12,0⟩,cn 3,cn 3⟩,⟨⟨344,43,0⟩,⟨354,45,0⟩,cn 1,cn 2⟩,⟨⟨293,37,0⟩,⟨302,38,0⟩,cn 4,cn 6⟩,⟨⟨299,38,0⟩,⟨307,39,0⟩,cn 3,cn 5⟩,⟨⟨76,10,0⟩,⟨91,12,0⟩,cn 4,cn 4⟩,⟨⟨316,40,0⟩,⟨328,42,0⟩,cn 0,cn 0⟩,⟨⟨92,12,0⟩,⟨100,13,0⟩,cn 0,cn 4⟩,⟨⟨42,6,0⟩,⟨54,7,0⟩,cn 3,cn 4⟩,⟨⟨70,9,0⟩,⟨83,11,0⟩,cn 5,cn 5⟩,⟨⟨62,8,0⟩,⟨73,10,0⟩,cn 6,cn 10⟩,⟨⟨319,40,0⟩,⟨328,42,0⟩,cn 7,cn 7⟩,⟨⟨81,10,0⟩,⟨91,12,0⟩,cn 2,cn 4⟩,⟨⟨36,5,0⟩,⟨50,7,0⟩,cn 4,cn 5⟩,⟨⟨350,44,0⟩,⟨359,46,0⟩,cn 0,cn 1⟩,⟨⟨356,45,0⟩,⟨361,46,0⟩,cn 7,cn 8⟩,⟨⟨321,40,0⟩,⟨335,43,0⟩,cn 6,cn 6⟩,⟨⟨65,9,0⟩,⟨78,10,0⟩,cn 6,cn 6⟩,⟨⟨86,11,0⟩,⟨97,13,0⟩,cn 1,cn 3⟩,⟨⟨308,39,0⟩,⟨316,40,0⟩,cn 1,cn 3⟩,⟨⟨316,40,0⟩,⟨322,41,0⟩,cn 7,cn 9⟩,⟨⟨322,41,0⟩,⟨328,42,0⟩,cn 6,cn 8⟩,⟨⟨59,8,0⟩,⟨76,10,0⟩,cn 0,cn 0⟩,⟨⟨62,8,0⟩,⟨76,10,0⟩,cn 7,cn 7⟩,⟨⟨71,9,0⟩,⟨82,11,0⟩,cn 4,cn 6⟩,⟨⟨77,10,0⟩,⟨88,12,0⟩,cn 3,cn 5⟩,⟨⟨357,45,0⟩,⟨363,46,0⟩,cn 6,cn 8⟩,⟨⟨328,41,0⟩,⟨337,43,0⟩,cn 5,cn 5⟩,⟨⟨312,39,0⟩,⟨320,41,0⟩,cn 0,cn 2⟩,⟨⟨30,4,0⟩,⟨44,6,0⟩,cn 5,cn 6⟩,⟨⟨360,45,0⟩,⟨366,47,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨68,9,0⟩,cn 7,cn 10⟩,⟨⟨325,41,0⟩,⟨332,42,0⟩,cn 5,cn 7⟩,⟨⟨53,7,0⟩,⟨66,9,0⟩,cn 1,cn 1⟩,⟨⟨338,42,0⟩,⟨346,44,0⟩,cn 3,cn 3⟩,⟨⟨68,9,0⟩,⟨76,10,0⟩,cn 5,cn 9⟩,⟨⟨366,46,0⟩,⟨374,48,0⟩,cn 4,cn 6⟩,⟨⟨331,42,0⟩,⟨337,43,0⟩,cn 4,cn 6⟩,⟨⟨363,46,0⟩,⟨368,47,0⟩,cn 5,cn 7⟩,⟨⟨50,7,0⟩,⟨65,8,0⟩,cn 2,cn 2⟩,⟨⟨343,43,0⟩,⟨352,45,0⟩,cn 2,cn 2⟩,⟨⟨29,4,0⟩,⟨38,6,0⟩,cn 6,cn 7⟩,⟨⟨365,46,0⟩,⟨369,47,0⟩,cn 5,cn 6⟩,⟨⟨349,44,0⟩,⟨356,45,0⟩,cn 1,cn 1⟩,⟨⟨54,7,0⟩,⟨65,9,0⟩,cn 0,cn 2⟩,⟨⟨44,6,0⟩,⟨57,8,0⟩,cn 3,cn 3⟩,⟨⟨340,43,0⟩,⟨346,44,0⟩,cn 2,cn 4⟩,⟨⟨41,6,0⟩,⟨53,7,0⟩,cn 4,cn 4⟩,⟨⟨352,44,0⟩,⟨360,46,0⟩,cn 0,cn 0⟩,⟨⟨30,4,0⟩,⟨41,6,0⟩,cn 5,cn 9⟩,⟨⟨49,6,0⟩,⟨59,8,0⟩,cn 1,cn 3⟩,⟨⟨45,6,0⟩,⟨53,8,0⟩,cn 2,cn 4⟩,⟨⟨14,2,0⟩,⟨27,4,0⟩,cn 1,cn 2⟩,⟨⟨23,3,0⟩,⟨35,5,0⟩,cn 7,cn 8⟩,⟨⟨36,5,0⟩,⟨44,6,0⟩,cn 4,cn 8⟩,⟨⟨39,5,0⟩,⟨50,7,0⟩,cn 3,cn 5⟩,⟨⟨354,45,0⟩,⟨359,46,0⟩,cn 7,cn 9⟩,⟨⟨346,44,0⟩,⟨349,44,0⟩,cn 1,cn 3⟩,⟨⟨19,3,0⟩,⟨30,4,0⟩,cn 0,cn 1⟩,⟨⟨371,47,0⟩,⟨375,48,0⟩,cn 4,cn 5⟩,⟨⟨35,5,0⟩,⟨45,6,0⟩,cn 5,cn 5⟩,⟨⟨349,44,0⟩,⟨354,45,0⟩,cn 0,cn 2⟩,⟨⟨26,4,0⟩,⟨43,6,0⟩,cn 7,cn 7⟩,⟨⟨27,4,0⟩,⟨42,6,0⟩,cn 6,cn 6⟩,⟨⟨27,4,0⟩,⟨35,5,0⟩,cn 6,cn 10⟩,⟨⟨12,2,0⟩,⟨21,3,0⟩,cn 2,cn 3⟩,⟨⟨374,47,0⟩,⟨379,48,0⟩,cn 3,cn 4⟩,⟨⟨21,3,0⟩,⟨34,5,0⟩,cn 0,cn 0⟩,⟨⟨8,1,0⟩,⟨18,3,0⟩,cn 2,cn 6⟩,⟨⟨18,3,0⟩,⟨28,4,0⟩,cn 1,cn 1⟩,⟨⟨21,3,0⟩,⟨33,5,0⟩,cn 7,cn 10⟩,⟨⟨198,25,0⟩,⟨207,26,0⟩,cn 1,cn 4⟩,⟨⟨372,47,0⟩,⟨377,48,0⟩,cn 3,cn 5⟩,⟨⟨378,48,0⟩,⟨380,48,0⟩,cn 2,cn 4⟩,⟨⟨54,7,0⟩,⟨63,8,0⟩,cn 0,cn 4⟩,⟨⟨136,17,0⟩,⟨146,19,0⟩,cn 6,cn 10⟩,⟨⟨72,9,0⟩,⟨82,11,0⟩,cn 4,cn 8⟩,⟨⟨86,11,0⟩,⟨95,12,0⟩,cn 1,cn 5⟩,⟨⟨182,23,0⟩,⟨191,24,0⟩,cn 4,cn 8⟩,⟨⟨173,22,0⟩,⟨181,23,0⟩,cn 6,cn 10⟩,⟨⟨166,21,0⟩,⟨179,23,0⟩,cn 0,cn 3⟩,⟨⟨142,18,0⟩,⟨153,20,0⟩,cn 5,cn 8⟩,⟨⟨78,10,0⟩,⟨89,12,0⟩,cn 3,cn 6⟩,⟨⟨174,22,0⟩,⟨185,24,0⟩,cn 6,cn 9⟩,⟨⟨110,14,0⟩,⟨121,16,0⟩,cn 4,cn 7⟩,⟨⟨183,23,0⟩,⟨194,25,0⟩,cn 4,cn 7⟩,⟨⟨168,21,0⟩,⟨179,23,0⟩,cn 7,cn 10⟩,⟨⟨161,20,0⟩,⟨171,22,0⟩,cn 1,cn 4⟩,⟨⟨101,13,0⟩,⟨110,14,0⟩,cn 6,cn 9⟩,⟨⟨107,14,0⟩,⟨115,15,0⟩,cn 5,cn 8⟩,⟨⟨180,23,0⟩,⟨188,24,0⟩,cn 5,cn 8⟩,⟨⟨139,18,0⟩,⟨147,19,0⟩,cn 6,cn 9⟩,⟨⟨148,19,0⟩,⟨156,20,0⟩,cn 4,cn 7⟩,⟨⟨125,16,0⟩,⟨133,17,0⟩,cn 1,cn 4⟩,⟨⟨221,28,0⟩,⟨225,29,0⟩,cn 4,cn 7⟩,⟨⟨17,2,0⟩,⟨24,4,0⟩,cn 0,cn 2⟩,⟨⟨7,1,0⟩,⟨13,3,0⟩,cn 3,cn 4⟩,⟨⟨380,48,0⟩,⟨382,48,0⟩,cn 2,cn 3⟩,⟨⟨40,5,0⟩,⟨50,7,0⟩,cn 3,cn 7⟩,⟨⟨118,15,0⟩,⟨127,16,0⟩,cn 2,cn 6⟩,⟨⟨150,19,0⟩,⟨159,20,0⟩,cn 3,cn 7⟩,⟨⟨13,2,0⟩,⟨21,3,0⟩,cn 1,cn 5⟩,⟨⟨100,13,0⟩,⟨108,14,0⟩,cn 6,cn 10⟩,⟨⟨129,16,0⟩,⟨141,18,0⟩,cn 0,cn 3⟩,⟨⟨151,19,0⟩,⟨162,21,0⟩,cn 3,cn 6⟩,⟨⟨87,11,0⟩,⟨98,13,0⟩,cn 1,cn 4⟩,⟨⟨121,15,0⟩,⟨130,17,0⟩,cn 2,cn 5⟩,⟨⟨116,15,0⟩,⟨124,16,0⟩,cn 3,cn 6⟩,⟨⟨189,24,0⟩,⟨197,25,0⟩,cn 3,cn 6⟩,⟨⟨157,20,0⟩,⟨165,21,0⟩,cn 2,cn 5⟩,⟨⟨195,25,0⟩,⟨203,26,0⟩,cn 2,cn 5⟩,⟨⟨215,27,0⟩,⟨219,28,0⟩,cn 5,cn 8⟩,⟨⟨206,26,0⟩,⟨210,27,0⟩,cn 7,cn 10⟩,⟨⟨212,27,0⟩,⟨214,27,0⟩,cn 6,cn 9⟩,⟨cn 0,⟨6,2,0⟩,cn 4,cn 6⟩,⟨⟨11,2,0⟩,⟨19,3,0⟩,cn 3,cn 3⟩,⟨⟨45,6,0⟩,⟨53,7,0⟩,cn 2,cn 6⟩,⟨⟨83,11,0⟩,⟨91,12,0⟩,cn 2,cn 6⟩,⟨⟨51,7,0⟩,⟨59,8,0⟩,cn 1,cn 5⟩,⟨⟨19,3,0⟩,⟨27,4,0⟩,cn 0,cn 4⟩,⟨⟨147,19,0⟩,⟨155,20,0⟩,cn 4,cn 8⟩,⟨⟨115,15,0⟩,⟨123,16,0⟩,cn 3,cn 7⟩,⟨⟨55,7,0⟩,⟨68,9,0⟩,cn 0,cn 3⟩,⟨⟨93,12,0⟩,⟨106,14,0⟩,cn 0,cn 3⟩,⟨⟨32,4,0⟩,⟨42,6,0⟩,cn 5,cn 8⟩,⟨⟨64,8,0⟩,⟨74,10,0⟩,cn 6,cn 9⟩,⟨⟨69,9,0⟩,⟨78,10,0⟩,cn 5,cn 8⟩,⟨⟨37,5,0⟩,⟨46,6,0⟩,cn 4,cn 7⟩,⟨⟨43,6,0⟩,⟨51,7,0⟩,cn 3,cn 6⟩,⟨⟨84,11,0⟩,⟨92,12,0⟩,cn 2,cn 5⟩,⟨⟨75,10,0⟩,⟨83,11,0⟩,cn 4,cn 7⟩,⟨⟨52,7,0⟩,⟨60,8,0⟩,cn 1,cn 4⟩,⟨⟨253,32,0⟩,⟨257,33,0⟩,cn 5,cn 8⟩,⟨⟨230,29,0⟩,⟨234,30,0⟩,cn 2,cn 5⟩,⟨⟨244,31,0⟩,⟨246,31,0⟩,cn 7,cn 10⟩,⟨⟨250,32,0⟩,⟨251,32,0⟩,cn 6,cn 9⟩,⟨⟨268,34,0⟩,⟨269,34,0⟩,cn 2,cn 5⟩,⟨⟨259,33,0⟩,⟨260,33,0⟩,cn 4,cn 7⟩,⟨⟨236,30,0⟩,⟨237,30,0⟩,cn 1,cn 4⟩,⟨⟨204,26,0⟩,⟨205,26,0⟩,cn 0,cn 3⟩,⟨⟨5,1,0⟩,⟨9,2,0⟩,cn 3,cn 5⟩,⟨⟨4,1,0⟩,⟨7,2,0⟩,cn 4,cn 5⟩,⟨⟨382,48,0⟩,⟨384,48,0⟩,cn 2,cn 2⟩,⟨⟨197,25,0⟩,⟨205,26,0⟩,cn 1,cn 5⟩,⟨⟨165,21,0⟩,⟨173,22,0⟩,cn 0,cn 4⟩,⟨⟨141,18,0⟩,⟨149,19,0⟩,cn 5,cn 9⟩,⟨⟨109,14,0⟩,⟨117,15,0⟩,cn 4,cn 8⟩,⟨⟨77,10,0⟩,⟨85,11,0⟩,cn 3,cn 7⟩,⟨⟨47,6,0⟩,⟨57,8,0⟩,cn 2,cn 5⟩,⟨⟨15,2,0⟩,⟨25,4,0⟩,cn 1,cn 4⟩,⟨⟨21,3,0⟩,⟨31,4,0⟩,cn 0,cn 3⟩,⟨⟨29,4,0⟩,⟨36,5,0⟩,cn 6,cn 9⟩,⟨⟨12,2,0⟩,⟨19,3,0⟩,cn 2,cn 5⟩,⟨⟨262,33,0⟩,⟨266,34,0⟩,cn 3,cn 6⟩,⟨⟨285,36,0⟩,⟨289,37,0⟩,cn 6,cn 9⟩,⟨⟨277,35,0⟩,⟨279,35,0⟩,cn 0,cn 3⟩,⟨⟨291,37,0⟩,⟨292,37,0⟩,cn 5,cn 8⟩,⟨⟨227,29,0⟩,⟨228,29,0⟩,cn 3,cn 6⟩,⟨⟨274,35,0⟩,⟨275,35,0⟩,cn 1,cn 4⟩,⟨⟨242,31,0⟩,⟨243,31,0⟩,cn 0,cn 3⟩,⟨⟨282,36,0⟩,⟨283,36,0⟩,cn 7,cn 10⟩,⟨cn 0,⟨3,1,0⟩,cn 6,cn 7⟩,⟨⟨208,26,0⟩,⟨210,26,0⟩,cn 2,cn 3⟩,⟨⟨214,27,0⟩,⟨215,27,0⟩,cn 1,cn 2⟩,⟨⟨222,28,0⟩,⟨223,28,0⟩,cn 7,cn 8⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 5,cn 5⟩,⟨⟨222,28,0⟩,⟨222,28,0⟩,cn 0,cn 0⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec0 : enclosed d.m (cross [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x2211a0031330171370130ff00b10b00f12b01f02e10215603f18304b1770571a31bf0671a608b1db09b40323f0a30da0c70ee24e27712728b15f2bb15f2bb1af1d21f72d62533234334673272cf3332fe35a35f02211a0031330171370130ff00b10b00f12b01f02e10203a15603f18304b17704f17b0571a30071bf0670761a60821ba08b1db09722b09b21b01b23f0a32370c70da2320ee24e1072771272a306f28b1472bf15f2bb1af1d22821fa2d61f730b25332325b32727b33728f3332cf2fe35a32e3723433d70030030bb0170ab0130af00b0b300f0b701f0c30d203a03f0fb04b10f04f00700706715308219709701b23f0a31d71fe1e720b27712706f14727f1af27f1af29f2b62df1f72f725b42b32727b3572cf3523724270030030bb0170ab0130af00b0b300f0b701f0c30d203a0df03f0fb04b10f04f11f05700700713b06715316a08216f08b19709719b09b01b01b1cb0a31d70c71e71fe0ee20b10722312706f06f25f14726f15f27f1af29f2b61fa2b31f72df2532f725b30f27b31728f34b2cf35735232e36734336f32b0ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e04a10e04e11e05613a06607616a08a19a09a1ca2360c61e620a1fe2222a206e25e15e29e1d229e1d22b62b22f625230e27a3e233628e3522fe3664b236a0ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e0fa04a10e04e11e05600600613a06615207616a16e08a19609619a09a01a01a1ca0a21d60c61e60da1fe20a10622212606e06e25e14626e15e27e1ae29e1d22b62b21f62de2522f625a30e27a31628e34a2ce3562fe35236634236e32a32a35e0161360120fe00a10a00e12a01e13e02e10203a03e18217604e17a0561a20661ea1a60821da09a21a0a23aa24a0da1060ee1263fe28a1462ba1d22821d22821fa1f625a32227a3363e245a33232e35a34243636a0161360120fe00a10a00e12a01e13e02e10203a03e18204a17604e17a0561a20061be0661ea0761a608208a1da09622a09a21a01a23e0a22360c624a0da2320ee1062761262a206e28a1462be15e2ba1ae2e61d22821fa1f630a25232225a32627a33628e3322ce31e2fe35a32e3423d632a3ee35e36a0aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a04e11e05600600615207608216f09601a01a1d624a0da1fe22220b06e28a14626e1ae2b61fa2b61fa2b32de30e25a31628e3523322ce36732e36e4ae4ee0aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a10e04e11e05600600613a06615207616a08216f19609619a09a01a01a1ca0a21d60c61e60da1fe0ee20b22212606e06e25e14626e15e27e1ae29e1d22b61fa2b32de2522f625a30e27a31628e34a2ce3562fe35232e36736e32a32a35e4263da0120fe00a10a00e12a01e13e02e10203a15603f04a17617a0561a20061be0761a61ba08b22a01a23e0c63be2320ee12610706e45e2be15e2e61fa2d61fa2d61f725227a32628e33231e45631e34337232a3ee4220120fe00a10a00e12a01e13e02e10203a15603f04a17604e17a0561a20061be0661ea0761a60821ba08b09622a09a21a01a23e0a22360c624a0da2320ee24e1071262a206e28a1462be15e2ba1ae2e61d22821fa2d61f725232225a32627a33628e3322ce31e2fe35a32e37234332a3ee35e36a3da48a0ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e05600600613a06616a08208b19709a1ca0a21e62320ee20b06e22325e2be15e27e1d22b31f72b31f72df2f631627a34a2ce31e31e2fe36f34332a4ba4220ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e11e05600600613a06615207616a08216f08b19719a09a01a01a1ca0a21d60c61e60da1fe0ee20b10722306e06e25e14626e15e27e1ae29e1d22b61fa2b31f72df2f625a30e27a31628e34a2ce3562fe35232e36734336f32a35e4263da36a48e00a10a00e12a01e13e02e10203a15603f18304b04e17a1a20061be0661ea0821ba1db09721a0a22360da3ba24e10706e1271463a22ba1ae2821f730b1f730b25325a28e3362ce31e31e44a35a32b3d735e36a4de00a10a00e12a01e13e02e10203a15603f18304b04e17a0561a20061be0661ea0761a60821ba08b1db09709a21a01a23e0a22360c624a0da2320ee24e10727712706e28a1462be15e2ba1ae2e61d22821fa2d61f730b25325a32627a33628e3322ce31e2fe35a32e3723433d732b35e36a3da48a48e422 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec8 : enclosed d.m (cross [⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x4217e03615a03214a02a0ea02211a0031330170120fe10a00e12a01e13e03a15618304b17a0061be0763c61ba08b09a09701a4062360c623210727710727712706e15e2be1ae2e628245228225330b25a42a2fe04217e03615a03214a02a0ea02211a0031330170120fe00a10a00e12a01e13e02e10203a15603f18304b04e17a0561a20061be0661ea0761a60821ba08b1db09709a21a01a23e0a22360c624a0da2320ee24e10727712706e28a1462be15e2ba1ae2e61d22821fa2d61f730b25325a32627a33628e3320e60360e20320d602a0ce0220030030bb0170ab0ae00a00e0b601e0c202e0df03f04b10f05613a06616a1ba08b19701a19b1ca2360c61e60ee22312722312706f25e27e15e29e1d22822821fa2f725330e45a3520e60360e20320d602a0ce0220030030bb0170ab0ae00a0b200e0b601e0c202e0d203a0df03f0fb04b10f11e05600600613a06615207616a08216f08b19709719b01a01a1ca0a21d60c61e60da1fe0ee20b10722312706f25e14626e15e27e1ae29e1d22b61fa2b31f72df2532f730e27a31628e34a2ce03615a03214a02a0ea02211a00313301713701300a10a12a01e13e02e10203f18317704f1a20661ea0821ba1db09701a09b0a23aa24a0da24e1272a31272a306f1461ae2ba1d228228244e2d625b32327a3e232e03615a03214a02a0ea02211a00313301713701300a10a00e12a01e13e02e10203a15603f18304b17704f0561a20061be0661ea0761a60821ba08b1db09722b09b01a23e0a22360c624a0da2320ee24e1072771272a306f1462be15e2ba1ae2e61d22821fa2d61f730b25332325b27a33628e3322ce31e0e20320d602a0ce0220030030bb0170ab0130af0b200e01e0c202e0d203a0fb04b04f11f00615207616f1db09719b1ca01b1d624a0da1fe10706f06f06f06f25f26e29e1ae2b61fa2f72d61f730f25b3164563670e20320d602a0ce0220030030bb0170ab0130af0b200e0b601e0c202e0d203a0df03f0fb04b10f04f11f00600613a06615207616a08216f08b19709719b09b01b1ca0a21d60c61e60da1fe0ee20b10722312706f06f25f26e15e27e1ae29e1d22b61fa2b31f72df2532f725b30f31628e34a2ce3562fe03214a02a0ea02211a0031330171370130ff00b00e12a13e02e10203a15604b17717b0571be0761a608b3f722b09b0a201b0c63be2320ee27706f28b06f28b14715e1d22e61fa2d63832d630b27b32728e33234303214a02a0ea02211a0031330171370130ff00b00e12a01e13e02e10203a15603f18304b17704f17b0570061be0661ea0761a60821ba08b1db09722b09b21b01b0a22360c624a0da2320ee24e1072771272a306f28b14715e2ba1ae2e61d22821fa2d61f730b25332325b32727b28e3322ce31e2fe35a0d602a0ce0220030030bb0170ab0130af00b0b30b601e02e0d203a0df03f10f04f05700706616a08219722b09b01b1d61cb1e62320ee20b12725f14725f14726f27e2b61d22b31f738330b25331727b34a44a36f0d602a0ce0220030030bb0170ab0130af00b0b30b601e0c202e0d203a0df03f0fb04b10f04f11f05700713a06615207616a08216f08b19709719b09b01b01b1cb1d60c61e60da1fe0ee20b10722312706f06f25f14726f27e1ae29e1d22b61fa2b31f72df2532f725b30f27b31734a2ce3562fe35232e02a0ea02211a0031330171370130ff00b10b00f01e13e10203a15603f18304f17b1a30071ea0821ba0973cf21b01b0c60a30da3ba24e1072a31472bf1472bf15f1ae1fa2821f730b38344332328f3372ce31e32b02a0ea02211a0031330171370130ff00b10b00f01e13e02e10203a15603f18304b17704f17b0571a30070661ea0761a60821ba08b1db09722b09b21b01b23f0a30c624a0da2320ee24e1072771272a306f28b1472bf15f1ae2e61d22821fa2d61f730b25332325b32727b33728f2ce31e2fe35a32e3720ce0220030030bb0170ab0130af00b0b300f0b70c202e03a0df03f0fb04b11f05700713b07616f08b19b21b01b1cb1e61d71fe24e10722306f26f15f26f15f27f29e2b31fa2df25338332325b34b28f3564b64370ce0220030030bb0170ab0130af00b0b300f0b70c202e0d203a0df03f0fb04b10f04f11f05700700713b15207616a08216f08b19709719b09b01b01b1cb0a31d71e60da1fe0ee20b10722312706f06f25f14726f15f27f29e1d22b61fa2b31f72df2532f725b30f27b31728f34b3562fe35232e367343 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec16 : enclosed d.m (cross [⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩,⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x14205e12f05b1230531130470f70430e70370e30d602a0220030030bb0170af00b00f0b702e0df03f10f17b05700715213b16a1ba08b19709b1cb0a31cb0a31d71e620b0ee22312738f2a306f27f15f29e44e2f714205e12f05b1230531130470f70430e70370e30d602a0ce0220030030bb0170ab0130af00b0b300f0b70c202e0d203a0df03f0fb04b10f04f11f05700700713b15207616a08216f08b19709719b09b01b01b1cb0a31d71e60da1fe0ee20b10722312706f06f25f14726f15f27f29e1d22b61fa2b31f705e1aa05b1b70531c304718f04317f03715b03302a0ea11a00313301713700b10b12b01f10203f18304f40f1a30070760670821ba1db09721b0a32370a32370c70da10724e1272a338f3ff28b1af2bb1d228225b05e1aa05b1b70531c304718f04317f03715b03302a0ea02211a0031330171370130ff00b10b00f12b01f02e10203a15603f18304b17704f17b0571a30071bf0670761a60821ba08b1db09722b09b21b01b23f0a32370c70da2320ee24e1072771272a306f28b1472bf15f2bb1af1d22821fa2d61f730b12f05b1230531130470f70430e70370e30330d70ce0220030bb0170ab0130b300f01f0c303a0fb04b11f1a300713b16a15316f1db09719b01b1d70c71d70c71e71fe22310706f06f42f28b14729f1af2b62d630f12f05b1230531130470f70430e70370e30330d70ce0220030030bb0170ab0130af00b0b300f0b701f0c30d203a0df03f0fb04b10f04f11f05700700713b06715316a08216f08b19709719b09b01b01b1cb0a31d70c71e71fe0ee20b10722312706f06f25f14726f15f27f1af29f2b61fa2b31f72df2531220521120460f60420e60360e20320d602a0ce0020020160aa0120ae00a0b601e02e0d203e10e04e0061be06615216e16a19622a09a01a0a21e60da1e60da1fe20a06e12625e1463a22be15e2b61d22b24423161220521120460f60420e60360e20320d602a0ce0020020ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e0fa04a10e04e11e05600600613a06615207616a16e08a19609619a09a01a01a1ca0a21d60c61e60da1fe20a10622212606e06e25e14626e15e27e1ae29e1d22b62b21f62de2522f625a0521c204618e04217e03615a03214a02a0ea0220021321360120fe00a10a01e13e10203a18204e17a0063ca1ea07608a0820963ce21a01a2360da2320da2320ee10606e2a21462be38a3a22ba1fa2821f638228e0521c204618e04217e03615a03214a02a0ea0220021320161360120fe00a10a00e12a01e13e02e10203a03e18204a17604e17a0561a20061be0661ea0761a608208a1da09622a09a21a01a23e0a22360c624a0da2320ee1062761262a206e28a1462be15e2ba1ae2e61d22821fa1f630a25232225a3261120460f60420e60360e20320d602a0ce0220030ba0160120ae00a0b200e0c202e03a0df04a11e05613a1ea07616a19616f19a21a01a1ca0c61fe0ee1fe0ee20b22225e06e26e15e38a2ba1ae2b31fa2de46634a1120460f60420e60360e20320d602a0ce0220030ba0160aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a10e04e11e05600600613a06615207616a08216f19609619a09a01a01a1ca0a21d60c61e60da1fe0ee20b22212606e06e25e14626e15e27e1ae29e1d22b61fa2b32de2522f625a30e27a04618e04217e03615a03214a02a0ea02211a0030161360fe00a10a00e12a02e10215603f1760561a206639e1a608209608b09a40223e0a224a0ee24e0ee24e10712614628a15e2ba38a4622e61f72d62524322ce04618e04217e03615a03214a02a0ea02211a0030161360120fe00a10a00e12a01e13e02e10203a15603f04a17604e17a0561a20061be0661ea0761a60821ba08b09622a09a21a01a23e0a22360c624a0da2320ee24e1071262a206e28a1462be15e2ba1ae2e61d22821fa2d61f725232225a32627a3360f60420e60360e20320d602a0ce0220030030bb0aa01200a0b200e0b601e0d203a03f0fb04e0060061521a608216f19a19701a23e0a21d60da20b10720b10722306e26e14627e1ae2b32e61d22df1f72f64aa3560f60420e60360e20320d602a0ce0220030030bb0aa0120ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e11e05600600613a06615207616a08216f08b19719a09a01a01a1ca0a21d60c61e60da1fe0ee20b10722306e06e25e14626e15e27e1ae29e1d22b61fa2b31f72df2f625a30e27a31628e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec24 : enclosed d.m (cross [⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x19e08e18607e17207216606a14205e12f05b1231120460420e60360e20320ce0220030bb0120b200e0c210203a0df10e0fb11e1a200613a07616f08b16f08b19719a1ca01a1d60c620b24a0da22310706e45e29e19e08e18607e17207216606a14205e12f05b1231120460f60420e60360e20320d602a0ce0220030030bb0aa0120ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e11e05600600613a06615207616a08216f08b19719a09a01a01a1ca0a21d60c61e60da1fe0ee20b10722306e06e25e14626e15e08e1ee07e2060721de06a18a05e1aa05b1b705304618e17e03615a03214a02211a1330170fe00e12a02e3a615603f04e04b0563fa1be0661a608b1db08b1db09709a0a223e0c624a24a3be23212727706e42e1d208e1ee07e2060721de06a18a05e1aa05b1b705304618e04217e03615a03214a02a0ea02211a0031330170120fe00a10a00e12a01e13e02e10203a15603f18304b04e17a0561a20061be0661ea0761a60821ba08b1db09709a21a01a23e0a22360c624a0da2320ee24e10727712706e28a1462be15e2ba18607e17207216606a14205e12f05b1230531130f60420360e20320d602a0030030170ab00a0b601e0d215603f0fb11e10f0061be06615208219709719709719b01a1d60a21e60da2232320ee06f12725e3a22b618607e17207216606a14205e12f05b1230531130f60420e60360e20320d602a0ce0220030030bb0170ab0ae00a0b200e0b601e0c202e0d203a0df03f0fb04b10f11e05600600613a06615207616a08216f08b19709719b01a01a1ca0a21d60c61e60da1fe0ee20b10722312706f25e14626e15e27e1ae07e2060721de06a18a05e1aa05b1b70531c304704217e15a03214a02a0ea00313313701310a01e13e03a3b218304b05604f0063ca1ea0761ba09722b09722b09b01a0c62360da2323f23ba24e06f2a31464a61fa07e2060721de06a18a05e1aa05b1b70531c304704217e03615a03214a02a0ea02211a00313301713701300a10a00e12a01e13e02e10203a15603f18304b17704f0561a20061be0661ea0761a60821ba08b1db09722b09b01a23e0a22360c624a0da2320ee24e1072771272a306f1462be15e2ba1ae2e617207216606a14205e12f05b1230531130470f70e60360320d602a0ce0220bb0170130af00e0c202e0df18304b10f00611f13a1ea07616a08b19b09b19b09b01b1ca1e60c61fe0ee3f224e10725f06f26e4622b317207216606a14205e12f05b1230531130470f70e60360e20320d602a0ce0220030030bb0170ab0130af0b200e0b601e0c202e0d203a0df03f0fb04b10f04f11f00600613a06615207616a08216f08b19709719b09b01b1ca0a21d60c61e60da1fe0ee20b10722312706f06f25f26e15e27e1ae29e1d20721de06a18a05e1aa05b1b70531c304718f04303615a14a02a0ea02211a0171370ff00b12a02e10203f39b17704f00605706639e1a60821db09b21b09b21b01b0a20da24a0ee24e06f24e27714728b15e38a1f70721de06a18a05e1aa05b1b70531c304718f04303615a03214a02a0ea02211a0031330171370130ff00b00e12a01e13e02e10203a15603f18304b17704f17b0570061be0661ea0761a60821ba08b1db09722b09b21b01b0a22360c624a0da2320ee24e1072771272a306f28b14715e2ba1ae2e61d228216606a14205e12f05b1230531130470f70430e70e203202a0ce0220030030ab01300b0b301e0d203a0fb17704f11f13a0071521a608216f09701b01b01b01b1cb1d61fe0da20b10727727712726f14727e4522df16606a14205e12f05b1230531130470f70430e70e20320d602a0ce0220030030bb0170ab0130af00b0b30b601e0c202e0d203a0df03f0fb04b10f04f11f05700713a06615207616a08216f08b19709719b09b01b01b1cb1d60c61e60da1fe0ee20b10722312706f06f25f14726f27e1ae29e1d22b61fa06a18a05e1aa05b1b70531c304718f04317f03703214a0ea02211a0031330130ff10b00f13e03a15604b3b717b0570660070763c61ba08b22b01b23f01b23f0a30c60ee23210727738f4472a315f2bf1ae2e625306a18a05e1aa05b1b70531c304718f04317f03703214a02a0ea02211a0031330171370130ff00b10b00f01e13e02e10203a15603f18304b17704f17b0571a30070661ea0761a60821ba08b1db09722b09b21b01b23f0a30c624a0da2320ee24e1072771272a306f28b1472bf15f1ae2e61d22821fa2d6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec32 : enclosed d.m (cross [⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩] (d.K ++ d.I)) zE :=
  packed 1080 0xbe20e0a622e02724309f23b09321f08f1ef07f0721de18a05e1aa05b1b704718f17f03714a02211a0173770ff00b01e00f02e3a615603f1770571a30571a30070660821a608b1db01b3f722b0a323f0c624a1270be20e0a622e02724309f23b09321f08f1ef07f0721de06a18a05e1aa05b1b70531c304718f04317f03703214a02a0ea02211a0031330171370130ff00b10b00f01e13e02e10203a15603f18304b17704f17b0571a30070661ea0761a60821ba08b1db09722b09b21b01b23f0a30c624a0da2320ee24e2020a60270271cf09f1b309319f08f18707f17316606a05e12f05b1230530f70430370e302a0030030ab0ff00b0b30c20b70d215603f0fb04f00700700700713b15216f0821970971db22b09b1d70a31e63ba06f2020a60270271cf09f1b309319f08f18707f17316606a14205e12f05b1230531130470f70430e70370e30d602a0ce0220030030bb0170ab0130af00b0b300f0b70c202e0d203a0df03f0fb04b10f04f11f05700700713b15207616a08216f08b19709719b09b01b01b1cb0a31d71e60da1fe0ee20b1070a622e02724309f23b09321f08f1ef07f20707306a18a1aa05b1b70531c304317f15b0330ea00313301341310b00f02e01f03a3b218304b17b0071bf0071bf06707608b1ba09722b3e73cf21b0c72370da3f206f0a622e02724309f23b09321f08f1ef07f20707306a18a05e1aa05b1b70531c304718f04317f03715b03302a0ea02211a0031330171370130ff00b10b00f12b01f02e10203a15603f18304b17704f17b0571a30071bf0670761a60821ba08b1db09722b09b21b01b23f0a32370c70da2320ee24e1072770270271cf09f1b309319f08f18707f17307316714205e05b1230531130470e70370330d70220bb0170af10b00f0b70d20c30df18304b10f05713b06713b06715316a19708b19b09b1d721b01b1e70c71fe24e25f0270271cf09f1b309319f08f18707f17307316714205e12f05b1230531130470f70430e70370e30330d70ce0220030030bb0170ab0130af00b0b300f0b701f0c30d203a0df03f0fb04b10f04f11f05700700713b06715316a08216f08b19709719b09b01b01b1cb0a31d70c71e71fe0ee20b1072231271ce09e1b209219e08e18607e17207216606a14212e05a0521120460f60420e203202a0ce0020aa0120b212a01e0c20de0d20fa17604e11e00615207615207616a16e19a09601a01a3e623e0a21fe0da20a44626e1ce09e1b209219e08e18607e17207216606a14212e05a1220521120460f60420e60360e20320d602a0ce0020020ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e0fa04a10e04e11e05600600613a06615207616a16e08a19609619a09a01a01a1ca0a21d60c61e60da1fe20a10622212606e06e09e23a09221e08e1ee07e2060721de06a18a05e05a1b61c204618e04217e03214a0ea0221320120fe00e3ae13e02e03e03a04a3b617a0561be0761a60761a608208a09a22a01a23e43e4062360ee23210627615e09e23a09221e08e1ee07e2060721de06a18a05e05a1b60521c204618e04217e03615a03214a02a0ea0220021320161360120fe00a10a00e12a01e13e02e10203a03e18204a17604e17a0561a20061be0661ea0761a608208a1da09622a09a21a01a23e0a22360c624a0da2320ee1062761262a206e28a1b209219e08e18607e17207216606a14205e12f1220520460f60420e60360d602a0220030160ae00a0b613e02e0d20fa0df10e17a05600606616a08216a08216f19601a09a1ca0a21fe2360c620b0ee2223fe27e1b209219e08e18607e17207216606a14205e12f1220521120460f60420e60360e20320d602a0ce0220030ba0160aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a10e04e11e05600600613a06615207616a08216f19609619a09a01a01a1ca0a21d60c61e60da1fe0ee20b22212606e06e25e14609221e08e1ee07e2060721de06a18a05e1aa05b0521c218e04217e03615a02a0ea11a00313600a10a01e3c210203a04a03f04e40e1a20061ea0821ba0821ba08b09601a21a0a223624a3aa24a10724e12638e1ae09221e08e1ee07e2060721de06a18a05e1aa05b0521c204618e04217e03615a03214a02a0ea02211a0030161360120fe00a10a00e12a01e13e02e10203a15603f04a17604e17a0561a20061be0661ea0761a60821ba08b09622a09a21a01a23e0a22360c624a0da2320ee24e1071262a206e28a1462be (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec40 : enclosed d.m (cross [⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x7a1160f226a0622660ca2560be20e0a622e02709e23a21e08e1ee07e20606a18a1aa05b1c204217e0324160ea02201600301241210a00e13e03a15603a15603f04a05617a0061be43a3ca1ea08b1ba09622a0c607a1160f226a0622660ca2560be20e0a622e02709e23a09221e08e1ee07e2060721de06a18a05e1aa05b0521c204618e04217e03615a03214a02a0ea02211a0030161360120fe00a10a00e12a01e13e02e10203a15603f04a17604e17a0561a20061be0661ea0761a60821ba08b09622a09a21a01a23e1160f20620622260ca2160be2020a60270271cf1b209208e18607e17207214205e05b1230460e60360d60ea0220030aa0bb0ae10a00e0b602e0df03f0df03f0fb10e00605613a06616f1ea07619708b19a4021e61160f20620622260ca2160be2020a60270271cf1b209219e08e18607e17207216606a14205e12f05b1231120460f60420e60360e20320d602a0ce0220030030bb0aa0120ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e11e05600600613a06615207616a08216f08b19719a09a01a01a1ca0a20f226a0622660ca2560be20e0a622e02724309f09221e1ee07e2060721de05e1aa1b705318e03615a02a41e11a00301201700a40a12a01e10203f18303f18304b04e0061a20661ea38639e1a60971db09a3e60da0f226a0622660ca2560be20e0a622e02724309f09221e08e1ee07e2060721de06a18a05e1aa05b1b705304618e04217e03615a03214a02a0ea02211a0031330170120fe00a10a00e12a01e13e02e10203a15603f18304b04e17a0561a20061be0661ea0761a60821ba08b1db09709a21a01a23e0a22360620622260ca2160be2020a60270271cf09f1b319e08e07e17207216606a12f05b0531130420e20320ce11a0030bb0ae0ab0b212a01e0c203a0fb04b0fb04b10f11e13a0061520763861a608219b09701a4061fe0620622260ca2160be2020a60270271cf09f1b319e08e18607e17207216606a14205e12f05b1230531130f60420e60360e20320d602a0ce0220030030bb0170ab0ae00a0b200e0b601e0c202e0d203a0df03f0fb04b10f11e05600600613a06615207616a08216f08b19709719b01a01a1ca0a21d60c60622660ca2560be20e0a622e02724309f23b09308e1ee2060721de06a18a05b1b71c304717e03214a02241a13301700a01300e3ae13e02e15604b17704b17704f0560661be0761a63863c61ba09b22b01a43e0ee0622660ca2560be20e0a622e02724309f23b09308e1ee07e2060721de06a18a05e1aa05b1b70531c304704217e03615a03214a02a0ea02211a00313301713701300a10a00e12a01e13e02e10203a15603f18304b17704f0561a20061be0661ea0761a60821ba08b1db09722b09b01a23e0a22360c624a2260ca2160be2020a60270271cf09f1b309319f18607e07216606a14205e1230530470f70360d602a0031330170ab0b20af0b613e02e0d203f10f04f10f04f11f00615206616a08219b1ba08b01b09b1ca3aa20b2260ca2160be2020a60270271cf09f1b309319f18607e17207216606a14205e12f05b1230531130470f70e60360e20320d602a0ce0220030030bb0170ab0130af0b200e0b601e0c202e0d203a0df03f0fb04b10f04f11f00600613a06615207616a08216f08b19709719b09b01b1ca0a21d60c61e60da0ca2560be20e0a622e02724309f23b09321f08f07e2061de06a18a05e1aa0531c318f04315a02a0ea00348713701300e00b01e3c210203a18304f17b04f17b0570060761ea0821ba1db1ba1db01b21b0a24a21070ca2560be20e0a622e02724309f23b09321f08f07e2060721de06a18a05e1aa05b1b70531c304718f04303615a03214a02a0ea02211a0031330171370130ff00b00e12a01e13e02e10203a15603f18304b17704f17b0570061be0661ea0761a60821ba08b1db09722b09b21b01b0a22360c624a0da2322160be2020a60270271cf09f1b309319f08f18717207206a14205e12f05b1130470430e70320ce0220bb1370130af0b60b30c210203a0df04b11f05711f05700713a16a07616f08b1db1db0971cb01b1d63be2232160be2020a60270271cf09f1b309319f08f18717207216606a14205e12f05b1230531130470f70430e70e20320d602a0ce0220030030bb0170ab0130af00b0b30b601e0c202e0d203a0df03f0fb04b10f04f11f05700713a06615207616a08216f08b19709719b09b01b01b1cb1d60c61e60da1fe0ee (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec48 : enclosed d.m (cross [⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩,⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x29a19228616227314f08708707b07b1170f30632260ca0be2020a60270271b309308f18707214205e1231c30470f70e20e70d60ea0220030170af00b0af00b0b30b60d202e0df03f11f18304b00705713a39e19729a19228616227314f08708707b07b1170f30632260ca2160be2020a60270271cf09f1b309319f08f18717207216606a14205e12f05b1230531130470f70430e70e20320d602a0ce0220030030bb0170ab0130af00b0b30b601e0c202e0d203a0df03f0fb04b10f04f11f05700713a06615207616a0821922ae1622aa14f2cb0872a707b1170f326b0630ca25620e0a622e02724309321f1ef07f1de05e1aa05348318f04303203702a41e11a00313700b10b00b10b00f01e03a10203f18317739b1770071a306649e0971922ae1622aa14f2cb0872a707b1170f326b0630ca2560be20e0a622e02724309f23b09321f08f1ef07f0721de06a18a05e1aa05b1b70531c304718f04317f03703214a02a0ea02211a0031330171370130ff00b10b00f01e13e02e10203a15603f18304b17704f17b0571a30070661ea0761a60821ba28616227314f08708707b07b1170f30630632272160be0a60270271cf09f19f08f07f17306a12f05b11318f0430e70d60e30ce11a0030bb0130b300f0b300f0b70c20df03a0fb04b17717704f13b0071523c619b28616227314f08708707b07b1170f30630632272160be2020a60270271cf09f1b309319f08f18707f17316606a14205e12f05b1230531130470f70430e70370e30d602a0ce0220030030bb0170ab0130af00b0b300f0b70c202e0d203a0df03f0fb04b10f04f11f05700700713b15207616a08216f08b1622aa14f2cb0872a707b1170f326b0632670cb0be20e22e02724309f23b08f1ef20707318a05b1b704746f17f03702a03302241a1330170ff00f12b00f12b01f02e03f15604b1770073b717b0671bf07638609b1622aa14f2cb0872a707b1170f326b0632670cb0be20e0a622e02724309f23b09321f08f1ef07f20707306a18a05e1aa05b1b70531c304718f04317f03715b03302a0ea02211a0031330171370130ff00b10b00f12b01f02e10203a15603f18304b17704f17b0571a30071bf0670761a60821ba08b1db27314f08708707b07b1170f30630632270cb2172020a60271cf09f1b309318707f07316705e1230530f717f0370e30ce0d70031330170ab00b0b701f0b701f0c30d20fb03f10f04f13b17b05715306716a1ba01b27314f08708707b07b1170f30630632270cb2172020a60270271cf09f1b309319f08f18707f17307316714205e12f05b1230531130470f70430e70370e30330d70ce0220030030bb0170ab0130af00b0b300f0b701f0c30d203a0df03f0fb04b10f04f11f05700700713b06715316a08216f08b19709708608607a07a1160f20620622260ca2160be20202602609e1b209219e08e17207206a14205a1120460e615a0320d60020ce0ba1360120ae00e0c202e0c202e0d20de10e04a11e0563ea1a200616a07616e3f61ca08608607a07a1160f20620622260ca2160be2020260261ce09e1b209219e08e18607e17207216606a14212e05a1220521120460f60420e60360e20320d602a0ce0020020ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e0fa04a10e04e11e05600600613a06615207616a16e08a19609619a09a0862a607a1160f226a0622660ca2560be20e0a602624223a09221e08e1ee0721de18a05e1b604618e0363d214a02a0020220163760fe00a12a02e10202e10203a03e04e1760561a20763fa1be0821a608a1da0a20862a607a1160f226a0622660ca2560be20e0a602624209e23a09221e08e1ee07e2060721de06a18a05e05a1b60521c204618e04217e03615a03214a02a0ea0220021320161360120fe00a10a00e12a01e13e02e10203a03e18204a17604e17a0561a20061be0661ea0761a608208a1da09622a09a21a07a07a1160f20620622260ca2160be2020a60271ce09e09219e08e18607e16606a05e12f0520f60420e214a02a0ce0ba0030aa0fe00a0b201e0d203a0d203a0df0fa11e04e0060063ea1be06616f0821963ce1d607a07a1160f20620622260ca2160be2020a60271ce09e1b209219e08e18607e17207216606a14205e12f1220521120460f60420e60360e20320d602a0ce0220030ba0160aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a10e04e11e05600600613a06615207616a08216f19609619a09a01a01a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec56 : enclosed d.m (cross [⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x2fa2462e22121f21e22c61c629a19228616227308608607a1160f20620622160be0a602709e19e08e1721de06a14212212f11218e0420e60320ce0220ce0220030ba0ae0120b200e39212a01e0df03a0fa3b613a2fa2462e22121f21e22c61c629a19228616227308608607a07a1160f20620622260ca2160be2020a60271ce09e1b209219e08e18607e17207216606a14205e12f1220521120460f60420e60360e20320d602a0ce0220030ba0160aa0120ae00a0b200e0b601e0c202e0d203a0df0fa04a10e04e11e0562463122121f21e22ee1c62da1922ae1622aa14f0862a61160f226a0622660be20e22e02723a08e1ee07246a18a05e05205b04646e17e03614a02211a02211a00301600a0fe00e12a3923ae13e03f15604a1760662463122121f21e22ee1c62da1922ae1622aa14f0862a607a1160f226a0622660ca2560be20e0a622e02709e23a09221e08e1ee07e2060721de06a18a05e1aa05b0521c204618e04217e03615a03214a02a0ea02211a0030161360120fe00a10a00e12a01e13e02e10203a15603f04a17604e17a0561a22e22121f21e22c61c629a19228616227314f08707a07a0f20620622260ca2020a60271cf09218607e16618a05e12f1121230f617e0360e202a0030030030030bb0aa0b200a0b601e0df13e02e0fb03f10e40e1522e22121f21e22c61c629a19228616227314f08707a07a1160f20620622260ca2160be2020a60270271cf1b209219e08e18607e17207216606a14205e12f05b1231120460f60420e60360e20320d602a0ce0220030030bb0aa0120ae00a0b200e0b601e0c202e0d203a0df03f0fb10e04e11e0560060062121f21e22ee1c62da1922ae1622aa14f2cb08707a11626a0622660ca2560a622e24309f21e07e20606a4761aa05b0460530424ce15a0320ea00313300313301701200e10a01e13e13e3c210204b18304e17a0762121f21e22ee1c62da1922ae1622aa14f2cb08707a1160f226a0622660ca2560be20e0a622e02724309f09221e08e1ee07e2060721de06a18a05e1aa05b1b705304618e04217e03615a03214a02a0ea02211a0031330170120fe00a10a00e12a01e13e02e10203a15603f18304b04e17a0561a20061be1f21e22c61c629a19228616227314f08708707b1160f20622260ca2160be02702709f1b308e1720721421aa05b1230f61130e615a0320d60220bb0170bb0170ab0ae0b600e0c202e39610203a10f04b11e3fa16a1f21e22c61c629a19228616227314f08708707b1160f20620622260ca2160be2020a60270271cf09f1b319e08e18607e17207216606a14205e12f05b1230531130f60420e60360e20320d602a0ce0220030030bb0170ab0ae00a0b200e0b601e0c202e0d203a0df03f0fb04b10f11e05600600613a0661e22ee1c62da1922ae1622aa14f2cb0872a707b0f226a2660ca2560be20e02724323b0931ee0721de05e4721b70530420470363d214a02a11a01713701713701300a01e12a02e1023963a615604f1770563ea0821e22ee1c62da1922ae1622aa14f2cb0872a707b0f226a0622660ca2560be20e0a622e02724309f23b09308e1ee07e2060721de06a18a05e1aa05b1b70531c304704217e03615a03214a02a0ea02211a00313301713701300a10a00e12a01e13e02e10203a15603f18304b17704f0561a20061be0661ea2c61c629a19228616227314f08708707b07b1170620620ca2160be2020a61cf09f09319f07e16606a12f1b70531130e60f70e214a02a0ce0030ab0130ab0130af0b20c201e0d203a39615603f11f04f0063ca16f2c61c629a19228616227314f08708707b07b1170620622260ca2160be2020a60270271cf09f1b309319f18607e17207216606a14205e12f05b1230531130470f70e60360e20320d602a0ce0220030030bb0170ab0130af0b200e0b601e0c202e0d203a0df03f0fb04b10f04f11f00600613a0661520761c62da1922ae1622aa14f2cb0872a707b1170f30622662560be20e0a622e09f23b21f08f20606a18a05b4d71c30470360430324160ea0221330130ff0130ff00b00e02e13e03a15639b3b218305717b00643a08b1c62da1922ae1622aa14f2cb0872a707b1170f30622660ca2560be20e0a622e02724309f23b09321f08f07e2060721de06a18a05e1aa05b1b70531c304718f04303615a03214a02a0ea02211a0031330171370130ff00b00e12a01e13e02e10203a15603f18304b17704f17b0570061be0661ea0761a6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec64 : enclosed d.m (cross [⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩] (d.K ++ d.I)) zE :=
  packed 1080 0x3022f22d22c229633a29334f26333f2473132131e22ee2da1922ae1622aa0872a71170f32660be20e0274c723b09307e08f07246a18a05e1b704718f04718f04303602a14a02211a4e341a13300b0ff00e39203f3022f22d22c229633a29334f26333f2473132131e22ee1c62da1922ae1622aa14f2cb0872a707b1170f30622660ca2560be20e0a622e02724309f23b09321f08f07e2060721de06a18a05e1aa05b1b70531c304718f04303615a03214a02a0ea02211a0031330171370130ff00b00e12a01e13e02e1022f22d22c229631b2933072632fb2472e32131f32c61c619228616227314f07b07b0f30630ca2020a61cf23b09319f17218716618a05e12f0530f70430f70430e70e20ce02a0030033771330170b300b0b63c20fb2f22d22c229631b2933072632fb2472e32131f32c61c629a19228616227314f08708707b07b1170f30632260ca2160be2020a60270271cf09f1b309319f08f18717207216606a14205e12f05b1230531130470f70430e70e20320d602a0ce0220030030bb0170ab0130af00b0b30b601e0c202e0d203a2d22c229633a29334f26333f2473132131f31e31c62da2ae1622aa14f2cb07b11726b0632560a622e09f4d321f08f07207f06a4761aa05b1c304317f04317f0370320220ea00313337748713700f10b01e13e04b2d22c229633a29334f26333f2473132131f31e31c62da1922ae1622aa14f2cb0872a707b1170f326b0630ca2560be20e0a622e02724309f23b09321f08f1ef07f0721de06a18a05e1aa05b1b70531c304718f04317f03703214a02a0ea02211a0031330171370130ff00b10b00f01e13e02e10203a1562c229631b2933072632fb2472e32131f31e32c729a19216227314f0870871170f30632270be0270271b321f08f1871661731421aa05b1230470e70370e70370e30d60030220bb0170b31370130b700f0c23a610f2c229631b2933072632fb2472e32131f31e32c729a19228616227314f08708707b07b1170f30630632272160be2020a60270271cf09f1b309319f08f18707f17316606a14205e12f05b1230531130470f70430e70370e30d602a0ce0220030030bb0170ab0130af00b0b300f0b70c202e0d203a0df03f29633a29334f26333f2473132131f31e32ef1c71922ae2aa14f2cb0872a70f326b2670cb20e02724309347b1ef07f06a07305e4721b705318f03715b03715b03302a00311a0171370ff3770ff01f12b02e39604f29633a29334f26333f2473132131f31e32ef1c71922ae1622aa14f2cb0872a707b1170f326b0632670cb0be20e0a622e02724309f23b09321f08f1ef07f20707306a18a05e1aa05b1b70531c304718f04317f03715b03302a0ea02211a0031330171370130ff00b10b00f12b01f02e10203a15603f18331b2933072632fb2472e32131f31e32c71c729b28616214f08708707b07b0630630cb2170a61cf09f19f1ef07f17314216712f1b70531130430e30330e30330d70ce0bb0030ab0130b70ff00b0c301f0d23b211f31b2933072632fb2472e32131f31e32c71c729b28616227314f08708707b07b1170f30630632270cb2172020a60270271cf09f1b309319f08f18707f17307316714205e12f05b1230531130470f70430e70370e30330d70ce0220030030bb0170ab0130af00b0b300f0b701f0c30d203a0df03f0fb04b3062622fa2462e22121f21e22c61c629a19228627214e08607a07a1160f22260ca0be2020261b209218620607216612e1421221c20460f60360d602a0d602a0ce0020aa0160ae00a0fe10a00e0d202e0de39a0063062622fa2462e22121f21e22c61c629a19228627214e08608607a07a1160f20620622260ca2160be2020260261ce09e1b209219e08e18607e17207216606a14212e05a1220521120460f60420e60360e20320d602a0ce0020020ba0160aa0120ae00a0b200e0b601e0c202e0d20de03e0fa04a10e04e26233e2463122121f21e22ee1c62da1922ae16214e2ca2a607a1160f226a0ca25620e0a624209221e07e47e1de06a05a05e05248218e04215a02a0ea02a0ea02200201213600a10a39240a12a03a10203e49a00626233e2463122121f21e22ee1c62da1922ae16214e2ca0862a607a1160f226a0622660ca2560be20e0a602624209e23a09221e08e1ee07e2060721de06a18a05e05a1b60521c204618e04217e03615a03214a02a0ea0220021320161360120fe00a10a00e12a01e13e02e10203a03e18204a17604e17a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem ec72 : enclosed d.m (cross [⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩] (d.K ++ d.I)) zE :=
  packed 945 0x4923de37e3622ea3462ea3022f22d22c229631b3062622462e22121f21e229a1921622730861160f22262560be2021ce0271b221e08e18607214205e14205e12f1220f60460e60363d215a0320030220ba3760b64923de37e3622ea3462ea3022f22d22c229631b3062622fa2462e22121f21e22c61c629a19228616227308608607a07a1160f20620622260ca2160be2020a60271ce09e1b209219e08e18607e17207216606a14205e12f1220521120460f60420e60360e20320d602a0ce0220030ba0160aa0120ae00a3de37e36237a3462ea3022f22d22c229633a29326233e3122121f21e22ee1922ae2aa14f2a60f226a0ca4ca20e0a609e02709247a1ee07e1de05e1aa05e1aa05b05204218e03615a4ea3d214a00311a01649601e3de37e36237a3462ea3022f22d22c229633a29326233e2463122121f21e22ee1c62da1922ae1622aa14f0862a607a1160f226a0622660ca2560be20e0a622e02709e23a09221e08e1ee07e2060721de06a18a05e1aa05b0521c204618e04217e03615a03214a02a0ea02211a0030161360120fe00a10a37e36237a3462ea3022f22d22c229631b2933072fa2462121f21e22c61c628616214f08707a06206221620e0a60271b21cf19e1ee07e17206a12f05b12f05b1231120e60420e20324f314a02a0bb0030aa4120c237e36237a3462ea3022f22d22c229631b2933072fa2462e22121f21e22c61c629a19228616227314f08707a07a1160f20620622260ca2160be2020a60270271cf1b209219e08e18607e17207216606a14205e12f05b1231120460f60420e60360e20320d602a0ce0220030030bb0aa0120ae00a0b200e36237a3462ea3022f22d22c229633a29334f2632463121f21e22ee1c62da1622aa2cb0871160622660be4c222e02709209f08e4be20607218a05b1b705b1b705304603617e03214a0034160ea0171330120fe02e36237a3462ea3022f22d22c229633a29334f2632463122121f21e22ee1c62da1922ae1622aa14f2cb08707a1160f226a0622660ca2560be20e0a622e02724309f09221e08e1ee07e2060721de06a18a05e1aa05b1b705304618e04217e03615a03214a02a0ea02211a0031330170120fe00a10a00e12a2ea3462ea3022f22d22c229631b2933072632fb2e22121e22c61c629a19227314f08707b0f22260ca20222e0271cf19e1b318620607216605e1230531230531130f60e20360d602a11a0ea0220ab0170ae40a0d22ea3462ea3022f22d22c229631b2933072632fb2e22121f21e22c61c629a19228616227314f08708707b1160f20620622260ca2160be2020a60270271cf09f1b319e08e18607e17207216606a14205e12f05b1230531130f60420e60360e20320d602a0ce0220030030bb0170ab0ae00a0b200e0b601e3462ea3022f22d22c229633a29334f26333f2472121f22ee1c62da1922ae14f2cb2a707b26a0ca2560a64da24309f08e09307e47e1de06a1aa0531c30531c304704203215a02a0ea4e741e11a01313700a10a03a3462ea3022f22d22c229633a29334f26333f2472121f21e22ee1c62da1922ae1622aa14f2cb0872a707b0f226a0622660ca2560be20e0a622e02724309f23b09308e1ee07e2060721de06a18a05e1aa05b1b70531c304704217e03615a03214a02a0ea02211a00313301713701300a10a00e12a01e13e2ea3022f22d22c229631b2933072632fb2472e31f21e21c629a19228616208708707b1170622160be02724309f1b318619f1721de06a14205b1130471130470f70e60d60320ce0220ab11a0030af0130b23ae0df2ea3022f22d22c229631b2933072632fb2472e31f21e22c61c629a19228616227314f08708707b07b1170620622260ca2160be2020a60270271cf09f1b309319f18607e17207216606a14205e12f05b1230531130470f70e60360e20320d602a0ce0220030030bb0170ab0130af0b200e0b601e0c202e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem encE : enclosed d.m d.events zE :=
  ec0.more (ec8.more (ec16.more (ec24.more (ec32.more (ec40.more (ec48.more (ec56.more (ec64.more (ec72)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE0 : apartBoxes d.m [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩,⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩,⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE18 : apartBoxes d.m [⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩,⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩,⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE36 : apartBoxes d.m [⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩,⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩,⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE54 : apartBoxes d.m [⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩,⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE72 : apartBoxes d.m [⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩] zE :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem loE : apartBoxes d.m d.C zE :=
  loE0.append (loE18.append (loE36.append (loE54.append (loE72))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE0 : apartBoxes d.m [⟨cn 0,⟨3,1,0⟩,cn 2,cn 3⟩,⟨⟨4,1,0⟩,⟨4,1,0⟩,cn 2,cn 2⟩,⟨⟨5,1,0⟩,⟨6,1,0⟩,cn 1,cn 2⟩,⟨⟨7,1,0⟩,⟨10,2,0⟩,cn 1,cn 1⟩,⟨⟨11,2,0⟩,⟨12,2,0⟩,cn 0,cn 1⟩,⟨⟨13,2,0⟩,⟨16,2,0⟩,cn 0,cn 0⟩,⟨⟨13,2,0⟩,⟨18,3,0⟩,cn 7,cn 7⟩,⟨⟨19,3,0⟩,⟨20,3,0⟩,cn 6,cn 7⟩,⟨⟨21,3,0⟩,⟨21,3,0⟩,cn 6,cn 6⟩,⟨⟨22,3,0⟩,⟨26,4,0⟩,cn 5,cn 6⟩,⟨⟨27,4,0⟩,⟨27,4,0⟩,cn 5,cn 5⟩,⟨⟨28,4,0⟩,⟨29,4,0⟩,cn 4,cn 5⟩,⟨⟨30,4,0⟩,⟨31,4,0⟩,cn 4,cn 4⟩,⟨⟨32,4,0⟩,⟨35,5,0⟩,cn 3,cn 4⟩,⟨⟨36,5,0⟩,⟨36,5,0⟩,cn 3,cn 3⟩,⟨⟨37,5,0⟩,⟨38,5,0⟩,cn 2,cn 3⟩,⟨⟨39,5,0⟩,⟨42,6,0⟩,cn 2,cn 2⟩,⟨⟨43,6,0⟩,⟨44,6,0⟩,cn 1,cn 2⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE18 : apartBoxes d.m [⟨⟨45,6,0⟩,⟨45,6,0⟩,cn 1,cn 1⟩,⟨⟨46,6,0⟩,⟨48,6,0⟩,cn 0,cn 1⟩,⟨⟨49,6,0⟩,⟨53,7,0⟩,cn 0,cn 0⟩,⟨⟨51,7,0⟩,⟨53,7,0⟩,cn 7,cn 7⟩,⟨⟨54,7,0⟩,⟨58,8,0⟩,cn 6,cn 7⟩,⟨⟨59,8,0⟩,⟨59,8,0⟩,cn 6,cn 6⟩,⟨⟨60,8,0⟩,⟨61,8,0⟩,cn 5,cn 6⟩,⟨⟨62,8,0⟩,⟨63,8,0⟩,cn 5,cn 5⟩,⟨⟨64,8,0⟩,⟨67,9,0⟩,cn 4,cn 5⟩,⟨⟨68,9,0⟩,⟨68,9,0⟩,cn 4,cn 4⟩,⟨⟨69,9,0⟩,⟨70,9,0⟩,cn 3,cn 4⟩,⟨⟨71,9,0⟩,⟨74,10,0⟩,cn 3,cn 3⟩,⟨⟨75,10,0⟩,⟨76,10,0⟩,cn 2,cn 3⟩,⟨⟨77,10,0⟩,⟨77,10,0⟩,cn 2,cn 2⟩,⟨⟨78,10,0⟩,⟨80,10,0⟩,cn 1,cn 2⟩,⟨⟨81,10,0⟩,⟨83,11,0⟩,cn 1,cn 1⟩,⟨⟨84,11,0⟩,⟨85,11,0⟩,cn 0,cn 1⟩,⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 0,cn 0⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE36 : apartBoxes d.m [⟨⟨86,11,0⟩,⟨91,12,0⟩,cn 7,cn 7⟩,⟨⟨92,12,0⟩,⟨93,12,0⟩,cn 6,cn 7⟩,⟨⟨94,12,0⟩,⟨95,12,0⟩,cn 6,cn 6⟩,⟨⟨96,12,0⟩,⟨99,13,0⟩,cn 5,cn 6⟩,⟨⟨100,13,0⟩,⟨100,13,0⟩,cn 5,cn 5⟩,⟨⟨101,13,0⟩,⟨102,13,0⟩,cn 4,cn 5⟩,⟨⟨103,13,0⟩,⟨106,14,0⟩,cn 4,cn 4⟩,⟨⟨107,14,0⟩,⟨108,14,0⟩,cn 3,cn 4⟩,⟨⟨109,14,0⟩,⟨109,14,0⟩,cn 3,cn 3⟩,⟨⟨110,14,0⟩,⟨112,14,0⟩,cn 2,cn 3⟩,⟨⟨113,14,0⟩,⟨115,15,0⟩,cn 2,cn 2⟩,⟨⟨116,15,0⟩,⟨117,15,0⟩,cn 1,cn 2⟩,⟨⟨118,15,0⟩,⟨118,15,0⟩,cn 1,cn 1⟩,⟨⟨119,15,0⟩,⟨123,16,0⟩,cn 0,cn 1⟩,⟨⟨124,16,0⟩,⟨126,16,0⟩,cn 0,cn 0⟩,⟨⟨124,16,0⟩,⟨127,16,0⟩,cn 7,cn 7⟩,⟨⟨128,16,0⟩,⟨131,17,0⟩,cn 6,cn 7⟩,⟨⟨132,17,0⟩,⟨132,17,0⟩,cn 6,cn 6⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE54 : apartBoxes d.m [⟨⟨133,17,0⟩,⟨134,17,0⟩,cn 5,cn 6⟩,⟨⟨135,17,0⟩,⟨138,18,0⟩,cn 5,cn 5⟩,⟨⟨139,18,0⟩,⟨140,18,0⟩,cn 4,cn 5⟩,⟨⟨141,18,0⟩,⟨141,18,0⟩,cn 4,cn 4⟩,⟨⟨142,18,0⟩,⟨144,18,0⟩,cn 3,cn 4⟩,⟨⟨145,18,0⟩,⟨147,19,0⟩,cn 3,cn 3⟩,⟨⟨148,19,0⟩,⟨149,19,0⟩,cn 2,cn 3⟩,⟨⟨150,19,0⟩,⟨150,19,0⟩,cn 2,cn 2⟩,⟨⟨151,19,0⟩,⟨155,20,0⟩,cn 1,cn 2⟩,⟨⟨156,20,0⟩,⟨156,20,0⟩,cn 1,cn 1⟩,⟨⟨157,20,0⟩,⟨158,20,0⟩,cn 0,cn 1⟩,⟨⟨159,20,0⟩,⟨164,21,0⟩,cn 0,cn 0⟩,⟨⟨160,20,0⟩,⟨164,21,0⟩,cn 7,cn 7⟩,⟨⟨165,21,0⟩,⟨166,21,0⟩,cn 6,cn 7⟩,⟨⟨167,21,0⟩,⟨170,22,0⟩,cn 6,cn 6⟩,⟨⟨171,22,0⟩,⟨172,22,0⟩,cn 5,cn 6⟩,⟨⟨173,22,0⟩,⟨173,22,0⟩,cn 5,cn 5⟩,⟨⟨174,22,0⟩,⟨176,22,0⟩,cn 4,cn 5⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE72 : apartBoxes d.m [⟨⟨177,22,0⟩,⟨179,23,0⟩,cn 4,cn 4⟩,⟨⟨180,23,0⟩,⟨181,23,0⟩,cn 3,cn 4⟩,⟨⟨182,23,0⟩,⟨182,23,0⟩,cn 3,cn 3⟩,⟨⟨183,23,0⟩,⟨187,24,0⟩,cn 2,cn 3⟩,⟨⟨188,24,0⟩,⟨188,24,0⟩,cn 2,cn 2⟩,⟨⟨189,24,0⟩,⟨190,24,0⟩,cn 1,cn 2⟩,⟨⟨191,24,0⟩,⟨192,24,0⟩,cn 1,cn 1⟩] (d.fall zE) :=
  clear_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem hiE : apartBoxes d.m d.C (d.fall zE) :=
  hiE0.append (hiE18.append (hiE36.append (hiE54.append (hiE72))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okBase : d.base = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okSizes : d.sizes = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okVary : d.vary = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem okFill : d.fill g = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem sol : d.Universal :=
  d.finish g okBase okSizes okVary okFill (encO.restrict loO) (encO.moved hiO)
      (encE.restrict loE) (encE.moved hiE)

end L40

end Finch.Diagrams


namespace Finch.Diagrams

theorem useCase {Q A B X Y : ℤ} (h : Target X (2*X*Q+Y)) (ha : A=X) (hb : B=Y) :
    Target A (2*A*Q+B) := by rwa [ha,hb]

theorem cs32 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (3) (2*(3)*Q+(2)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us321 0 X Y (by omega) hx hy using 1 <;> simp only [ps321,Form.v,cn] <;> ring
  · subst Q; convert us322 0 X Y (by omega) hx hy using 1 <;> simp only [ps322,Form.v,cn] <;> ring
  · subst Q; convert us323 0 X Y (by omega) hx hy using 1 <;> simp only [ps323,Form.v,cn] <;> ring
  · convert us324 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps324,Form.v,cn] <;> ring

theorem cs33 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (3) (2*(3)*Q+(3)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us331 0 X Y (by omega) hx hy using 1 <;> simp only [ps331,Form.v,cn] <;> ring
  · subst Q; convert us332 0 X Y (by omega) hx hy using 1 <;> simp only [ps332,Form.v,cn] <;> ring
  · subst Q; convert us333 0 X Y (by omega) hx hy using 1 <;> simp only [ps333,Form.v,cn] <;> ring
  · convert us334 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps334,Form.v,cn] <;> ring

theorem cs34 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (3) (2*(3)*Q+(4)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us341 0 X Y (by omega) hx hy using 1 <;> simp only [ps341,Form.v,cn] <;> ring
  · subst Q; convert us342 0 X Y (by omega) hx hy using 1 <;> simp only [ps342,Form.v,cn] <;> ring
  · subst Q; convert us343 0 X Y (by omega) hx hy using 1 <;> simp only [ps343,Form.v,cn] <;> ring
  · convert us344 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps344,Form.v,cn] <;> ring

theorem cs35 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (3) (2*(3)*Q+(5)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us351 0 X Y (by omega) hx hy using 1 <;> simp only [ps351,Form.v,cn] <;> ring
  · subst Q; convert us352 0 X Y (by omega) hx hy using 1 <;> simp only [ps352,Form.v,cn] <;> ring
  · subst Q; convert us353 0 X Y (by omega) hx hy using 1 <;> simp only [ps353,Form.v,cn] <;> ring
  · convert us354 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps354,Form.v,cn] <;> ring

theorem cs41 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(1)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us411 0 X Y (by omega) hx hy using 1 <;> simp only [ps411,Form.v,cn] <;> ring
  · subst Q; convert us412 0 X Y (by omega) hx hy using 1 <;> simp only [ps412,Form.v,cn] <;> ring
  · subst Q; convert us413 0 X Y (by omega) hx hy using 1 <;> simp only [ps413,Form.v,cn] <;> ring
  · convert us414 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps414,Form.v,cn] <;> ring

theorem cs42 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(2)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us421 0 X Y (by omega) hx hy using 1 <;> simp only [ps421,Form.v,cn] <;> ring
  · subst Q; convert us422 0 X Y (by omega) hx hy using 1 <;> simp only [ps422,Form.v,cn] <;> ring
  · subst Q; convert us423 0 X Y (by omega) hx hy using 1 <;> simp only [ps423,Form.v,cn] <;> ring
  · convert us424 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps424,Form.v,cn] <;> ring

theorem cs43 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(3)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us431 0 X Y (by omega) hx hy using 1 <;> simp only [ps431,Form.v,cn] <;> ring
  · subst Q; convert us432 0 X Y (by omega) hx hy using 1 <;> simp only [ps432,Form.v,cn] <;> ring
  · subst Q; convert us433 0 X Y (by omega) hx hy using 1 <;> simp only [ps433,Form.v,cn] <;> ring
  · convert us434 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps434,Form.v,cn] <;> ring

theorem cs44 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(4)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us441 0 X Y (by omega) hx hy using 1 <;> simp only [ps441,Form.v,cn] <;> ring
  · subst Q; convert us442 0 X Y (by omega) hx hy using 1 <;> simp only [ps442,Form.v,cn] <;> ring
  · subst Q; convert us443 0 X Y (by omega) hx hy using 1 <;> simp only [ps443,Form.v,cn] <;> ring
  · convert us444 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps444,Form.v,cn] <;> ring

theorem cs45 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(5)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us451 0 X Y (by omega) hx hy using 1 <;> simp only [ps451,Form.v,cn] <;> ring
  · subst Q; convert us452 0 X Y (by omega) hx hy using 1 <;> simp only [ps452,Form.v,cn] <;> ring
  · subst Q; convert us453 0 X Y (by omega) hx hy using 1 <;> simp only [ps453,Form.v,cn] <;> ring
  · convert us454 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps454,Form.v,cn] <;> ring

theorem cs46 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(6)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us461 0 X Y (by omega) hx hy using 1 <;> simp only [ps461,Form.v,cn] <;> ring
  · subst Q; convert us462 0 X Y (by omega) hx hy using 1 <;> simp only [ps462,Form.v,cn] <;> ring
  · subst Q; convert us463 0 X Y (by omega) hx hy using 1 <;> simp only [ps463,Form.v,cn] <;> ring
  · convert us464 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps464,Form.v,cn] <;> ring

theorem cs47 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (4) (2*(4)*Q+(7)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert us471 0 X Y (by omega) hx hy using 1 <;> simp only [ps471,Form.v,cn] <;> ring
  · subst Q; convert us472 0 X Y (by omega) hx hy using 1 <;> simp only [ps472,Form.v,cn] <;> ring
  · subst Q; convert us473 0 X Y (by omega) hx hy using 1 <;> simp only [ps473,Form.v,cn] <;> ring
  · convert us474 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ps474,Form.v,cn] <;> ring

theorem cl0 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(0)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ul01 0 X Y (by omega) hx hy using 1 <;> simp only [pl01,Form.v,cn] <;> ring
  · subst Q; convert ul02 0 X Y (by omega) hx hy using 1 <;> simp only [pl02,Form.v,cn] <;> ring
  · subst Q; convert ul03 0 X Y (by omega) hx hy using 1 <;> simp only [pl03,Form.v,cn] <;> ring
  · convert ul04 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [pl04,Form.v,cn] <;> ring

theorem cl1 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(1)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ul11 0 X Y (by omega) hx hy using 1 <;> simp only [pl11,Form.v,cn] <;> ring
  · subst Q; convert ul12 0 X Y (by omega) hx hy using 1 <;> simp only [pl12,Form.v,cn] <;> ring
  · subst Q; convert ul13 0 X Y (by omega) hx hy using 1 <;> simp only [pl13,Form.v,cn] <;> ring
  · convert ul14 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [pl14,Form.v,cn] <;> ring

theorem cl2 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(2)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ul21 0 X Y (by omega) hx hy using 1 <;> simp only [pl21,Form.v,cn] <;> ring
  · subst Q; convert ul22 0 X Y (by omega) hx hy using 1 <;> simp only [pl22,Form.v,cn] <;> ring
  · subst Q; convert ul23 0 X Y (by omega) hx hy using 1 <;> simp only [pl23,Form.v,cn] <;> ring
  · convert ul24 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [pl24,Form.v,cn] <;> ring

theorem cl3 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (6+2*X+1*Y) (2*(6+2*X+1*Y)*Q+(3+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ul31 0 X Y (by omega) hx hy using 1 <;> simp only [pl31,Form.v,cn] <;> ring
  · subst Q; convert ul32 0 X Y (by omega) hx hy using 1 <;> simp only [pl32,Form.v,cn] <;> ring
  · subst Q; convert ul33 0 X Y (by omega) hx hy using 1 <;> simp only [pl33,Form.v,cn] <;> ring
  · convert ul34 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [pl34,Form.v,cn] <;> ring

theorem ceq (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+2*X) (2*(5+2*X)*Q+(3+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ueq1 0 X Y (by omega) hx hy using 1 <;> simp only [peq1,Form.v,cn] <;> ring
  · subst Q; convert ueq2 0 X Y (by omega) hx hy using 1 <;> simp only [peq2,Form.v,cn] <;> ring
  · subst Q; convert ueq3 0 X Y (by omega) hx hy using 1 <;> simp only [peq3,Form.v,cn] <;> ring
  · convert ueq4 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [peq4,Form.v,cn] <;> ring

theorem cmid (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (6+2*X+1*Y) (2*(6+2*X+1*Y)*Q+(4+1*X+1*Y)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert umid1 0 X Y (by omega) hx hy using 1 <;> simp only [pmid1,Form.v,cn] <;> ring
  · subst Q; convert umid2 0 X Y (by omega) hx hy using 1 <;> simp only [pmid2,Form.v,cn] <;> ring
  · subst Q; convert umid3 0 X Y (by omega) hx hy using 1 <;> simp only [pmid3,Form.v,cn] <;> ring
  · convert umid4 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [pmid4,Form.v,cn] <;> ring

theorem ch0 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(4+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert uh01 0 X Y (by omega) hx hy using 1 <;> simp only [ph01,Form.v,cn] <;> ring
  · subst Q; convert uh02 0 X Y (by omega) hx hy using 1 <;> simp only [ph02,Form.v,cn] <;> ring
  · subst Q; convert uh03 0 X Y (by omega) hx hy using 1 <;> simp only [ph03,Form.v,cn] <;> ring
  · convert uh04 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ph04,Form.v,cn] <;> ring

theorem ch1 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(5+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert uh11 0 X Y (by omega) hx hy using 1 <;> simp only [ph11,Form.v,cn] <;> ring
  · subst Q; convert uh12 0 X Y (by omega) hx hy using 1 <;> simp only [ph12,Form.v,cn] <;> ring
  · subst Q; convert uh13 0 X Y (by omega) hx hy using 1 <;> simp only [ph13,Form.v,cn] <;> ring
  · convert uh14 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ph14,Form.v,cn] <;> ring

theorem ch2 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(6+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert uh21 0 X Y (by omega) hx hy using 1 <;> simp only [ph21,Form.v,cn] <;> ring
  · subst Q; convert uh22 0 X Y (by omega) hx hy using 1 <;> simp only [ph22,Form.v,cn] <;> ring
  · subst Q; convert uh23 0 X Y (by omega) hx hy using 1 <;> simp only [ph23,Form.v,cn] <;> ring
  · convert uh24 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ph24,Form.v,cn] <;> ring

theorem ch3 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(7+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert uh31 0 X Y (by omega) hx hy using 1 <;> simp only [ph31,Form.v,cn] <;> ring
  · subst Q; convert uh32 0 X Y (by omega) hx hy using 1 <;> simp only [ph32,Form.v,cn] <;> ring
  · subst Q; convert uh33 0 X Y (by omega) hx hy using 1 <;> simp only [ph33,Form.v,cn] <;> ring
  · convert uh34 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ph34,Form.v,cn] <;> ring

theorem ch4 (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X) (2*(5+1*X)*Q+(8+1*X)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert uh41 0 X Y (by omega) hx hy using 1 <;> simp only [ph41,Form.v,cn] <;> ring
  · subst Q; convert uh42 0 X Y (by omega) hx hy using 1 <;> simp only [ph42,Form.v,cn] <;> ring
  · subst Q; convert uh43 0 X Y (by omega) hx hy using 1 <;> simp only [ph43,Form.v,cn] <;> ring
  · convert uh44 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [ph44,Form.v,cn] <;> ring

theorem clast (Q X Y : ℤ) (hq : 1 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Target (5+1*X+1*Y) (2*(5+1*X+1*Y)*Q+(9+2*X+1*Y)) := by
  rcases show Q=1 ∨ Q=2 ∨ Q=3 ∨ 4≤Q by omega with h|h|h|h
  · subst Q; convert ulast1 0 X Y (by omega) hx hy using 1 <;> simp only [plast1,Form.v,cn] <;> ring
  · subst Q; convert ulast2 0 X Y (by omega) hx hy using 1 <;> simp only [plast2,Form.v,cn] <;> ring
  · subst Q; convert ulast3 0 X Y (by omega) hx hy using 1 <;> simp only [plast3,Form.v,cn] <;> ring
  · convert ulast4 (Q-4) X Y (by omega) hx hy using 1 <;> simp only [plast4,Form.v,cn] <;> ring

theorem cw10 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 1 (2*1*Q+0) := by
  by_cases hu : 4 ≤ Q
  · convert uw10 (Q-4) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw10,Form.v,cn] <;> ring
  have : Q ≤ 3 := by omega
  interval_cases Q
  · exact tiny1_2
  · exact tiny1_4
  · exact tiny1_6

theorem cw20 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 2 (2*2*Q+0) := by
  by_cases hu : 4 ≤ Q
  · convert uw20 (Q-4) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw20,Form.v,cn] <;> ring
  have : Q ≤ 3 := by omega
  interval_cases Q
  · exact tiny2_4
  · exact tiny2_8
  · exact tiny2_12

theorem cw21 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 2 (2*2*Q+1) := by
  by_cases hu : 2 ≤ Q
  · convert uw21 (Q-2) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw21,Form.v,cn] <;> ring
  have : Q ≤ 1 := by omega
  interval_cases Q
  · exact tiny2_5

theorem cw22 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 2 (2*2*Q+2) := by
  by_cases hu : 2 ≤ Q
  · convert uw22 (Q-2) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw22,Form.v,cn] <;> ring
  have : Q ≤ 1 := by omega
  interval_cases Q
  · exact tiny2_6

theorem cw23 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 2 (2*2*Q+3) := by
  by_cases hu : 3 ≤ Q
  · convert uw23 (Q-3) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw23,Form.v,cn] <;> ring
  have : Q ≤ 2 := by omega
  interval_cases Q
  · exact tiny2_7
  · exact tiny2_11

theorem cw30 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 3 (2*3*Q+0) := by
  by_cases hu : 8 ≤ Q
  · convert L30.sol (Q-8) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [L30.d,Form.v,cn] <;> ring
  have : Q ≤ 7 := by omega
  interval_cases Q
  · exact tiny3_6
  · exact tiny3_12
  · exact tiny3_18
  · exact tiny3_24
  · exact tiny3_30
  · exact tiny3_36
  · exact tiny3_42

theorem cw31 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 3 (2*3*Q+1) := by
  by_cases hu : 8 ≤ Q
  · convert uw31 (Q-8) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [pw31,Form.v,cn] <;> ring
  have : Q ≤ 7 := by omega
  interval_cases Q
  · exact tiny3_7
  · exact tiny3_13
  · exact tiny3_19
  · exact tiny3_25
  · exact tiny3_31
  · exact tiny3_37
  · exact tiny3_43

theorem cw40 (Q : ℤ) (hq : 1 ≤ Q) :
    Target 4 (2*4*Q+0) := by
  by_cases hu : 8 ≤ Q
  · convert L40.sol (Q-8) 0 0 (by omega) le_rfl le_rfl using 1 <;>
      simp only [L40.d,Form.v,cn] <;> ring
  have : Q ≤ 7 := by omega
  interval_cases Q
  · exact tiny4_8
  · exact tiny4_16
  · exact tiny4_24
  · exact tiny4_32
  · exact tiny4_40
  · exact tiny4_48
  · exact tiny4_56

theorem small2 (Q r : ℤ) (hq : 1 ≤ Q) (hl : 0 ≤ r) (hr : r < 4) :
    Target 2 (2*2*Q+r) := by
  interval_cases r
  · exact cw20 Q hq
  · exact cw21 Q hq
  · exact cw22 Q hq
  · exact cw23 Q hq

theorem small3 (Q r : ℤ) (hq : 1 ≤ Q) (hl : 0 ≤ r) (hr : r < 6) :
    Target 3 (2*3*Q+r) := by
  interval_cases r
  · exact cw30 Q hq
  · exact cw31 Q hq
  · exact cs32 Q 0 0 hq le_rfl le_rfl
  · exact cs33 Q 0 0 hq le_rfl le_rfl
  · exact cs34 Q 0 0 hq le_rfl le_rfl
  · exact cs35 Q 0 0 hq le_rfl le_rfl

theorem small4 (Q r : ℤ) (hq : 1 ≤ Q) (hl : 0 ≤ r) (hr : r < 8) :
    Target 4 (2*4*Q+r) := by
  interval_cases r
  · exact cw40 Q hq
  · exact cs41 Q 0 0 hq le_rfl le_rfl
  · exact cs42 Q 0 0 hq le_rfl le_rfl
  · exact cs43 Q 0 0 hq le_rfl le_rfl
  · exact cs44 Q 0 0 hq le_rfl le_rfl
  · exact cs45 Q 0 0 hq le_rfl le_rfl
  · exact cs46 Q 0 0 hq le_rfl le_rfl
  · exact cs47 Q 0 0 hq le_rfl le_rfl

theorem big (Q a r : ℤ) (hq : 1 ≤ Q) (ha : 5 ≤ a) (hr : 0 ≤ r) (hr' : r < 2*a) :
    Target a (2*a*Q+r) := by
  by_cases hl0 : r=0
  · exact useCase (cl0 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hl1 : r=1
  · exact useCase (cl1 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hl2 : r=2
  · exact useCase (cl2 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hl3 : 2*r≤a
  · exact useCase (cl3 Q (r-3) (a-2*r) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases heq : 2*r=a+1
  · exact useCase (ceq Q (r-3) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hmid : r≤a-2
  · exact useCase (cmid Q (a-r-2) (2*r-a-2) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hh0 : r=a-1
  · exact useCase (ch0 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hh1 : r=a+0
  · exact useCase (ch1 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hh2 : r=a+1
  · exact useCase (ch2 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hh3 : r=a+2
  · exact useCase (ch3 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  by_cases hh4 : r=a+3
  · exact useCase (ch4 Q (a-5) (0) hq (by omega) (by omega)) (by omega) (by omega)
  exact useCase (clast Q (r-a-4) (2*a-1-r) hq (by omega) (by omega)) (by omega) (by omega)

theorem close (a b : ℤ) (ha : 0<a) (hb : a<b) (h : 1<a ∨ a=1 ∧ b%2=0) : Target a b := by
  by_cases hsmall : b < 2*a
  · convert uzero 0 (b-a-1) (2*a-b-1) le_rfl (by omega) (by omega) using 1 <;>
      simp only [pzero,Form.v,cn] <;> ring
  let Q := b / (2*a)
  let r := b % (2*a)
  have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (show 0 < 2*a by omega)).mpr (by omega)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega : 2*a ≠ 0)
  have hr' : r < 2*a := Int.emod_lt_of_pos _ (by omega)
  have he : 2*a*Q+r=b := Int.mul_ediv_add_emod _ _
  rw [←he]
  rcases show a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ 5≤a by omega with h'|h'|h'|h'|h'
  · have : r=0 := by dsimp only [r]; rw [h']; norm_num;omega
    rw [h',this];exact cw10 Q hq
  · rw [h'];exact small2 Q r hq hr (by omega)
  · rw [h'];exact small3 Q r hq hr (by omega)
  · rw [h'];exact small4 Q r hq hr (by omega)
  · exact big Q a r hq h' hr hr'

end Finch.Diagrams

theorem OMA.solution : OMA.R_mo_470827_R1.H2 := by
  intro a b ha hb h u hu
  apply Finch.Target.regular _ ha hb hu
  exact Finch.Diagrams.close _ _ (by omega) (by omega) (by omega)
