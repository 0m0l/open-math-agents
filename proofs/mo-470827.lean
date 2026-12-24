import OMAStatements.S_mo_470827
import Mathlib

-- Problem: On s-additive sequences (mo-470827)
-- Credit: @Halldon
/-!
# All two-seed zero-additive sequences are regular

Finch's question (1992), also Conjecture 1 of van Berkel and Bosma,
Periodicity conjectures for all 2-sumfree sequences, arXiv 2609.18522.

## Reading the proof

We describe the set of chosen numbers before enumerating it. Below b only
a is present. From b on, the set must be the complement of its translate
by a and its sums of two distinct elements, taken together. This condition
is triangular, so it determines the greedy sequence uniquely. The lemma
regular transfers eventual periodicity of membership to first differences.

Write b = 2a q + r with 0 ≤ r < 2a. Measure offsets from b in a grid
  i P + 2a j + t,     0 ≤ i,  0 ≤ j,  0 ≤ t < 2a,  2a j + t < P.
A suitable period has the form P = 2a k q + X with k equal to 3 or 4
and X affine in a,r. Although P depends on a product of two parameters,
introducing both carries in addition leaves only linear inequalities for
each pair of carry values. The lemmas in Blocks and the bridge to the
linear formulas justify this change of coordinates.

There are 21 families and 19 exceptional seed pairs. The latter use a
finite window with bits for membership. For each family the predicate
bodyF, restricted to the grid, specifies the entire sequence including
its transient part. In the linear forms, variables 0 through 6 stand for
a, q, r, floor(q/2), i, j, t. The lists singles and pairs give explicit
affine witnesses for the sums needed at every omitted position. The four
checks in each family exclude, in order, a change after block 2q+12,
a collision with a translate, a collision with a sum of distinct terms,
and an omitted position for which no witness works.

## The arithmetic certificates

The predicates were found by studying runs within successive blocks and
checking projected integer sets with isl. Z3, Fourier elimination and
propositional resolution helped find certificates. The Lean proof needs
none of these tools. It verifies the formulas, the weighted additions
and integer divisions, the Boolean gates, and every resolution inference
inside the logic. Each hexadecimal table is data. The theorem certify
works for arbitrary tables, including malformed ones. Only the arithmetic
and propositional conclusions checked by that theorem enter the proof.

Thanks to @journeyseeker29-dotcom for the Lean statement and to the prior
desk contributors, especially @Ho2ru for the affine subfamilies and
@survexman for the finite-window and periodicity observations.
-/

open OMA.S_mo_470827
namespace Finch

def Model (a b : ℕ) : Prop :=
  ∃ (s : ℕ → Prop) (P N : ℕ), 0 < P ∧ (∀ x, s x → b ≤ x) ∧
   (∀ x, b ≤ x → (s x ↔ ¬ ((∃ y, s y ∧ a+y=x) ∨
     ∃ y z, s y ∧ s z ∧ y ≠ z ∧ y+z=x))) ∧ ∀ x, N ≤ x → (s (x+P) ↔ s x)

def Legal (w P i j t : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ t ∧ t < w ∧ w*j+t < P

def Plus (a w l X : ℤ) (F : ℤ → ℤ → ℤ → Prop) (i j t : ℤ) : Prop :=
  ∃ u v z h g : ℤ, F u v z ∧ 0 ≤ h ∧ h ≤ 1 ∧
    i = u+h ∧ j = v-h*l+g ∧ t = z+a-h*X-w*g

def PairSum (w q r l X : ℤ) (F : ℤ → ℤ → ℤ → Prop) (i j t : ℤ) : Prop :=
  ∃ u v z d e f h g : ℤ, F u v z ∧ F d e f ∧ (u ≠ d ∨ v ≠ e ∨ z ≠ f) ∧
    0 ≤ h ∧ h ≤ 2 ∧ i = u+d+h ∧ j = v+e+q-h*l+g ∧ t = z+f+r-h*X-w*g

def Grid (a b : ℕ) : Prop :=
  ∃ (P : ℕ) (w q r l X : ℤ) (F : ℤ → ℤ → ℤ → Prop) (N : ℤ),
    b ≤ P ∧ 0 < w ∧ (b:ℤ) = w*q+r ∧ (P:ℤ) = w*l+X ∧
    (∀ i j t, F i j t → Legal w P i j t) ∧
    (∀ i j t, N ≤ i → (F (i+1) j t ↔ F i j t)) ∧
    (∀ i j t, Legal w P i j t →
      (F i j t ↔ ¬ (Plus a w l X F i j t ∨ PairSum w q r l X F i j t)))

namespace Enumerate

variable {a b : ℕ} {u : ℕ → ℕ} {s : ℕ → Prop}

def candidates (u : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | u (n-1) < m ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}

lemma chosen (hu : IsZeroAdditive a b u) (n : ℕ) (hn : 2 ≤ n) :
    u n ∈ candidates u n := by
  have ne : (candidates u n).Nonempty := by
    let M := (Finset.range n).sup u
    have hM (i : ℕ) (hi : i < n) : u i ≤ M :=
      Finset.le_sup (f := u) (Finset.mem_range.mpr hi)
    refine ⟨M+M+1, ?_, ?_⟩
    · have := hM (n-1) (by omega)
      omega
    · rintro ⟨i,j,hij,hj,e⟩
      have := hM i (by omega)
      have := hM j hj
      omega
  rw [hu.2.2 n hn]
  exact Nat.sInf_mem ne

lemma increasing (hab : a < b) (hu : IsZeroAdditive a b u) : StrictMono u := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n = 0
  · subst n
    rw [hu.1, hu.2.1]
    exact hab
  exact (chosen hu (n+1) (by omega)).1

lemma member_iff (ha : 0 < a) (hab : a < b) (hu : IsZeroAdditive a b u)
    (low : ∀ x, s x → b ≤ x)
    (rule : ∀ x, b ≤ x → (s x ↔ ¬ ((∃ y, s y ∧ a+y=x) ∨
      ∃ y z, s y ∧ s z ∧ y ≠ z ∧ y+z=x))) :
    ∀ x, s x ↔ ∃ n, 1 ≤ n ∧ u n = x := by
  have sm := increasing hab hu
  have pos (n : ℕ) : 0 < u n := by
    have := sm.monotone (Nat.zero_le n)
    rw [hu.1] at this
    omega
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    constructor
    · intro h
      have le := low x h
      have ex : ∃ n, x ≤ u n := ⟨x, sm.id_le x⟩
      let n := Nat.find ex
      have he : x ≤ u n := Nat.find_spec ex
      have hn : 1 ≤ n := by
        by_contra! hn
        rw [show n = 0 by omega, hu.1] at he
        omega
      refine ⟨n, hn, Nat.le_antisymm ?_ he⟩
      by_cases n1 : n = 1
      · rwa [n1, hu.2.1]
      rw [hu.2.2 n (by omega)]
      apply Nat.sInf_le
      refine ⟨?_, ?_⟩
      · exact Nat.lt_of_not_ge (Nat.find_min ex (show n-1 < n by omega))
      rintro ⟨i,j,hij,_,e⟩
      have hj := (ih (u j) (by have := pos i; omega)).2 ⟨j, by omega, rfl⟩
      apply (rule x le).1 h
      by_cases i0 : i = 0
      · rw [i0,hu.1] at e
        exact .inl ⟨_,hj,e⟩
      have hi := (ih (u i) (by have := pos j; omega)).2 ⟨i, by omega, rfl⟩
      exact .inr ⟨_,_,hi,hj,(sm hij).ne,e⟩
    · rintro ⟨n,hn,rfl⟩
      have hb : b ≤ u n := hu.2.1 ▸ sm.monotone hn
      apply (rule _ hb).2
      have bad (i j : ℕ) (hij : i ≠ j) (e : u i + u j = u n) : False := by
        have hin := sm.lt_iff_lt.mp (show u i < u n by have := pos j; omega)
        have hjn := sm.lt_iff_lt.mp (show u j < u n by have := pos i; omega)
        apply (chosen hu n (by omega)).2
        rcases Nat.lt_or_gt_of_ne hij with h|h
        · exact ⟨i,j,h,hjn,e⟩
        · exact ⟨j,i,h,hin,by omega⟩
      rintro (⟨y,hy,e⟩|⟨y,z,hy,hz,hne,e⟩)
      · obtain ⟨i,hi,rfl⟩ := (ih y (by omega)).1 hy
        exact bad 0 i (by omega) (by rw [hu.1]; exact e)
      · have := low y hy
        have := low z hz
        obtain ⟨i,_,rfl⟩ := (ih y (by omega)).1 hy
        obtain ⟨j,_,rfl⟩ := (ih z (by omega)).1 hz
        exact bad i j (fun h => hne (congrArg u h)) e


lemma shifts (sm : StrictMono u)
    (hs : ∀ x, s x ↔ ∃ n, 1 ≤ n ∧ u n = x)
    (P N : ℕ) (hp : 0 < P)
    (per : ∀ x, N ≤ x → (s (x+P) ↔ s x)) : OMA.S_mo_470827.IsRegular u := by
  have step (n : ℕ) (hn : N+1 ≤ n) : ∃ j, u j = u n + P := by
    have sn := (hs _).2 ⟨n, by omega, rfl⟩
    have nx : N ≤ u n := (show N ≤ n by omega).trans (sm.id_le n)
    obtain ⟨j,_,hj⟩ := (hs _).1 ((per _ nx).2 sn)
    exact ⟨j,hj⟩
  obtain ⟨j,hj⟩ := step (N+1) le_rfl
  have lj : N+1 < j := sm.lt_iff_lt.mp (by omega)
  let p := j - (N+1)
  have pp : 0 < p := by unfold p; omega
  have eq (n : ℕ) (hn : N+1 ≤ n) : u (n+p) = u n + P := by
    induction n, hn using Nat.le_induction with
    | base => rwa [show N+1+p = j by unfold p; omega]
    | succ n hn ih =>
      rw [show n+1+p = n+p+1 by omega]
      apply Nat.le_antisymm
      · obtain ⟨i,hi⟩ := step (n+1) (by omega)
        have hn' := sm (show n < n+1 by omega)
        have li : n+p < i := sm.lt_iff_lt.mp (by omega)
        exact (sm.monotone li).trans hi.le
      · have lt := sm (show n+p < n+p+1 by omega)
        let x := u (n+p+1) - P
        have nx : N ≤ u n := (show N ≤ n by omega).trans (sm.id_le n)
        have lx : u n < x := by unfold x; omega
        have xe : x + P = u (n+p+1) := by unfold x; omega
        have sx := (per x (by omega)).1 ((hs _).2 ⟨n+p+1, by omega, xe.symm⟩)
        obtain ⟨i,_,hi⟩ := (hs x).1 sx
        have li : n < i := sm.lt_iff_lt.mp (by omega)
        have : u (n+1) ≤ u i := sm.monotone li
        omega
  refine ⟨N+1, p, pp, ?_⟩
  intro n hn
  rw [show n+p+1 = n+1+p by omega, eq (n+1) (by omega), eq n hn]
  omega

end Enumerate

theorem regular {a b : ℕ} (ha : 0 < a) (hab : a < b) (h : Model a b)
    (u : ℕ → ℕ) (hu : IsZeroAdditive a b u) : OMA.S_mo_470827.IsRegular u := by
  obtain ⟨s,P,N,hp,low,rule,per⟩ := h
  exact Enumerate.shifts (Enumerate.increasing hab hu)
    (Enumerate.member_iff ha hab hu low rule) P N hp per

namespace Blocks

variable {w P b i j t u v z d e f l q r X : ℤ}

def value (w P b i j t : ℤ) : ℤ := b + i * P + (w * j + t)

def read (w P b : ℤ) (F : ℤ → ℤ → ℤ → Prop) (x : ℕ) : Prop :=
  ∃ i j t, F i j t ∧ value w P b i j t = x

lemma offset (hw : 0 < w) (h : Legal w P i j t) : 0 ≤ w*j+t :=
  add_nonneg (mul_nonneg hw.le h.2.1) h.2.2.1

lemma lower (hw : 0 < w) (hP : 0 ≤ P) (h : Legal w P i j t) :
    b ≤ value w P b i j t := by
  have h1 := mul_nonneg h.1 hP
  have h2 := offset hw h
  unfold value
  omega

lemma rep (hw : 0 < w) (hP : 0 < P) (x : ℤ) (hx : b ≤ x) :
    ∃ i j t, Legal w P i j t ∧ value w P b i j t = x := by
  let y := (x-b) % P
  have hy : 0 ≤ y := Int.emod_nonneg _ hP.ne'
  have h1 := Int.ediv_mul_add_emod (x-b) P
  have h2 := Int.ediv_mul_add_emod y w
  rw [mul_comm] at h2
  refine ⟨(x-b) / P, y / w, y % w, ⟨Int.ediv_nonneg (by omega) hP.le,
    Int.ediv_nonneg hy hw.le, Int.emod_nonneg _ hw.ne', Int.emod_lt_of_pos _ hw,?_⟩,?_⟩
  · rw [h2]
    exact Int.emod_lt_of_pos _ hP
  · rw [value,h2]
    unfold y
    omega

lemma leading (hw : 0 < w) (hP : 0 < P) (hx : Legal w P i j t) (hu : Legal w P u v z)
    (h : value w P b i j t ≤ value w P b u v z) : i ≤ u := by
  by_contra! e
  have hm := mul_le_mul_of_nonneg_right (show u+1 ≤ i by omega) hP.le
  unfold value at h
  linarith only [offset hw hx,hu.2.2.2.2,hm,h]

lemma uniq (hw : 0 < w) (hP : 0 < P) (hx : Legal w P i j t) (hu : Legal w P u v z)
    (h : value w P b i j t = value w P b u v z) : i=u ∧ j=v ∧ t=z := by
  have hi := le_antisymm (leading hw hP hx hu h.le) (leading hw hP hu hx h.ge)
  subst u
  unfold value at h
  have hj : j = v := by
    rcases lt_trichotomy j v with l|l|l
    · have hm := mul_le_mul_of_nonneg_left (show j+1 ≤ v by omega) hw.le
      linarith only [hx.2.2.2.1,hu.2.2.1,h,hm]
    · exact l
    · have hm := mul_le_mul_of_nonneg_left (show v+1 ≤ j by omega) hw.le
      linarith only [hu.2.2.2.1,hx.2.2.1,h,hm]
  subst v
  exact ⟨rfl,rfl,by omega⟩

/-- Add the carried blocks before reducing either of the two remainders. -/
lemma carry (hw : 0 < w) (hP : 0 < P) (hp : P = w*l + X)
    (hx : Legal w P i j t) (s c y m : ℤ) (h : 0 ≤ w*c+y) (h' : w*c+y < (m+1)*P) :
    value w P b i j t = b + s*P + (w*c+y) ↔
    ∃ h g : ℤ, 0 ≤ h ∧ h ≤ m ∧
      i = s+h ∧ j = c-h*l+g ∧ t = y-h*X-w*g := by
  unfold value
  constructor
  · intro eq
    refine ⟨i-s, j-c+(i-s)*l,?_,?_,by ring,by ring,?_⟩
    · by_contra! hn
      have hn' := mul_le_mul_of_nonneg_right (show i+1 ≤ s by omega) hP.le
      linarith only [hn',eq,h,hx.2.2.2.2]
    · by_contra! hn
      have hn' := mul_le_mul_of_nonneg_right (show s+(m+1) ≤ i by omega) hP.le
      linarith only [hn',eq,h',offset hw hx]
    · linear_combination eq - (i-s)*hp
  · rintro ⟨h,g,_,_,rfl,rfl,rfl⟩
    linear_combination h*hp

section Natural

variable {a b P x : ℕ} {F : ℤ → ℤ → ℤ → Prop}

lemma read_at (hw : 0 < w) (hP : 0 < (P:ℤ))
    (leg : ∀ i j t, F i j t → Legal w P i j t)
    (hx : Legal w P i j t) (vx : value w P b i j t = x) :
    read w P b F x ↔ F i j t := by
  constructor
  · rintro ⟨u,v,z,hu,vu⟩
    obtain ⟨rfl,rfl,rfl⟩ := uniq hw hP hx (leg _ _ _ hu) (vx.trans vu.symm)
    exact hu
  · exact fun h => ⟨i,j,t,h,vx⟩

lemma make (hw : 0 < w) (hP : 0 < (P:ℤ))
    (leg : ∀ i j t, F i j t → Legal w P i j t) (h : F i j t) :
    ∃ y : ℕ, read w P b F y ∧ value w P b i j t = y := by
  have e := Int.toNat_of_nonneg <| (Int.natCast_nonneg b).trans (lower hw hP.le (leg _ _ _ h))
  exact ⟨_,⟨i,j,t,h,e.symm⟩,e.symm⟩

lemma plus_iff (hw : 0 < w) (hP : 0 < (P:ℤ)) (ha : a ≤ P) (hp : (P:ℤ) = w*l + X)
    (leg : ∀ i j t, F i j t → Legal w P i j t)
    (hx : Legal w P i j t) (vx : value w P b i j t = x) :
    Plus a w l X F i j t ↔ ∃ y, read w P b F y ∧ a+y=x := by
  have one (u v z : ℤ) (hf : F u v z) :
      (value w P b i j t = b + u*(P:ℤ) + (w*v+(z+a)) ↔
        ∃ h g : ℤ, 0 ≤ h ∧ h ≤ 1 ∧
          i = u+h ∧ j = v-h*l+g ∧ t = z+a-h*X-w*g) := by
    have hv := leg _ _ _ hf
    apply carry hw hP hp hx
    · linarith only [offset hw hv,Int.natCast_nonneg a]
    · linarith only [hv.2.2.2.2,show (a:ℤ) ≤ P by omega]
  constructor
  · rintro ⟨u,v,z,h,g,hf,hh⟩
    obtain ⟨y,hy,vy⟩ := make (b:=b) hw hP leg hf
    have he := (one u v z hf).mpr ⟨h,g,hh⟩
    refine ⟨y,hy,?_⟩
    have hel : (a:ℤ)+y=x := by
      rw [vx] at he
      unfold value at vy
      linarith only [he,vy]
    omega
  · rintro ⟨y,⟨u,v,z,hf,vy⟩,rfl⟩
    obtain ⟨h,g,hh⟩ := (one u v z hf).mp (by
      rw [vx,Int.natCast_add]
      unfold value at vy
      linarith only [vy])
    exact ⟨u,v,z,h,g,hf,hh⟩

lemma pair_iff (hw : 0 < w) (hP : 0 < (P:ℤ)) (hb : b ≤ P)
    (hp : (P:ℤ) = w*l + X) (hb' : (b:ℤ) = w*q + r)
    (leg : ∀ i j t, F i j t → Legal w P i j t)
    (hx : Legal w P i j t) (vx : value w P b i j t = x) :
    PairSum w q r l X F i j t ↔
      ∃ y z, read w P b F y ∧ read w P b F z ∧ y ≠ z ∧ y+z=x := by
  have two (u v z d e f : ℤ) (hf : F u v z) (hg : F d e f) :
      (value w P b i j t = b + (u+d)*(P:ℤ) + (w*(v+e+q)+(z+f+r)) ↔
        ∃ h g : ℤ, 0 ≤ h ∧ h ≤ 2 ∧ i = u+d+h ∧ j = v+e+q-h*l+g ∧
        t = z+f+r-h*X-w*g) := by
    have hu := leg _ _ _ hf
    have hd := leg _ _ _ hg
    apply carry hw hP hp hx
    · linarith only [offset hw hu,offset hw hd,hb',Int.natCast_nonneg b]
    · linarith only [hu.2.2.2.2,hd.2.2.2.2,hb',show (b:ℤ) ≤ P by omega]
  constructor
  · rintro ⟨u,v,z,d,e,f,h,g,hf,hg,hne,hh⟩
    obtain ⟨y,hy,vy⟩ := make (b:=b) hw hP leg hf
    obtain ⟨y',hy',vy'⟩ := make (b:=b) hw hP leg hg
    have he := (two u v z d e f hf hg).mpr ⟨h,g,hh⟩
    refine ⟨y,y',hy,hy',?_,?_⟩
    · rintro rfl
      obtain ⟨rfl,rfl,rfl⟩ := uniq hw hP (leg _ _ _ hf) (leg _ _ _ hg) (vy.trans vy'.symm)
      simp at hne
    · have hel : (y:ℤ)+y'=x := by
        rw [vx] at he
        unfold value at vy vy'
        linarith only [he,vy,vy',hb']
      omega
  · rintro ⟨y,y',⟨u,v,z,hf,vy⟩,⟨d,e,f,hg,vy'⟩,hne,rfl⟩
    obtain ⟨h,g,hh⟩ := (two u v z d e f hf hg).mp (by
      rw [vx,Int.natCast_add]
      unfold value at vy vy'
      linarith only [vy,vy',hb'])
    refine ⟨u,v,z,d,e,f,h,g,hf,hg,?_,hh⟩
    by_contra! eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    omega

lemma periodic (hw : 0 < w) (hP : 0 < (P:ℤ))
    (leg : ∀ i j t, F i j t → Legal w P i j t) {N : ℤ}
    (h : ∀ i j t, N ≤ i → (F (i+1) j t ↔ F i j t)) (x : ℕ)
    (hx : b + N.toNat * P ≤ x) : read w P b F (x+P) ↔ read w P b F x := by
  obtain ⟨i,j,t,hx',vx⟩ := rep hw hP (b:=(b:ℤ)) (x:ℤ) (by omega)
  have hv : value w P b i j t ≥ (b:ℤ) + (N.toNat:ℤ) * P := by
    rw [vx]
    exact_mod_cast hx
  have hn : N ≤ i := by
    have hlt : (N.toNat:ℤ) ≤ i := by
      have h0 : Legal w P (N.toNat:ℤ) 0 0 := by
        simp [Legal,hw]; omega
      apply leading (b:=(b:ℤ)) hw hP h0 hx'
      simpa only [value,mul_zero,zero_add,add_zero] using hv
    omega
  have hnext : Legal w P (i+1) j t := ⟨by linarith only [hx'.1],hx'.2⟩
  have vnext : value w P b (i+1) j t = ((x+P:ℕ):ℤ) := by
    rw [Int.natCast_add,← vx]
    unfold value
    ring
  rw [read_at hw hP leg hnext vnext,read_at hw hP leg hx' vx,h _ _ _ hn]

end Natural
end Blocks

open Blocks in
theorem model {a b : ℕ} (ha : 0 < a) (hab : a < b) (h : Grid a b) : Model a b := by
  obtain ⟨P,w,q,r,l,X,F,N,hb,hw,hb',hp,leg,per,rule⟩ := h
  have hP : 0 < (P:ℤ) := by omega
  refine ⟨Blocks.read w P b F,P,b + N.toNat * P,by omega,?_,?_,periodic hw hP leg per⟩
  · rintro x ⟨i,j,t,hf,vx⟩
    have hbu := lower (b:=(b:ℤ)) hw hP.le (leg _ _ _ hf)
    omega
  · intro x hx
    obtain ⟨i,j,t,hx',vx⟩ := rep hw hP (b:=(b:ℤ)) (x:ℤ) (by omega)
    rw [read_at hw hP leg hx' vx,rule i j t hx',
      plus_iff hw hP (hab.le.trans hb) hp leg hx' vx,pair_iff hw hP hb hp hb' leg hx' vx]

namespace Window

/-- Bits of a finite candidate set, translated by each of its members in a
    half-open interval. Flipping the translating member deletes self-sums. -/
def conv (M : ℕ) : ℕ → ℕ → ℕ
  | 0, u => if M.testBit u then ((M ^^^ (2 ^ u)) <<< u) else 0
  | n+1, u => conv M n u ||| conv M n (u + 2^n)

def cert (a b T P M k : ℕ) : Prop :=
  let B := 2*T + 3*P
  a ≤ T ∧ b ≤ T ∧ 0 < P ∧ B ≤ 2^k ∧
    M % (2^b) = 0 ∧
    (M >>> T) % (2^(B-T-P)) = (M >>> (T+P)) % (2^(B-T-P)) ∧
    (M ^^^ ((M <<< a) ||| conv M k 0)) % (2^B) = (2^B - 1) ^^^ (2^b - 1)

def selected (M i : ℕ) : Prop := M.testBit i = true

lemma point (M u x : ℕ) :
    selected (conv M 0 u) x ↔
      selected M u ∧ ∃ v, selected M v ∧ u ≠ v ∧ u+v=x := by
  unfold selected
  rw [conv]
  cases h : M.testBit u with
  | false => simp
  | true =>
    simp only [if_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_xor, Nat.testBit_two_pow, true_and]
    by_cases e : u = x-u
    · rw [← e,h]
      constructor
      · simp
      · rintro ⟨v,_,_,he⟩
        omega
    · simp only [decide_eq_false e, Bool.xor_false]
      constructor
      · exact fun ⟨hx,hv⟩ => ⟨x-u,hv,e,by omega⟩
      · rintro ⟨v,hv,_,rfl⟩
        simpa

lemma bits (M k u x : ℕ) : selected (conv M k u) x ↔
    ∃ y, u ≤ y ∧ y < u+2^k ∧ selected M y ∧ ∃ z, selected M z ∧ y ≠ z ∧ y+z=x := by
  induction k generalizing u with
  | zero =>
    rw [point]
    simp only [pow_zero]
    constructor
    · exact fun h => ⟨u, le_rfl, by omega, h⟩
    · rintro ⟨y,hy,hy',hs⟩
      rwa [show u = y by omega]
  | succ n ih =>
    rw [conv]
    have hor (X Y : ℕ) : selected (X ||| Y) x ↔ selected X x ∨ selected Y x := by
      simp [selected]
    rw [hor, ih, ih, pow_succ]
    constructor
    · rintro (⟨y,hy,hy',h⟩|⟨y,hy,hy',h⟩) <;> exact ⟨y,by omega,by omega,h⟩
    · rintro ⟨y,hy,hy',h⟩
      by_cases e : y < u + 2^n
      · exact .inl ⟨y,hy,e,h⟩
      · exact .inr ⟨y,by omega,by omega,h⟩

def blocked (a : ℕ) (s : ℕ → Prop) (x : ℕ) : Prop :=
  (∃ y, s y ∧ a+y=x) ∨ ∃ y z, s y ∧ s z ∧ y ≠ z ∧ y+z=x

lemma blocked_bits (a M k x : ℕ) (hx : x < 2^k) :
    selected ((M <<< a) ||| conv M k 0) x ↔ blocked a (selected M) x := by
  have hor (X Y : ℕ) : selected (X ||| Y) x ↔ selected X x ∨ selected Y x := by
    simp [selected]
  rw [hor, bits, blocked]
  apply or_congr
  · simp only [selected, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨_,h',by omega⟩
    · rintro ⟨v,hv,rfl⟩
      simpa
  · constructor
    · rintro ⟨y,_,_,hy,z,hz,hne,e⟩
      exact ⟨y,z,hy,hz,hne,e⟩
    · rintro ⟨y,z,hy,hz,hne,e⟩
      exact ⟨y,Nat.zero_le _,by omega,hy,z,hz,hne,e⟩

lemma xor_flip {u v : Bool} (h : (u ^^ v) = true) : u = true ↔ ¬ v = true := by
  cases u <;> cases v <;> simp_all

lemma finite_rule (a b B M k : ℕ) (size : B ≤ 2^k)
    (ok : (M ^^^ ((M <<< a) ||| conv M k 0)) % (2^B) = (2^B - 1) ^^^ (2^b - 1))
    (x : ℕ) (lo : b ≤ x) (hi : x < B) : selected M x ↔ ¬ blocked a (selected M) x := by
  rw [← blocked_bits a M k x (by omega)]
  apply xor_flip
  have := congrArg (fun r => Nat.testBit r x) ok
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, decide_eq_false (show ¬ x < b by omega), Bool.true_and, Bool.xor_false]
    using this

def periodic (M T P x : ℕ) : Prop := selected M (if x < T then x else T + (x-T)%P)

lemma repeats (M T P x : ℕ) (h : T ≤ x) :
    periodic M T P (x+P) ↔ periodic M T P x := by
  unfold periodic
  rw [if_neg (by omega : ¬ x+P<T), if_neg (by omega : ¬ x<T),
    show x+P-T = x-T+P by omega, Nat.add_mod_right]

lemma initial (M T P B : ℕ) (hp : 0 < P)
    (rep : (M >>> T) % (2^(B-T-P)) = (M >>> (T+P)) % (2^(B-T-P))) :
    ∀ x, x < B → (periodic M T P x ↔ selected M x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases lo : x < T
    · simp [periodic, lo]
    by_cases mid : x < T+P
    · simp only [periodic, if_neg lo, Nat.mod_eq_of_lt (show x-T < P by omega)]
      rw [show T+(x-T)=x by omega]
    let y := x-P
    have ey : x = y+P := by unfold y; omega
    have ty : T ≤ y := by omega
    have h := congrArg (fun r => Nat.testBit r (y-T)) rep
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (show y-T < B-T-P by omega), Bool.true_and] at h
    rw [show T+(y-T)=y by omega, show T+P+(y-T)=x by omega] at h
    rw [ey, repeats _ _ _ _ ty, ih y (by omega) (by omega), ← ey]
    exact iff_of_eq (congrArg (fun t => t = true) h)

lemma add_pair {a x y z : ℕ} {s : ℕ → Prop}
    (hy : s y) (hz : s z) (hne : y ≠ z) (he : y+z=x) : blocked a s x :=
  .inr ⟨y,z,hy,hz,hne,he⟩

/-- Shifting the larger summand suffices, except when this would make
    them equal. In the exceptional case shift the smaller summand. -/
lemma period_rule {a T P : ℕ} (ha : a ≤ T) (s : ℕ → Prop)
    (per : ∀ x, T ≤ x → (s (x+P) ↔ s x))
    (x : ℕ) (hx : 2*T+2*P ≤ x) : blocked a s (x+P) ↔ blocked a s x := by
  have shift (y : ℕ) (hy : s y) (ly : T+P ≤ y) : s (y-P) := by
    apply (per _ (by omega)).1
    rwa [show y-P+P = y by omega]
  have back (y z : ℕ) (hy : s y) (hz : s z) (hl : y < z) (he : y+z=x+P) :
      blocked a s x := by
    by_cases e : z-P=y
    · exact add_pair (shift y hy (by omega)) hz (by omega) (by omega)
    · exact add_pair hy (shift z hz (by omega)) (by omega) (by omega)
  have fwd (y z : ℕ) (hy : s y) (hz : s z) (hl : y < z) (he : y+z=x) :
      blocked a s (x+P) :=
    add_pair hy ((per z (by omega)).2 hz) (by omega) (by omega)
  constructor
  · rintro (⟨y,hy,e⟩|⟨y,z,hy,hz,hne,e⟩)
    · exact .inl ⟨_,shift y hy (by omega),by omega⟩
    rcases Nat.lt_or_gt_of_ne hne with h|h
    · exact back y z hy hz h e
    · exact back z y hz hy h (by omega)
  · rintro (⟨y,hy,e⟩|⟨y,z,hy,hz,hne,e⟩)
    · exact .inl ⟨_,(per y (by omega)).2 hy,by omega⟩
    rcases Nat.lt_or_gt_of_ne hne with h|h
    · exact fwd y z hy hz h e
    · exact fwd z y hz hy h (by omega)

lemma agree {a B : ℕ} {s t : ℕ → Prop} (h : ∀ y, y < B → (s y ↔ t y))
    (x : ℕ) (hx : x < B) : blocked a s x → blocked a t x := by
  rintro (⟨y,hy,e⟩|⟨y,z,hy,hz,hne,e⟩)
  · exact .inl ⟨y,(h y (by omega)).1 hy,e⟩
  · exact .inr ⟨y,z,(h y (by omega)).1 hy,(h z (by omega)).1 hz,hne,e⟩

theorem model (a b T P M k : ℕ) (h : cert a b T P M k) : Model a b := by
  obtain ⟨ha,hb,hp,sz,low,rep,ok⟩ := h
  let B := 2*T + 3*P
  let s := periodic M T P
  have init : ∀ x, x < B → (s x ↔ selected M x) := initial M T P B hp rep
  have per : ∀ x, T ≤ x → (s (x+P) ↔ s x) := repeats M T P
  refine ⟨s,P,T,hp,?_,?_,per⟩
  · intro x hs
    by_contra! hlt
    have hx := (init _ (by unfold B; omega)).1 hs
    have h := congrArg (fun r => Nat.testBit r x) low
    simp [Nat.testBit_mod_two_pow, hlt] at h
    exact Bool.false_ne_true (h.symm.trans hx)
  · intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro lx
      change s x ↔ ¬ blocked a s x
      by_cases small : x < B
      · rw [init x small, finite_rule a b B M k sz ok x lx small]
        exact not_congr ⟨agree (fun y hy => (init y hy).symm) x small,
          agree init x small⟩
      · unfold B at small
        have htx : 2*T+2*P ≤ x-P := by omega
        have e := ih (x-P) (by omega) (by omega)
        change s (x-P) ↔ ¬ blocked a s (x-P) at e
        rw [← per _ (show T ≤ x-P by omega), ← period_rule ha s per _ htx,
          show x-P+P=x by omega] at e
        exact e

theorem m1_2 : Model 1 2 :=
  model 1 2 3 3 9364 4 (by unfold cert; decide +kernel)
theorem m1_4 : Model 1 4 :=
  model 1 4 9 12 5212957810436432 6 (by unfold cert; decide +kernel)
theorem m1_6 : Model 1 6 :=
  model 1 6 13 9 2344339532059968 6 (by unfold cert; decide +kernel)
theorem m2_4 : Model 2 4 :=
  model 2 4 5 3 149808 5 (by unfold cert; decide +kernel)
theorem m2_8 : Model 2 8 :=
  model 2 8 14 7 159576364757760 6 (by unfold cert; decide +kernel)
theorem m2_12 : Model 2 12 :=
  model 2 12 22 33 2810828849931291123144134814183381928194048 8 (by unfold cert; decide +kernel)
theorem m2_7 : Model 2 7 :=
  model 2 7 12 19 935639090752562720348544 7 (by unfold cert; decide +kernel)
theorem m2_11 : Model 2 11 :=
  model 2 11 20 31 2813156279321066953530400650911760881664 8 (by unfold cert; decide +kernel)
theorem m3_6 : Model 3 6 :=
  model 3 6 9 14 883322390638170560 6 (by unfold cert; decide +kernel)
theorem m3_12 : Model 3 12 :=
  model 3 12 77 16 76503344748425263747477252279002476766881719119019075465216 8 (by unfold cert; decide +kernel)
theorem m3_18 : Model 3 18 :=
  model 3 18 169 122 15785789108424659528665215140926588807026339668009675896641535954803276617009049327499813131898749197303041681016674181204116103215042300872808492632780392414878123686026746326374816112820902135667795743966232576 10 (by unfold cert; decide +kernel)
theorem m3_24 : Model 3 24 :=
  model 3 24 405 96 160860418478894528382456940106588747144054951317949613525718123366708345967157488489046525144368925773546794606105896315769044096744689527539084780712417233277909349288581023298273507691582527368210630789610961909638109987992517060609945105093641875217349678802380265982994712578972770511489175454661443715853425862561136931504128 11 (by unfold cert; decide +kernel)
theorem m3_7 : Model 3 7 :=
  model 3 7 10 16 228353999911709860736 7 (by unfold cert; decide +kernel)
theorem m3_13 : Model 3 13 :=
  model 3 13 82 17 6895423755823620604416938251644220690774014073642553834122829824 8 (by unfold cert; decide +kernel)
theorem m4_8 : Model 4 8 :=
  model 4 8 12 19 1823058300524324609658624 7 (by unfold cert; decide +kernel)
theorem m4_16 : Model 4 16 :=
  model 4 16 47 43 1268710430092809752100922430132642753324595910997936629956830232576 8 (by unfold cert; decide +kernel)
theorem m4_24 : Model 4 24 :=
  model 4 24 547 67 64114178616672619677228528528310369832941534762387230482641548803146853774146784089259971044867349625707347886490028861934879070051661969088273123315742356083386194943917087134396934819348121403126511562167952244951436061526773160654791142973229223419728955486099031236776593390301302177643985515847964267920501129183533151918811100322401568686139616009656639349656995482400617932223676416 11 (by unfold cert; decide +kernel)
theorem m4_32 : Model 4 32 :=
  model 4 32 549 91 9688757889785247242542512946788834628845336878117313234097584723786439985943538113071352527266159302310142170896253471824396219930803975967037341948233212474090210923560362538363746544423286901423873371434522047031038769130899273330282464428211939259294343239478208402605133246552630569115709784861421948721560793268943515820105097585487196434532715401432110367604492972150378212976293669722296584969427458457600 11 (by unfold cert; decide +kernel)
theorem m4_40 : Model 4 40 :=
  model 4 40 961 23 28360303896236137127082925936961494066657841653713748546865057925702862336881401465439047478021597194073162481460472852539372045374289575827689280842956953685718067486719716061042937756912264512785905119326350841209148970398188106679447605416136145029609793999401786024428324166560315547421172106801324586362659765279465600007360587021971610666630425381366892202691388562033129702606791955907442784508097960083557069945832192311049043900422742850195996416627429831341765922039464266843967884822157591483584701693506362106124943476830407195507260509745108082899027449172038449431394189503508028325888 11 (by unfold cert; decide +kernel)

end Window

def Exceptional (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 2) ∨
  (a = 1 ∧ b = 4) ∨
  (a = 1 ∧ b = 6) ∨
  (a = 2 ∧ b = 4) ∨
  (a = 2 ∧ b = 8) ∨
  (a = 2 ∧ b = 12) ∨
  (a = 2 ∧ b = 7) ∨
  (a = 2 ∧ b = 11) ∨
  (a = 3 ∧ b = 6) ∨
  (a = 3 ∧ b = 12) ∨
  (a = 3 ∧ b = 18) ∨
  (a = 3 ∧ b = 24) ∨
  (a = 3 ∧ b = 7) ∨
  (a = 3 ∧ b = 13) ∨
  (a = 4 ∧ b = 8) ∨
  (a = 4 ∧ b = 16) ∨
  (a = 4 ∧ b = 24) ∨
  (a = 4 ∧ b = 32) ∨
  (a = 4 ∧ b = 40)

theorem exceptional (a b : ℕ) : Exceptional a b → Model a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Window.m1_2
  · exact Window.m1_4
  · exact Window.m1_6
  · exact Window.m2_4
  · exact Window.m2_8
  · exact Window.m2_12
  · exact Window.m2_7
  · exact Window.m2_11
  · exact Window.m3_6
  · exact Window.m3_12
  · exact Window.m3_18
  · exact Window.m3_24
  · exact Window.m3_7
  · exact Window.m3_13
  · exact Window.m4_8
  · exact Window.m4_16
  · exact Window.m4_24
  · exact Window.m4_32
  · exact Window.m4_40

/-- A chamber gives a grid whenever the parameters lie in the indicated region. -/
def Chamber (C : ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ (a b : ℕ) (q r : ℤ), 0 < a → a < b → (b:ℤ) = 2*(a:ℤ)*q+r → C a q r → Grid a b

def C0 (a q r : ℤ) : Prop := a ≥ 2 ∧ q = 0 ∧ a < r ∧ r < 2*a
def C1 (a q r : ℤ) : Prop := a ≥ 5 ∧ r = 0 ∧ q ≥ 1
def C2 (a q r : ℤ) : Prop := a ≥ 4 ∧ r = 1 ∧ q ≥ 1
def C3 (a q r : ℤ) : Prop := a ≥ 4 ∧ r = 2 ∧ q ≥ 1
def C4 (a q r : ℤ) : Prop := a ≥ 5 ∧ 2*r = a+1 ∧ q ≥ 1
def C5 (a q r : ℤ) : Prop := a ≥ 6 ∧ 2*r ≤ a ∧ 3 ≤ r ∧ q ≥ 1
def C6 (a q r : ℤ) : Prop := a ≥ 6 ∧ 2*r ≥ a+2 ∧ r ≤ a-2 ∧ q ≥ 1
def C7 (a q r : ℤ) : Prop := a ≥ 3 ∧ a-1 ≤ r ∧ r ≤ a ∧ 2*r ≥ a+2 ∧ q ≥ 1
def C8 (a q r : ℤ) : Prop := a ≥ 3 ∧ r = a+1 ∧ q ≥ 1
def C9 (a q r : ℤ) : Prop := a ≥ 3 ∧ r = a+2 ∧ q ≥ 1
def C10 (a q r : ℤ) : Prop := a ≥ 4 ∧ a+3 ≤ r ∧ r < 2*a ∧ q ≥ 1
def C11 (a q r : ℤ) : Prop := a = 3 ∧ r = 2 ∧ q ≥ 1
def C12 (a q r : ℤ) : Prop := a = 1 ∧ r = 1 ∧ q ≥ 1
def C13 (a q r : ℤ) : Prop := a = 1 ∧ r = 0 ∧ q ≥ 4
def C14 (a q r : ℤ) : Prop := a = 2 ∧ r = 0 ∧ q ≥ 4
def C15 (a q r : ℤ) : Prop := a = 2 ∧ r = 1 ∧ q ≥ 1
def C16 (a q r : ℤ) : Prop := a = 2 ∧ r = 2 ∧ q ≥ 1
def C17 (a q r : ℤ) : Prop := a = 2 ∧ r = 3 ∧ q ≥ 3
def C18 (a q r : ℤ) : Prop := a = 3 ∧ r = 0 ∧ q ≥ 5
def C19 (a q r : ℤ) : Prop := a = 3 ∧ r = 1 ∧ q ≥ 3
def C20 (a q r : ℤ) : Prop := a = 4 ∧ r = 0 ∧ q ≥ 6

def Within (w l X i j t : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ t ∧ t < w ∧
    (j < l-1 ∨ j = l-1 ∧ t < X+w ∨ j = l ∧ t < X ∨
      j = l+1 ∧ t < X-w ∨ j = l+2 ∧ t < X-2*w)

theorem legal_iff {w P l X i j t : ℤ} (hw : 0 < w) (hl : -w ≤ X) (hh : X ≤ 3*w)
    (hp : P = w*l+X) : Legal w P i j t ↔ Within w l X i j t := by
  subst P
  unfold Legal Within
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun ht => and_congr_right fun ht' => ?_
  by_cases h : j < l-1
  · have hm := mul_le_mul_of_nonneg_left (show j ≤ l-2 by omega) hw.le
    exact iff_of_true (by linarith only [ht',hl,hm]) (Or.inl h)
  by_cases h' : l+3 ≤ j
  · have hm := mul_le_mul_of_nonneg_left h' hw.le
    exact iff_of_false (by linarith only [ht,hh,hm]) (by omega)
  rcases show j = l-1 ∨ j = l ∨ j = l+1 ∨ j = l+2 by omega with rfl|rfl|rfl|rfl <;>
    simp only [mul_add,mul_sub,mul_one,mul_two,true_and] <;> omega

theorem plus_g {w X z a t h g : ℤ} (hw : 0 < w) (hl : -w ≤ X) (hh : X ≤ 3*w)
    (hz : 0 ≤ z) (hz' : z < w) (ha : 0 ≤ a) (ha' : a < w) (ht : 0 ≤ t) (ht' : t < w)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (he : t = z+a-h*X-w*g) : -3 ≤ g ∧ g ≤ 2 := by
  have lo : -w ≤ h*X := by
    rcases show h = 0 ∨ h = 1 by omega with rfl|rfl <;> try simp
    all_goals omega
  have hi : h*X ≤ 3*w := by
    rcases show h = 0 ∨ h = 1 by omega with rfl|rfl <;> try simp
    all_goals omega
  constructor
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show g ≤ -4 by omega) hw.le
    linarith only [hm,he,hi,hz,ha,ht']
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show 3 ≤ g by omega) hw.le
    linarith only [hm,he,lo,hz',ha',ht]

theorem pair_g {w X z f r t h g : ℤ} (hw : 0 < w) (hl : -w ≤ X) (hh : X ≤ 3*w)
    (hz : 0 ≤ z) (hz' : z < w) (hf : 0 ≤ f) (hf' : f < w) (hr : 0 ≤ r) (hr' : r < w)
    (ht : 0 ≤ t) (ht' : t < w) (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (he : t = z+f+r-h*X-w*g) : -6 ≤ g ∧ g ≤ 4 := by
  have lo : -(2*w) ≤ h*X := by
    rcases show h = 0 ∨ h = 1 ∨ h = 2 by omega with rfl|rfl|rfl <;> try simp
    all_goals omega
  have hi : h*X ≤ 6*w := by
    rcases show h = 0 ∨ h = 1 ∨ h = 2 by omega with rfl|rfl|rfl <;> try simp
    all_goals omega
  constructor
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show g ≤ -7 by omega) hw.le
    linarith only [hm,he,hi,hz,hf,hr,ht']
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show 5 ≤ g by omega) hw.le
    linarith only [hm,he,lo,hz',hf',hr',ht]

private theorem bounds_period {a b : ℕ} {q r l X : ℤ}
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hl : q+2 ≤ l)
    (hs : -(2*(a:ℤ)) ≤ X ∧ X ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ)) :
    (b:ℤ) ≤ 2*(a:ℤ)*l + X ∧ -(2*(a:ℤ)) ≤ X ∧ X ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  refine ⟨?_,hs⟩
  have hm := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg a)
  linarith only [hb,hm,hs.1,hs.2.2.2]

theorem bounds0 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C0 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*(a:ℤ)+r-1) ∧ -(2*(a:ℤ)) ≤ (2*(a:ℤ)+r-1) ∧
      (2*(a:ℤ)+r-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C0 at hc
  rw [hc.2.1,mul_zero,mul_zero]
  rw [hc.2.1,mul_zero] at hb
  omega

theorem bounds1 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C1 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r-(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r-(a:ℤ)-1) ∧
      (2*r-(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C1 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds2 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C2 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r-(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r-(a:ℤ)-1) ∧
      (2*r-(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C2 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds3 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C3 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r-(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r-(a:ℤ)-1) ∧
      (2*r-(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C3 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds4 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C4 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (0) ∧ -(2*(a:ℤ)) ≤ (0) ∧
      (0) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C4 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds5 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C5 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r-(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r-(a:ℤ)-1) ∧
      (2*r-(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C5 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds6 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C6 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r+(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r+(a:ℤ)-1) ∧
      (2*r+(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C6 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds7 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C7 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r+(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r+(a:ℤ)-1) ∧
      (2*r+(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C7 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds8 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C8 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r+(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r+(a:ℤ)-1) ∧
      (2*r+(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C8 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds9 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C9 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r+(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r+(a:ℤ)-1) ∧
      (2*r+(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C9 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds10 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C10 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (2*r+(a:ℤ)-1) ∧ -(2*(a:ℤ)) ≤ (2*r+(a:ℤ)-1) ∧
      (2*r+(a:ℤ)-1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C10 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds11 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C11 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (0) ∧ -(2*(a:ℤ)) ≤ (0) ∧
      (0) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C11 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds12 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C12 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (0) ∧ -(2*(a:ℤ)) ≤ (0) ∧
      (0) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C12 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds13 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C13 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(4*q) + (3) ∧ -(2*(a:ℤ)) ≤ (3) ∧
      (3) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C13 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds14 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C14 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (-3) ∧ -(2*(a:ℤ)) ≤ (-3) ∧
      (-3) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C14 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds15 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C15 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (3) ∧ -(2*(a:ℤ)) ≤ (3) ∧
      (3) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C15 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds16 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C16 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (9) ∧ -(2*(a:ℤ)) ≤ (9) ∧
      (9) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C16 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds17 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C17 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(3*q) + (7) ∧ -(2*(a:ℤ)) ≤ (7) ∧
      (7) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C17 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds18 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C18 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(4*q) + (0) ∧ -(2*(a:ℤ)) ≤ (0) ∧
      (0) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C18 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds19 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C19 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(4*q) + (3) ∧ -(2*(a:ℤ)) ≤ (3) ∧
      (3) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C19 at hc
  exact bounds_period hb (by omega) (by omega)

theorem bounds20 (a b : ℕ) (q r : ℤ) (_ha : 0 < a) (_hab : a < b)
    (hb : (b:ℤ) = 2*(a:ℤ)*q+r) (hc : C20 a q r) :
    (b:ℤ) ≤ 2*(a:ℤ)*(4*q) + (1) ∧ -(2*(a:ℤ)) ≤ (1) ∧
      (1) ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ) := by
  unfold C20 at hc
  exact bounds_period hb (by omega) (by omega)

/-- Euclidean division by 2a places every base in one of the twenty-one
    parameter regimes or in the explicit finite exceptional list. -/
theorem selection
    (h0 : Chamber C0) (h1 : Chamber C1) (h2 : Chamber C2) (h3 : Chamber C3)
    (h4 : Chamber C4) (h5 : Chamber C5) (h6 : Chamber C6) (h7 : Chamber C7)
    (h8 : Chamber C8) (h9 : Chamber C9) (h10 : Chamber C10) (h11 : Chamber C11)
    (h12 : Chamber C12) (h13 : Chamber C13) (h14 : Chamber C14) (h15 : Chamber C15)
    (h16 : Chamber C16) (h17 : Chamber C17) (h18 : Chamber C18) (h19 : Chamber C19)
    (h20 : Chamber C20)
    (he : ∀ a b : ℕ, Exceptional a b → Model a b)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) : Model a b := by
  have hp : 0 < 2*(a:ℤ) := by omega
  obtain ⟨q,r,hq,hr0,hr,hx⟩ : ∃ q r : ℤ, 0 ≤ q ∧ 0 ≤ r ∧ r < 2*(a:ℤ) ∧
      (b:ℤ) = 2*(a:ℤ)*q + r :=
    ⟨_,_,Int.ediv_nonneg (Int.natCast_nonneg b) hp.le,Int.emod_nonneg _ hp.ne',
      Int.emod_lt_of_pos _ hp,by rw [mul_comm (2*(a:ℤ)),Int.ediv_mul_add_emod]⟩
  rcases hq.eq_or_lt with hq|hq
  · have h' := hx
    rw [← hq,mul_zero,zero_add] at h'
    exact model ha hab (h0 a b q r ha hab hx (by unfold C0; omega))
  by_cases e1 : a = 1
  · by_cases h : r = 1
    · exact model ha hab (h12 a b q r ha hab hx (by unfold C12; omega))
    by_cases hq' : q ≥ 4
    · exact model ha hab (h13 a b q r ha hab hx (by unfold C13; omega))
    apply he
    subst a
    norm_num [Exceptional] at hr hx ⊢
    omega
  by_cases e2 : a = 2
  · by_cases h : r = 1
    · exact model ha hab (h15 a b q r ha hab hx (by unfold C15; omega))
    by_cases h' : r = 2
    · exact model ha hab (h16 a b q r ha hab hx (by unfold C16; omega))
    by_cases h0 : r = 0 ∧ q ≥ 4
    · exact model ha hab (h14 a b q r ha hab hx (by unfold C14; omega))
    by_cases h3 : r = 3 ∧ q ≥ 3
    · exact model ha hab (h17 a b q r ha hab hx (by unfold C17; omega))
    apply he
    subst a
    norm_num [Exceptional] at hr hx ⊢
    omega
  by_cases e0 : r = 0
  · by_cases h : 5 ≤ a
    · exact model ha hab (h1 a b q r ha hab hx (by unfold C1; omega))
    by_cases e3 : a = 3
    · by_cases hq' : q ≥ 5
      · exact model ha hab (h18 a b q r ha hab hx (by unfold C18; omega))
      apply he
      subst a
      norm_num [Exceptional] at hx ⊢
      omega
    by_cases hq' : q ≥ 6
    · exact model ha hab (h20 a b q r ha hab hx (by unfold C20; omega))
    apply he
    have e4 : a = 4 := by omega
    subst a
    norm_num [Exceptional] at hx ⊢
    omega
  by_cases er1 : r = 1
  · by_cases h : 4 ≤ a
    · exact model ha hab (h2 a b q r ha hab hx (by unfold C2; omega))
    by_cases hq' : q ≥ 3
    · exact model ha hab (h19 a b q r ha hab hx (by unfold C19; omega))
    apply he
    have e3 : a = 3 := by omega
    subst a
    norm_num [Exceptional] at hx ⊢
    omega
  by_cases er2 : r = 2
  · by_cases h : 4 ≤ a
    · exact model ha hab (h3 a b q r ha hab hx (by unfold C3; omega))
    exact model ha hab (h11 a b q r ha hab hx (by unfold C11; omega))
  by_cases hi : 2*r ≤ (a:ℤ)
  · exact model ha hab (h5 a b q r ha hab hx (by unfold C5; omega))
  by_cases hm : 2*r = (a:ℤ)+1
  · exact model ha hab (h4 a b q r ha hab hx (by unfold C4; omega))
  by_cases hl : r ≤ (a:ℤ)-2
  · exact model ha hab (h6 a b q r ha hab hx (by unfold C6; omega))
  by_cases hj : r ≤ (a:ℤ)
  · exact model ha hab (h7 a b q r ha hab hx (by unfold C7; omega))
  by_cases hk : r = (a:ℤ)+1
  · exact model ha hab (h8 a b q r ha hab hx (by unfold C8; omega))
  by_cases hn : r = (a:ℤ)+2
  · exact model ha hab (h9 a b q r ha hab hx (by unfold C9; omega))
  exact model ha hab (h10 a b q r ha hab hx (by unfold C10; omega))

theorem solve
    (h0 : Chamber C0) (h1 : Chamber C1) (h2 : Chamber C2) (h3 : Chamber C3)
    (h4 : Chamber C4) (h5 : Chamber C5) (h6 : Chamber C6) (h7 : Chamber C7)
    (h8 : Chamber C8) (h9 : Chamber C9) (h10 : Chamber C10) (h11 : Chamber C11)
    (h12 : Chamber C12) (h13 : Chamber C13) (h14 : Chamber C14) (h15 : Chamber C15)
    (h16 : Chamber C16) (h17 : Chamber C17) (h18 : Chamber C18) (h19 : Chamber C19)
    (h20 : Chamber C20) :
    ∀ a b : ℕ, 0 < a → a < b → ∀ u : ℕ → ℕ, IsZeroAdditive a b u → OMA.S_mo_470827.IsRegular u := by
  intro a b ha hab
  exact regular ha hab
    (selection h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      exceptional a b ha hab)

namespace Linear

inductive Term where
  | var (i : ℕ)
  | con (n : ℤ)
  | add (x y : Term)
  | sub (x y : Term)
  | mul (n : ℤ) (x : Term)

inductive Form where
  | ge (x : Term)
  | conj (f g : Form)
  | disj (f g : Form)
  | neg (f : Form)

def Term.eval (v : ℕ → ℤ) : Term → ℤ
  | .var i => v i
  | .con n => n
  | .add p q => p.eval v + q.eval v
  | .sub p q => p.eval v - q.eval v
  | .mul n p => n * p.eval v

def Form.holds (v : ℕ → ℤ) : Form → Prop
  | .ge p => 0 ≤ p.eval v
  | .conj f g => f.holds v ∧ g.holds v
  | .disj f g => f.holds v ∨ g.holds v
  | .neg f => ¬f.holds v

def Unsat (f : Form) : Prop := ∀ v, ¬ f.holds v

end Linear
open Linear

namespace Linear
abbrev Row := ℕ

namespace Row

/-- The constant and fourteen coefficients occupy fifteen separate
    48-bit slots. Each signed entry is offset by 2^20. -/
def B : ℕ := 2^48
def C : ℕ := 2^20
def repeatUnit : ℕ := (B^15 - 1) / (B - 1)
def zero : Row := repeatUnit * C
def mask : ℕ := repeatUnit * (2*C-1)
def good (r : Row) : Bool := (r &&& mask) == r
def keep (r : Row) : Row := if good r then r else 0

def add (r s : Row) : Row :=
  if r == 0 || s == 0 then 0 else keep (r + s - zero)

def sub (r s : Row) : Row :=
  if r == 0 || s == 0 then 0 else keep (r + zero - s)

def scale (n : ℕ) (r : Row) : Row :=
  if r == 0 || n > C then 0 else keep (n*r + zero - n*zero)

def flip (r : Row) : Row :=
  if good r then keep (zero + zero - 1 - r) else 0

def cut (n : ℕ) (r : Row) : Row :=
  if r == 0 || n == 0 || n > C then 0 else keep ((r + zero*(n-1))/n)

def bad (r : Row) : Bool := decide (zero - C ≤ r) && decide (r < zero)

def compile : Term → Row
  | .var i => if i < 14 then zero + B^(i+1) else 0
  | .con n => if n.natAbs ≤ C then keep (((zero : ℤ) + n).toNat) else 0
  | .add x y => add (compile x) (compile y)
  | .sub x y => sub (compile x) (compile y)
  | .mul n x =>
    let p := scale n.natAbs (compile x)
    if n < 0 then sub zero p else p

def digit (r i : ℕ) := r / B^i % B
def coeff (r i : ℕ) : ℤ := (digit r i : ℤ) - C
def dot (v : ℕ → ℤ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range 15, f i * (if i = 0 then 1 else v (i-1))
def holds (v : ℕ → ℤ) (r : Row) : Prop :=
  r = 0 ∨ good r = true ∧ 0 ≤ dot v (coeff r)

variable {v : ℕ → ℤ} {t : Term} {r s : Row}


namespace Proof

open Finset

lemma zero_good : good zero = true := by decide +kernel
lemma zero_ne : zero ≠ 0 := by decide +kernel
lemma var_good : ∀ i < 14, good (zero + B^(i+1)) = true := by decide +kernel

lemma keep_ok {r : ℕ} (h : keep r ≠ 0) : keep r = r ∧ good (keep r) = true := by
  unfold keep at *
  split at h
  · simp_all
  · contradiction

lemma cbound (hr : good r = true) (i : ℕ) (hi : i < 15) : (coeff r i).natAbs ≤ C := by
  have hm : ∀ j < 15, digit mask j = 2*C-1 := by decide +kernel
  have hh : digit (r &&& mask) i = (digit r i &&& digit mask i) := by
    unfold digit B
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.and_mod_two_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [show r &&& mask = r by exact beq_iff_eq.mp hr] at hh
  have hz : digit r i ≤ digit mask i := by
    calc
      _ = _ := hh
      _ ≤ _ := Nat.and_le_right
  rw [hm i hi] at hz
  unfold coeff
  omega

def poly (k : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range k, f i * (B : ℤ)^i

lemma digits (r k : ℕ) :
    (∑ i ∈ range k, digit r i * B^i) + r / B^k * B^k = r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (r / B^k) B
    unfold digit at *
    calc
      _ = (∑ i ∈ range k, r / B^i % B * B^i) +
          (r / B^k % B + B * (r / B^k / B)) * B^k := by ring
      _ = _ := by rw [h]; exact ih

lemma pack (hr : good r = true) : poly 15 (coeff r) = (r:ℤ) - zero := by
  have lt : r < B^15 := by
    have e : r &&& mask = r := beq_iff_eq.mp hr
    exact lt_of_le_of_lt (e ▸ (Nat.and_le_right (n:=r) (m:=mask))) (by decide +kernel)
  have a := digits r 15
  rw [Nat.div_eq_of_lt lt, zero_mul, add_zero] at a
  have h : (∑ i ∈ range 15, (C:ℤ) * (B:ℤ)^i) = (zero:ℤ) := by decide +kernel
  unfold poly coeff
  simp only [sub_mul,sum_sub_distrib,h]
  congr 1
  exact_mod_cast a

lemma poly_zero (n : ℕ) (f : ℕ → ℤ) (h : poly n f = 0)
    (hb : ∀ i < n, (f i).natAbs < B) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    have split : poly (n+1) f = poly n (fun i => f (i+1)) * B + f 0 := by
      unfold poly
      rw [sum_range_succ', sum_mul]
      simp [pow_succ, mul_assoc]
    rw [split] at h
    have h₀ : f 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(B:ℤ))
      · refine ⟨-poly n (fun i => f (i+1)), ?_⟩
        linarith only [h]
      · simpa using hb 0 (by omega)
    rw [h₀, add_zero] at h
    have z := (mul_eq_zero.mp h).resolve_right (by decide +kernel)
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih _ z (fun i hi => hb (i+1) (by omega)) i (by omega)


lemma identity {p q r : Row} (hp : good p = true) (hq : good q = true) (hr : good r = true)
    (a b c : ℤ) (ha : a.natAbs ≤ C) (hh : b.natAbs ≤ C) (hc : c.natAbs ≤ C)
    (k : ℕ) (hk : k < 15)
    (e : (p:ℤ) - zero = a * ((q:ℤ) - zero) + b * ((r:ℤ) - zero) + c * (B:ℤ)^k)
    (v : ℕ → ℤ) :
    dot v (coeff p) = a * dot v (coeff q) + b * dot v (coeff r) +
      c * (if k = 0 then 1 else v (k-1)) := by
  let f (i : ℕ) := coeff p i - a * coeff q i - b * coeff r i - (if k = i then c else 0)
  have vanish (w : ℕ → ℤ) :
      (∑ i ∈ range 15, f i * w i) =
      (∑ i ∈ range 15, coeff p i * w i) - a * (∑ i ∈ range 15, coeff q i * w i) -
        b * (∑ i ∈ range 15, coeff r i * w i) - c * w k := by
    simp only [f, sub_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib,
      ← mul_sum, sum_ite_eq, mem_range, hk, if_true]
  have hz : poly 15 f = 0 := by
    rw [← pack hp, ← pack hq, ← pack hr] at e
    unfold poly at *
    rw [vanish (fun i => (B:ℤ)^i)]
    linarith only [e]
  have bound : ∀ i < 15, (f i).natAbs < B := by
    intro i hi
    have c' : (if k = i then c else 0).natAbs ≤ C := by split <;> simp_all only [Int.natAbs_zero, Nat.zero_le]
    unfold f
    apply lt_of_le_of_lt (Int.natAbs_sub_le ..)
    apply lt_of_le_of_lt (Nat.add_le_add (Int.natAbs_sub_le ..) c')
    rw [Int.natAbs_mul]
    apply lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add (Int.natAbs_sub_le ..) (Nat.mul_le_mul hh (cbound hr _ hi))) _)
    rw [Int.natAbs_mul]
    apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (cbound hp _ hi) (Nat.mul_le_mul ha (cbound hq _ hi))) _) _)
    decide +kernel
  have h := poly_zero 15 f hz bound
  let w (i : ℕ) : ℤ := if i = 0 then 1 else v (i-1)
  have eq := vanish w
  rw [sum_eq_zero (fun i hi => by rw [h _ (mem_range.mp hi), zero_mul])] at eq
  unfold dot
  unfold w at eq
  linarith only [eq]


lemma affine {p q r : Row} (hp : good p = true) (hq : good q = true) (hr : good r = true)
    (a b c : ℤ) (ha : a.natAbs ≤ C) (hh : b.natAbs ≤ C) (hc : c.natAbs ≤ C)
    (e : (p:ℤ) - zero = a * ((q:ℤ) - zero) + b * ((r:ℤ) - zero) + c)
    (v : ℕ → ℤ) :
    dot v (coeff p) = a * dot v (coeff q) + b * dot v (coeff r) + c := by
  simpa only [if_true, mul_one] using
    identity hp hq hr a b c ha hh hc 0 (by decide) (by simpa using e) v

def Sound (v : ℕ → ℤ) (r : Row) (n : ℤ) : Prop := r ≠ 0 → good r = true ∧ dot v (coeff r) = n

lemma constant (p : Row) (n : ℤ) (hp : good p = true) (hc : n.natAbs ≤ C)
    (e : (p:ℤ) - zero = n) (v : ℕ → ℤ) : dot v (coeff p) = n := by
  simpa only [zero_mul,zero_add] using
    affine hp zero_good zero_good 0 0 n (by decide +kernel) (by decide +kernel) hc
      (by simpa using e) v

lemma zero_sound (v : ℕ → ℤ) : Sound v zero 0 := by
  intro _
  exact ⟨zero_good, constant _ 0 zero_good (by decide +kernel) (by omega) v⟩

lemma ready {p q : ℕ} (h : keep (p-q) ≠ 0) :
    ((keep (p-q) : ℕ) : ℤ) = p - (q:ℤ) ∧ good (keep (p-q)) = true := by
  obtain ⟨e,hg⟩ := keep_ok h
  refine ⟨?_,hg⟩
  have ne : p-q ≠ 0 := fun h' => h (e.trans h')
  rw [e, Int.natCast_sub (by omega : q ≤ p)]

lemma sound_add {x y : ℤ} (hr : Sound v r x) (hs : Sound v s y) :
    Sound v (add r s) (x+y) := by
  unfold add
  split
  · exact fun h => (h rfl).elim
  next h =>
    simp at h
    obtain ⟨gr,er⟩ := hr h.1
    obtain ⟨gs,es⟩ := hs h.2
    intro nz
    obtain ⟨e,g⟩ := ready nz
    refine ⟨g, ?_⟩
    rw [affine g gr gs 1 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) v, er, es]
    ring

lemma sound_sub {x y : ℤ} (hr : Sound v r x) (hs : Sound v s y) :
    Sound v (sub r s) (x-y) := by
  unfold sub
  split
  · exact fun h => (h rfl).elim
  next h =>
    simp at h
    obtain ⟨gr,er⟩ := hr h.1
    obtain ⟨gs,es⟩ := hs h.2
    intro nz
    obtain ⟨e,g⟩ := ready nz
    refine ⟨g, ?_⟩
    rw [affine g gr gs 1 (-1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) v, er, es]
    ring

lemma sound_scale {x : ℤ} (n : ℕ) (hr : Sound v r x) :
    Sound v (scale n r) (n*x) := by
  unfold scale
  split
  · exact fun h => (h rfl).elim
  next h =>
    simp at h
    obtain ⟨gr,er⟩ := hr h.1
    intro nz
    obtain ⟨e,g⟩ := ready nz
    refine ⟨g, ?_⟩
    have hw : ((keep (n*r+zero-n*zero) : ℕ) : ℤ) - zero =
        n * ((r:ℤ)-zero) + 0 * ((r:ℤ)-zero) + 0 := by
      rw [e]
      push_cast
      ring
    rw [affine g gr gr n 0 0 (by simpa using h.2) (by decide +kernel) (by decide +kernel)
      hw v, er]
    ring


lemma sound_term (v : ℕ → ℤ) (t : Term) : Sound v (compile t) (t.eval v) := by
  induction t with
  | add x y hx hy => exact sound_add hx hy
  | sub x y hx hy => exact sound_sub hx hy
  | var i =>
    rw [compile,Term.eval]
    split
    next hi =>
      intro _
      have g := var_good i hi
      have e := identity g zero_good zero_good 0 0 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (i+1) (by omega) (by push_cast; ring) v
      exact ⟨g,by simpa using e⟩
    · exact fun h => (h rfl).elim
  | con n =>
    rw [compile,Term.eval]
    split
    next hn =>
      intro nz
      obtain ⟨e,g⟩ := keep_ok nz
      refine ⟨g, constant _ _ g hn ?_ v⟩
      have hx : (0:ℤ) ≤ zero+n := by
        have : C ≤ zero := by decide +kernel
        omega
      rw [e, Int.toNat_of_nonneg hx]
      omega
    · exact fun h => (h rfl).elim
  | mul n x hx =>
    rw [compile,Term.eval]
    split
    next hn =>
      have hw := sound_sub (zero_sound v) (sound_scale n.natAbs hx)
      rw [← Int.natAbs_neg n,Int.natAbs_of_nonneg (by omega : 0 ≤ -n),zero_sub,neg_mul,neg_neg] at hw
      simpa using hw
    next hn =>
      have hw := sound_scale n.natAbs hx
      rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)] at hw
      exact hw

lemma sound_flip {r : Row} (h : flip r ≠ 0) (v : ℕ → ℤ) :
    good r = true ∧ good (flip r) = true ∧ dot v (coeff (flip r)) = - dot v (coeff r) - 1 := by
  unfold flip at *
  split at h
  next hg =>
    rw [if_pos hg]
    obtain ⟨e,g⟩ := ready h
    refine ⟨hg,g,?_⟩
    rw [affine g hg hg (-1) 0 (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [e,Int.natCast_sub (by decide +kernel : 1 ≤ zero+zero)]; push_cast; ring) v]
    ring
  · contradiction

end Proof
open Proof

theorem compile_ok (h : compile t ≠ 0) : holds v (compile t) ↔ 0 ≤ t.eval v := by
  obtain ⟨g,e⟩ := sound_term v t h
  simp only [holds,h,g,e,false_or,true_and]

theorem flip_iff (h : r ≠ 0) (h' : flip r ≠ 0) : holds v (flip r) ↔ ¬ holds v r := by
  obtain ⟨g,g',e⟩ := sound_flip h' v
  simp only [holds,h,h',g,g',e,false_or,true_and]
  omega

theorem flip_ok : ¬ holds v r → holds v (flip r) := by
  intro h
  by_cases h' : flip r = 0
  · exact .inl h'
  exact (flip_iff (fun e => h (.inl e)) h').2 h

theorem compile_pos (h : 0 ≤ t.eval v) : holds v (compile t) := by
  by_cases h' : compile t = 0
  · exact .inl h'
  exact (compile_ok h').2 h

theorem compile_neg (h : ¬ 0 ≤ t.eval v) : holds v (flip (compile t)) := by
  by_cases h' : compile t = 0
  · rw [h']
    exact .inl (by decide +kernel)
  exact flip_ok (fun h0 => h ((compile_ok h').1 h0))

theorem zero_ok (v : ℕ → ℤ) : holds v zero :=
  .inr ⟨zero_good,(zero_sound v zero_ne).2.ge⟩


theorem add_ok : holds v r → holds v s → holds v (add r s) := by
  rintro (hr|⟨gr,hr⟩) (hs|⟨gs,hs⟩)
  · exact .inl (by simp [add,hr])
  · exact .inl (by simp [add,hr])
  · exact .inl (by simp [add,hs])
  by_cases hn : add r s = 0
  · exact .inl hn
  have h := sound_add (v:=v) (r:=r) (s:=s) (x:=dot v (coeff r)) (y:=dot v (coeff s))
    (fun _ => ⟨gr,rfl⟩) (fun _ => ⟨gs,rfl⟩) hn
  exact .inr ⟨h.1,(add_nonneg hr hs).trans h.2.ge⟩

theorem scale_ok (n : ℕ) : holds v r → holds v (scale n r) := by
  rintro (hr|⟨gr,hr⟩)
  · exact .inl (by simp [scale,hr])
  by_cases hn : scale n r = 0
  · exact .inl hn
  have h := sound_scale (v:=v) (r:=r) (x:=dot v (coeff r)) n (fun _ => ⟨gr,rfl⟩) hn
  exact .inr ⟨h.1,(mul_nonneg (Int.natCast_nonneg n) hr).trans h.2.ge⟩

/-- The checked quotient has small digits. Uniqueness of bounded
    radix representations therefore forces exact division in every
    variable slot. Only the constant can have a remainder. -/
theorem cut_ok (n : ℕ) : holds v r → holds v (cut n r) := by
  rintro (hr|⟨gr,hr⟩)
  · exact .inl (by simp [cut,hr])
  unfold cut
  split
  · exact .inl rfl
  next h =>
    simp at h
    let x := r + zero * (n-1)
    by_cases hz : keep (x/n) = 0
    · exact .inl hz
    obtain ⟨eq,g⟩ := keep_ok hz
    refine .inr ⟨g,?_⟩
    have hn : 0 < n := by omega
    have hn' : n ≤ C := by omega
    have hm := Nat.mod_lt x hn
    have hw : (r:ℤ) - zero =
        n * (((keep (x/n):ℕ) : ℤ) - zero) + 0 * ((r:ℤ)-zero) + (x%n:ℕ) := by
      rw [eq]
      have xx : (x:ℤ) = r + (zero:ℤ) * (n - (1:ℤ)) := by
        unfold x
        rw [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (by omega : 1 ≤ n)]
        rfl
      have hm' := congrArg (fun a : ℕ => (a:ℤ)) (Nat.div_add_mod x n)
      rw [Int.natCast_add, Int.natCast_mul, xx] at hm'
      linarith only [hm']
    rw [affine gr g gr n 0 (x%n:ℕ) (by simpa using hn') (by decide +kernel)
      (by exact hm.le.trans hn') hw v] at hr
    change 0 ≤ dot v (coeff (keep (x/n)))
    by_contra! ht
    have hμ := mul_le_mul_of_nonneg_left (show dot v (coeff (keep (x/n))) ≤ -1 by omega)
      (Int.natCast_nonneg n)
    have hm' : ((x%n:ℕ):ℤ) < n := by exact_mod_cast hm
    linarith only [hμ,hr,hm']

theorem bad_ok : holds v r → bad r = true → False := by
  intro h hb
  unfold bad at hb
  rw [Bool.and_eq_true] at hb
  have hl : (zero:ℕ) - C ≤ (r:ℕ) := of_decide_eq_true hb.1
  have hu : (r:ℕ) < (zero:ℕ) := of_decide_eq_true hb.2
  have hz : C < zero := by decide +kernel
  have hl' : zero ≤ r+C := Nat.sub_le_iff_le_add.mp hl
  rcases h with h|⟨g,h⟩
  · rw [h,Nat.zero_add] at hl'
    exact hz.not_ge hl'
  have h1 : (r:ℤ) < zero := by exact_mod_cast hu
  have h2 : (zero:ℤ) ≤ (r:ℤ) + C := by exact_mod_cast hl'
  have e := constant r ((r:ℤ) - zero) g (by omega) rfl v
  omega

end Row
end Linear

namespace Linear

structure Table where
  m : ℕ
  row : ℕ → Row
  node : ℕ → ℕ

abbrev Clause := ℕ

def val (σ : ℕ → Prop) (lit : ℕ) : Prop :=
  if lit % 2 = 0 then σ (lit/2) else ¬σ (lit/2)

def dual (lit : ℕ) := lit ^^^ 1

def unitC (lit : ℕ) : Clause := 1 <<< lit

def sat (σ : ℕ → Prop) (c : Clause) : Prop :=
  ∃ i : ℕ, c.testBit i = true ∧ val σ i

theorem val_dual (σ : ℕ → Prop) (i : ℕ) : val σ (dual i) ↔ ¬val σ i := by
  simp only [val, dual, Nat.xor_div_two, show 1 / (2:ℕ) = 0 by decide, Nat.xor_zero]
  by_cases hi : i % 2 = 0
  · simp [hi, show (i+1) % 2 = 1 by omega]
  · simp [hi, show (i+1) % 2 = 0 by omega]

theorem sat_unit (σ : ℕ → Prop) (i : ℕ) : sat σ (unitC i) ↔ val σ i := by
  simp [sat,unitC,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem sat_or (σ : ℕ → Prop) (x y : Clause) : sat σ (x ||| y) ↔ sat σ x ∨ sat σ y := by
  simp only [sat,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]

end Linear

namespace Linear

def leftLit (tab : Table) (k : ℕ) := tab.node k % 65536

def rightLit (tab : Table) (k : ℕ) := tab.node k / 65536

def validGate (tab : Table) (k : ℕ) : Bool :=
  decide (tab.m ≤ k) && decide (leftLit tab k / 2 < k) && decide (rightLit tab k / 2 < k)

def sem (v : ℕ → ℤ) (tab : Table) (k : ℕ) : Prop :=
  if k < tab.m then Row.holds v (tab.row k)
  else if h : leftLit tab k / 2 < k ∧ rightLit tab k / 2 < k then
    (if leftLit tab k % 2 = 0 then sem v tab (leftLit tab k / 2)
      else ¬ sem v tab (leftLit tab k / 2)) ∧
    (if rightLit tab k % 2 = 0 then sem v tab (rightLit tab k / 2)
      else ¬ sem v tab (rightLit tab k / 2))
  else True
termination_by k
decreasing_by all_goals first | exact h.1 | exact h.2

theorem sem_row {v : ℕ → ℤ} {tab : Table} {k : ℕ} (h : k < tab.m) :
    sem v tab k ↔ Row.holds v (tab.row k) := by
  rw [sem,if_pos h]

def matched (tab : Table) (lit : ℕ) : Form → Bool
  | .ge t =>
    let r := tab.row (lit / 2)
    let x := Row.compile t
    decide (lit / 2 < tab.m) && r != 0 && x != 0 &&
      (x == if lit % 2 = 0 then r else Row.flip r)
  | .neg f => matched tab (dual lit) f
  | .conj f g =>
    lit % 2 == 0 && validGate tab (lit / 2) &&
    matched tab (leftLit tab (lit / 2)) f && matched tab (rightLit tab (lit / 2)) g
  | .disj f g =>
    lit % 2 != 0 && validGate tab (lit / 2) &&
    matched tab (dual (leftLit tab (lit / 2))) f && matched tab (dual (rightLit tab (lit / 2))) g

def gateC (tab : Table) (k kind : ℕ) : Clause :=
  let x := leftLit tab k
  let y := rightLit tab k
  if validGate tab k then
    if kind = 0 then unitC (2*k+1) ||| unitC x
    else if kind = 1 then unitC (2*k+1) ||| unitC y
    else unitC (2*k) ||| unitC (dual x) ||| unitC (dual y)
  else 3

theorem sem_gate {v : ℕ → ℤ} {tab : Table} {k : ℕ} (h : validGate tab k = true) :
    sem v tab k ↔ val (sem v tab) (leftLit tab k) ∧ val (sem v tab) (rightLit tab k) := by
  simp only [validGate,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [sem,if_neg (not_lt.mpr h.1.1),dif_pos ⟨h.1.2,h.2⟩]
  rfl

private theorem matched_iff {tab : Table} {lit : ℕ} {F : Form} {v : ℕ → ℤ}
    (h : matched tab lit F = true) : F.holds v ↔ val (sem v tab) lit := by
  induction F generalizing lit with
  | ge t =>
    simp only [matched,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
    obtain ⟨⟨⟨hm,hr⟩,ht⟩,he⟩ := h
    rw [Form.holds,← Row.compile_ok ht,he,val,sem_row hm]
    split
    · rfl
    next hl =>
      rw [if_neg hl] at he
      exact Row.flip_iff hr (he ▸ ht)
  | neg f hf =>
    rw [matched] at h
    rw [Form.holds,hf h,val_dual,not_not]
  | conj f g hf hg =>
    simp only [matched,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨he,hv⟩,hx⟩,hy⟩ := h
    rw [Form.holds,hf hx,hg hy]
    exact (sem_gate hv).symm.trans (by rw [val,if_pos he])
  | disj f g hf hg =>
    simp only [matched,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨he,hv⟩,hx⟩,hy⟩ := h
    rw [Form.holds,hf hx,hg hy,val_dual,val_dual]
    have h0 : val (sem v tab) lit ↔ ¬ sem v tab (lit/2) := by rw [val,if_neg he]
    rw [h0,sem_gate hv]
    exact (not_and_or).symm

theorem matched_ok {tab : Table} {lit : ℕ} {F : Form} {v : ℕ → ℤ} :
    matched tab lit F = true → F.holds v → val (sem v tab) lit :=
  fun h => (matched_iff h).mp

private theorem val_pos (σ : ℕ → Prop) (k : ℕ) : val σ (2*k) ↔ σ k := by
  rw [val,if_pos (by omega),show 2*k/2 = k by omega]

private theorem val_neg (σ : ℕ → Prop) (k : ℕ) : val σ (2*k+1) ↔ ¬ σ k := by
  rw [val,if_neg (by omega),show (2*k+1)/2 = k by omega]

theorem gate_ok (v : ℕ → ℤ) (tab : Table) (k kind : ℕ) :
    sat (sem v tab) (gateC tab k kind) := by
  unfold gateC
  dsimp only
  split
  next hv =>
    have h := sem_gate (v:=v) hv
    split
    · rw [sat_or,sat_unit,sat_unit,val_neg]
      exact or_iff_not_imp_left.mpr fun hn => (h.mp (not_not.mp hn)).1
    split
    · rw [sat_or,sat_unit,sat_unit,val_neg]
      exact or_iff_not_imp_left.mpr fun hn => (h.mp (not_not.mp hn)).2
    rw [sat_or,sat_or,sat_unit,sat_unit,sat_unit,val_pos,val_dual,val_dual]
    by_cases hx : val (sem v tab) (leftLit tab k)
    · by_cases hy : val (sem v tab) (rightLit tab k)
      · exact Or.inl (Or.inl (h.mpr ⟨hx,hy⟩))
      exact Or.inr hy
    exact Or.inl (Or.inr hx)
  change sat _ (unitC 0 ||| unitC (dual 0))
  rw [sat_or,sat_unit,sat_unit,val_dual]
  exact em _
end Linear

namespace Linear

structure Deck where
  size : ℕ
  get : ℕ → Clause

def Deck.cat (a b : Deck) : Deck :=
  ⟨a.size+b.size, fun i => if i < a.size then a.get i else b.get (i-a.size)⟩

def Deck.push (c : Clause) (d : Deck) : Deck :=
  ⟨d.size+1, fun i => if i = 0 then c else d.get (i-1)⟩

private def leafF (l p : ℕ) (mode : Bool) : Clause × Deck :=
  if mode then (unitC l,⟨0,fun _ => 0⟩)
  else (0,⟨1,fun _ => unitC (dual p) ||| unitC l⟩)

private def joinAnd (lit : ℕ) (mode : Bool) (l r : Clause × Deck) : Clause × Deck :=
  (if mode then unitC lit else 0, l.2.cat r.2)

private def joinOr (p : ℕ) (mode : Bool) (l r : Clause × Deck) : Clause × Deck :=
  let c := l.1 ||| r.1
  let d := l.2.cat r.2
  if mode then (c,d) else (0,Deck.push (unitC (dual p) ||| c) d)

def flat (tab : Table) : ℕ → ℕ → ℕ → Bool → Clause × Deck
  | 0,lit,p,mode => leafF lit p mode
  | n+1,lit,p,mode =>
    if validGate tab (lit/2) then
      let x := leftLit tab (lit/2)
      let y := rightLit tab (lit/2)
      if lit % 2 = 0 then
        let w := if mode then lit else p
        joinAnd lit mode (flat tab n x w false) (flat tab n y w false)
      else
        joinOr p mode (flat tab n (dual x) p true) (flat tab n (dual y) p true)
    else leafF lit p mode

def deck (tab : Table) (root : ℕ) : Deck := (flat tab 200 root root false).2

private def DValid (σ : ℕ → Prop) (d : Deck) : Prop :=
  ∀ i, i < d.size → sat σ (d.get i)

private def FValid (σ : ℕ → Prop) (lit p : ℕ) (mode : Bool) (f : Clause × Deck) : Prop :=
  if mode then (val σ lit → sat σ f.1) ∧ DValid σ f.2
  else (val σ p → val σ lit) → DValid σ f.2

private theorem cat_valid {σ : ℕ → Prop} {a b : Deck}
    (ha : DValid σ a) (hb : DValid σ b) : DValid σ (a.cat b) := by
  intro i hi
  change i < a.size+b.size at hi
  change sat σ (if i < a.size then a.get i else b.get (i-a.size))
  split
  next h => exact ha i h
  next h => exact hb _ (by omega)

private theorem push_valid {σ : ℕ → Prop} {c : Clause} {d : Deck}
    (hc : sat σ c) (hd : DValid σ d) : DValid σ (d.push c) := by
  intro i hi
  change i < d.size+1 at hi
  change sat σ (if i = 0 then c else d.get (i-1))
  split
  · exact hc
  · exact hd _ (by omega)

private theorem guard_valid {σ : ℕ → Prop} {p : ℕ} {c : Clause}
    (h : val σ p → sat σ c) : sat σ (unitC (dual p) ||| c) := by
  rw [sat_or,sat_unit,val_dual]
  exact or_iff_not_imp_left.mpr fun hn => h (not_not.mp hn)

private theorem leaf_valid (σ : ℕ → Prop) (lit p : ℕ) (mode : Bool) :
    FValid σ lit p mode (leafF lit p mode) := by
  cases mode
  · intro h _ _
    exact guard_valid fun hp => (sat_unit σ lit).mpr (h hp)
  · exact ⟨(sat_unit _ _).mpr, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem and_valid {σ : ℕ → Prop} {lit p x y : ℕ} {mode : Bool}
    {l r : Clause × Deck} (h : val σ lit ↔ val σ x ∧ val σ y)
    (hl : FValid σ x (if mode then lit else p) false l)
    (hr : FValid σ y (if mode then lit else p) false r) :
    FValid σ lit p mode (joinAnd lit mode l r) := by
  cases mode
  · intro hp
    exact cat_valid (hl fun z => (h.mp (hp z)).1) (hr fun z => (h.mp (hp z)).2)
  · exact ⟨(sat_unit _ _).mpr,cat_valid (hl fun z => (h.mp z).1) (hr fun z => (h.mp z).2)⟩

private theorem or_valid {σ : ℕ → Prop} {lit p x y : ℕ} {mode : Bool}
    {l r : Clause × Deck} (h : val σ lit ↔ val σ x ∨ val σ y)
    (hl : FValid σ x p true l) (hr : FValid σ y p true r) :
    FValid σ lit p mode (joinOr p mode l r) := by
  have hc : val σ lit → sat σ (l.1 ||| r.1) :=
    fun z => (sat_or _ _ _).mpr ((h.mp z).imp hl.1 hr.1)
  have hd := cat_valid hl.2 hr.2
  cases mode
  · exact fun hp => push_valid (guard_valid (fun z => hc (hp z))) hd
  · exact ⟨hc,hd⟩

private theorem flat_valid (v : ℕ → ℤ) (tab : Table) (fuel lit p : ℕ) (mode : Bool) :
    FValid (sem v tab) lit p mode (flat tab fuel lit p mode) := by
  induction fuel generalizing lit p mode with
  | zero => exact leaf_valid _ _ _ _
  | succ n ih =>
    rw [flat]
    split
    next h =>
      have hg := sem_gate (v:=v) h
      dsimp only
      split
      next he =>
        refine and_valid ?_ (ih _ _ _) (ih _ _ _)
        rw [val,if_pos he]
        exact hg
      next he =>
        refine or_valid ?_ (ih _ _ _) (ih _ _ _)
        rw [val_dual,val_dual]
        have hh : val (sem v tab) lit ↔ ¬sem v tab (lit/2) := by rw [val,if_neg he]
        rw [hh,hg]
        exact not_and_or
    · exact leaf_valid _ _ _ _

theorem deck_ok (v : ℕ → ℤ) (tab : Table) (root i : ℕ) (hi : i < (deck tab root).size) :
    sat (sem v tab) ((deck tab root).get i) :=
  flat_valid v tab 200 root root false id i hi
end Linear

namespace Linear
namespace Farkas

def literal (tab : Table) (lit : ℕ) : Row :=
  if lit / 2 < tab.m then
    let r := tab.row (lit / 2)
    if lit % 2 = 0 then r else Row.flip r
  else 0

/-- Each 24-bit term stores a signed literal, a positive multiplier minus one,
    and a positive divisor minus one. Divide and round before multiplying. -/
def weighted (tab : Table) (c : ℕ) : Row :=
  let r := literal tab (c % 65536)
  let d := c / 2097152 % 8
  let w := c / 65536 % 32
  let q := if d = 0 then r else Row.cut (d+1) r
  if w = 0 then q else Row.scale (w+1) q

/-- For a nonempty list of terms, the recursion parameter is length minus one. -/
def total (tab : Table) : ℕ → ℕ → Row
  | 0, c => weighted tab c
  | n+1, c => Row.add (weighted tab c) (total tab n (c / 16777216))

def conclusion : ℕ → ℕ → Clause
  | 0, c => unitC (dual (c % 65536))
  | n+1, c => unitC (dual (c % 65536)) ||| conclusion n (c / 16777216)

variable {v : ℕ → ℤ} {tab : Table}

theorem literal_ok {lit : ℕ} (h : val (sem v tab) lit) :
    Row.holds v (literal tab lit) := by
  unfold literal
  split
  next hk =>
    unfold val at h
    rw [sem_row hk] at h
    dsimp only
    split
    next hl => simpa only [if_pos hl] using h
    next hl =>
      rw [if_neg hl] at h
      exact Row.flip_ok h
  · exact .inl rfl

theorem weighted_ok {c : ℕ} (h : val (sem v tab) (c % 65536)) :
    Row.holds v (weighted tab c) := by
  have hr := literal_ok h
  unfold weighted
  dsimp only
  split
  · split
    · exact hr
    · exact Row.cut_ok _ hr
  · apply Row.scale_ok
    split
    · exact hr
    · exact Row.cut_ok _ hr

theorem total_ok {n c : ℕ} (h : ¬ sat (sem v tab) (conclusion n c)) :
    Row.holds v (total tab n c) := by
  induction n generalizing c with
  | zero =>
    rw [conclusion, sat_unit, val_dual, not_not] at h
    exact weighted_ok h
  | succ n ih =>
    rw [conclusion, sat_or, sat_unit, val_dual, not_or, not_not] at h
    rw [total]
    exact Row.add_ok (weighted_ok h.1) (ih h.2)

private theorem fallback (σ : ℕ → Prop) : sat σ 3 := by
  change sat σ (unitC 0 ||| unitC 1)
  rw [sat_or, sat_unit, sat_unit]
  change val σ 0 ∨ val σ (dual 0)
  rw [val_dual]
  exact em _

end Farkas

/-- A contradiction among the weighted literals certifies the disjunction
    of their negations. On failure, return a tautology. -/
def farkas (tab : Table) (code : ℕ) : Clause :=
  match code % 16 with
  | 0 => 3
  | n+1 =>
    if Row.bad (Farkas.total tab n (code / 16)) then
      Farkas.conclusion n (code / 16)
    else 3

theorem farkas_ok (v : ℕ → ℤ) (tab : Table) (code : ℕ) :
    sat (sem v tab) (farkas tab code) := by
  unfold farkas
  split
  · exact Farkas.fallback _
  · split
    next hb =>
      by_contra h
      exact Row.bad_ok (Farkas.total_ok h) hb
    · exact Farkas.fallback _

end Linear

namespace Linear

/-- Each entry names a vector of fourteen signed coefficients and a constant.
The byte savings here are entirely outside the soundness argument. -/
private def vectors : ℕ :=
  (((0x42108321083e10842108420c842108420f84210832108421083a108420c7c20f842118420f83210842108421083e0c842108420f8420f83210842108421083a0c842108420f8421482e108421083e1084e0b7c210842108421282e1083e108421084a0b842108420f8421282e1083e10846108460b7c20f842118421182e108421083e108460b8420f842118421082e1084210842108420b842108420f8421082e108421083e108520a7c20f842118421382a108421083e1084e0a8420f842118421282a108421083e1084a0a7c20f842118421182a108421083e108460a7c20f8421184210829f083e108461083e0a842108420f84214826108421083e1084e097c20f84211842118261083e108461084209842108420f84210825f083e108461084e088420f8421184212821f083e108461084608842108420f84211821f083e1084610842087c20f842118420f821f083e1084610846077c20f8421184213819f083e1084610842067c20f842118420f819f083e1084610846057c20f8421184213811f083e108461083e047c20f842118421180df083e108461084e02 |||
  (0x2108421083a0f842108420f8420e83e1084210842108360f842108420f8421583a108421083e108520e7c20f842118421383a108421083e1084e0e8420f842118421283a108421083e1084a0e7c20f8421184211839f084210842108460e8420f842108421183a108421083e108460e7c20f842118421083a1084210842108420e7c210842108421083a1083e10842108420e842108420f8421083a108421083a108420e7c20f842118420f83a10842108421083e0e842108420f8420f83a10842108421083a0e842108420f8420e83a1084210842108360e842108420f84214836108421083e1084e0d7c21084210842128361083e108421084a0d842108420f842128361083e10846108460d7c20f8421184211836108421083e108460d8420f84211842108361084210842108420d842108420f8421083610842108421083e0d84210842108420e836108421083e108520c7c20f8421184213832108421083e1084e0c8420f8421184212832108421083e1084a0c7c20f8421184211832108421083e108460c7c20f84211842108321084210842108420c7c210842108 <<< 3316)) |||
  ((0x10842108420e8c2127c2108421083a10849f0842108420f8c2117c2108421083e10845f0842108420f8be117c2108421083e0f845f084210842107ca107c21084210841f1841f083e107c2108c2107c2108421084210841f084210842107c2107c210842108420f841f084210842107be107c2108421083e30845d0842108420f84211742108421083e2f845d0842108420f83e117421084210841f2841d084210842107c61074210841f284210841d083e508421084210742108421084210841d084210842107c21074210842108420f841d0842108420f8c2116c21084210841f2841b084210842107c6106c2108421084210841b084210842107c2106c2108421083e308459084210842107ca1064210842108421084190842108420f8421483e108421083e1084e0f7c210842108421283e1083e108421084a0f842108420f8421283e1083e10846108460f7c20f842118421183df084210842108460f8420f842108421183e108421083e108460f8420f842118421083e1084210842108420f842108420f8421083e10842108421083e0f842108420f8420f83e1084 |||
  (0xf84212842108421083a1084a107c20f8421184211841f08421084210846108420f8421084211842108421083e1084610842108420e84211842108421083e0f84610842108421083e5084210842108420e94210841f0842108423084210842108420f8c210842108421074e108421084210841f2842108421083e1084610842107c20f842118421084210841d0846108421084210841f184210842107c2108c210841f083e108461084210842107ca1084210842107c2118421084210842107c610842108420f8423084210842107c21184210842108420f94210842108421083e308421084210842108421084210842107c21084210842108420f842108421084210841f084210842108421083e108421084210842107c21084210842108420f8421084210842108420f84210842108421083a108421084210842107c21084210842108420f8421084210842107be1084210842108420e842108421084210841f0842108421084210742107c20f842118420f84210842108421083e10842108420f8420f84210842108421083a10842108420f8420e842108421084210836 <<< 3316)) <<< 6632)) |||
  (((0x8421083def8465084210842107ca109421084210841d28425084210842107c6109420f841f0842308425083e108421084210942107c2108421084250842107c21084210942108420f842108425084210842107c21094210842108420f8425084210842107be109421084210841f274250842108420e842128c2108421083a0f84a30842108420f842118c2108421083e0f84630842108421083a508c210842108420f8c23084210842106d2108c21084210841f284230842108421074a108c21084210841f184230842107ca10842108c210841f1842108423083e5084210842108c20f8c210842108423083e1084210842108c2107c210842108423083df084210842108c210742108421084230842107c210842108c2108420f8421084230842107be10842108c2108420e842108423084210842107c2108c210842108420f8423084210842107be108c210842108420e842308421084210841f08c21084210841f2742308421084210841d08c21084210841f464230842108420f84214841f083e108461084e10842108420f842138421083e108461084a1084210842 |||
  (0x83a11842108420f8420e8461084210842108361183e107c2108c210bc21084210841f0842f084210842107c210b421084210841ef842d0842108420f7c211ac2108421083def846b084210842107c610ac20f841f084230842b084210842107c210ac21084210841ef842b0842108420f7c211a42108421083def84690842108421074a10a4210841f0842308429083e108421084210a4210841f0842108429084210842107c210a421084210841ef84290842108421073e10a421084210841f274290842108420e7c2129c2108421083a0f84a70842108420e7ba129c2108421083e1084670842108420f7c2119c2108421083def84670842108421083a509c21084210841f284270842108421074a109c21084210841f184270842107c2108c2109c20f841f0842308427083e1084210842109c20f7c2108421084270842107c210842109c210841ef842108427084210842107c2109c210842108420f8427084210842107be109c21084210841ee8427084210842107c9d09c210842108320f85250842108420e83e12942108421083e1084650842108420f7c2119421 <<< 3316)) |||
  ((0x42118421084e108421083e108421384210842108420f84e108421083e1083e1384210842108420e84e108421083e1083a1384210842108420d84e108421083e10852127c20f842118421384a108421083e1084e128420f842118421284a108421083e1084a127c20f8421184211849f08421084210846128420f842108421184a108421083e10846127c20f8421184210849f08421084210842128420f842108421084a108421083e1084212842108420e84210849f083e108461083e1284210842108420f84a108421083e1083e12842108420d8420f84a10842108421083a12842108420f8420e84a10842108421083612842108420f8420d84a108421083e1085211842108420f84213845f0842108421084a118420f8421084212846108421083e1084a118420f8421184211845f083e108461084611842108420f842118461083e1084610842117c21084210842108461083e108421084211842108420f84210846108421083a108421184210842108420f845f0842108421083e118420f842108420f846108421083e1083e11842108420e8420f846108421084210 |||
  (0x1f083e10846108461c7c20f8421184213869f083e10846108461a7c20f8421184210869f083e1084610846197c20f8421184213861f083e1084610846187c20f8421184210861f083e108461083e187c20f842118421185e10842108421083a177c20f8421184213859f083e108461084616842108420f84211859f083e1084610842167c20f842118420f85a108421083e1083e1684210842108420e85a1083e1084610846157c20f8421184211856108421083e1084615842108420f8421085610842108421083e15842108420f8420f85610842108421083a1584210842108420d855f083e108461084e14842108420f842138521083e108461084a14842108420f84212851f083e1084610846147c21084210842118521083e108421084614842108420f84211851f083e1084610842147c20f842118420f852108421083e1083e1484210842108420e85210842108421083614842108420f8421484e108421083e1084e137c210842108421284e1083e108421084a13842108420f8421284e1083e1084610846137c20f842118421184e108421083e10846138420f8 <<< 3316)) <<< 6632)) <<< 13268))

private def entries : ℕ :=
  (((0x3719ec8359082e4e5c9ab931709279041a4783cc27934f169c233a7084796892b1252249c49289231242247c48e891b1232245c48e88a6fb49f68bed07d9efb39f66bed27cace855d0a3a137424e845d083a0f741ce835d063a0b741ac935447a0ce3c1a7844a47948e95a3234a2263d51729c9938d47988e21231c46228444f88a70945f283e5068a09f390889e103c1e783a9e7cf1091a12139f28ae0e5120a1453a8a7113920723ce471c8d39205042e47dc90b59f6b42ae7d5d0a59f4b3e947ce909b1f36424c7c98f7cb6e2499282bcf579caf415c7ab8e571aae415a72b5355a4ab455682acf559cab355682a0f5420a63d4c8294f529ea13d407a7d34da69941267a4d642aa85510a9a15242a285410a7a14e429a85310a5a150319e634096792d01e9e3d405678ad00f9e1f402878510081e10401278250029e0540047808f921d2449307a11166a29e49c6738cd71a09d393073250311ecd3d249a11249250946128424f849d094cc493dd24da49935ea8a48e209d2a490871a517ba0f7419a72e0d5c209c3dc673dd04f1eb845087ce4f7b9e9e3d3a7a7113120e33a4682e104922e34532918914c229b3e468b2504c9ec93d44821127aa0c941308bd507a9cf541367ce0f7aa0c339867a6cf4c9e98 |||
  (0x707a9ce5394a2553ca27944c288358f099dcd28244e446490b8faca3344e46a424f7396e345907af4f5d16a2494099e0e3b9a624cc2a148e291c263eac85250a41b3c36429429185210a3e147428d7c98f729ea839d06c24d645ac7334f661acc3990632105e9abd417472e8d5d24a14d3a927164d989b31089a0d3391a6930d289850301e4e3c5c7090fb89d713ade6dbcfb39d673ac06d810aa9f4d3a9a7d20ea423473a866d0cda11f413a8284f10991d2d3a587ca0e9419234e426444b7aa2e751c66324e601ac03d7c72f935c1eb039366a6cd4ca091412091dd13b9c6c38d6799ce33aa6248c28978e2c9a593cae715d3291c44388678fce1f9c37346e78d4e1a9e213842706cd0d9e1938327844e089c0e341c7820e041c07340e7810e021d50327084d509a1f34424e6c9d2919f1e3a3c6c44c849ce241ac6afd05622a04d3c7a455421a58387c68d8e1a1e323a987500f939d273e4a7494f90a711397a8a7d34c24833cd26990e2b245044a084e0d91a5214238638c9711ed645a27ab0e5622a15536a26cc3c2061485a74f0f9a9ae231448280d4222833cee799129c1b3846427484d849ee53da29b250641eb949705ae124e9c8338c8a1892292052489a8c7937aa692510881dd2391c6235ee8395 <<< 3748)) |||
  ((0xa41f4c2c8858f0b2a144c2898412082a094c12a815302aa024c04b5c92b92d6b4ad685a51b12d574aae7d552a5214a4e7874e4d9c99396270b4e169b2536466a7cc8f95192a36488c7d08fad195632a46538ca51946328464f8c9d1936326464b8c97114e189431186210c3e187430d86250b4616842cf859d0b59f4abe947d26fa49f48be907d1efa39f46be8c7d16fa31f25bdca7ba8f541e67bcce799af339c87b8906aa4d445a88350e689ed035a06b35564a4c8418e7b1ce639cc63d867afce5f98bf317a5af515caeb859708ab0f54a0a725449a8124fac9e4d38c26d74dae995932aa61649a49351248a44f481c7c54f0a1e0c39207144dc81b8f371c6e34dc79b0c32226038b06160d2b225360a4a948e2814503c9ec135626984d5896912cc1b26323c6078bd816ac2d405a60b5615a42b384a686960a24143c1a7035604a409580a9014e019a0358049008f009c0138006800ebc9b793eec75d8eba9b753ebc7578eac9d523aa27d2529e193c36548c9cc939f173a2ea444b8494e32d925325350aa9951326a0cb3c287240c86188f2b2e5258a4a94142826503ca081350241e3b447290c8e101d663aba8cf129c97384a389c5d28ba317422e9394e729ae535c84b90c711ed44198a324c5c96b951 |||
  (0xa0cc419e7f28fe49fcc3f167e28fc49f903e1a7c3cf671e973c287734eea9c5438a86e4cdc91b8f35226924d27994e329a6530ca59896309c6130c2798112fa05f3cbe6968c2d165a2cb0516122b225644a8914d0299c5368a461497281850609cb139027184e449a81292241a44308889050209e41348288f901f203c487278d8e1b24344468c8c98192a32506470c8d192230406070c0b181230605cb0b9017182e4054689900f241d3c3a706170b2c16502c9058e0b1a1656e49dc95b5a76b3ed2ad5d3aba74b4a9675292a3a53a4670acd939b1d3436688cc8f96972a2a545c9d39325265646a48cd8f1b171a08141117e20fc3df863d087a04f005e043bc677a2e941d27ba4e749ae949ce739cd739ae625cc8388a7110e225be437c96f10de3dba7374d6e98dd39ac7b4906816bf297e5af095e18ba2d74cae185c2ab845607a8ce5190a25542a284b4d989935306260b4c2a934d267248e48a49045207a30b461c873d0c7218d432e8459085a10e3f9a7f30fe59fce3d9a7b54e491c51389e7134da69b0c3620692cd251a523222644cc6918d530a86148bc796102b325234a4b140b281250489ea92d325a248348a7910f1f263d487a90ed01d2e32586480c92181a30286090bd515a62b344e789930f <<< 3744)) <<< 7492)) |||
  (((0xf5c3eb07d10f9a1f303eb07500e981d34386070b0e221a40346068e0b9a17642ca85900b1e15382b105210a3c147428c85180a2e1444286850c0a14142428684ce0932106020b841608221034206040f079c0c3418902cf051c0a88130825e04ba096412c025704a20934126024a0492093c0c701a202c205780ae815902b0055c0a8814d029805280a481620142027804e80990130025c048808d011802280448090b81f6d42c47d74ead215936b26564bac93593aac95551aa9b4f42987d30da6194c369465291a49b494a908d20da4214732847d00e9ead3c52785cf0a9e1d3a367464e989cad3942725ce4e9aa5344a6474c9298a3314a606cb8d9299245a465c8cc90a3204240947938e1f1c4236a45cf8a9d15362a6454b8a9515262a54449889b0f321e6c28c85170a56125424982910536026404b809efe49f85be4a7ca6f741ec7bd8e7b1af655ea73d0d7a18f325de6bb4c76a2eb41d69ba52749ce64dca6394b7294e555c64b8d37124e245c45b7526c1ed84dac834d26922d241a46b45366a4cd319a5b34a66a4cc459863310659ecb39967328d63a2bd21788ae925c94b835606ab0f5220a359429a7d84f2e9e313cba7564eaa9d5538a270d491a9131145a28d4498892d126a1d1432086310ca |||
  (0x741ac832d06520c941a28241047a08e41228141027a04e4098802d005200940108034fa61f4b3e947d24fab1f123e227c3cf871e4a3c12785ceeb1dd53b98772cee51dd03b1e7638ec69d8c3b18752ceaa1d133a247444e881d0f3a1c7434e869cd7392c722ce4b1c53389c7134e061c0b38147024e069bcc37ac6e54dc71b4c36a26c40d859b0a361e6b48d279a0e341e6638cc6998c332e6458c8a99143226642cc85191931b0635cc6b18d1319a6330c65189830ae6134c2917ce2fa65e40ba7974e2e9a5d34b8616cb2d9c5a28b4496902c125850ac9958c2b165638aa695522a205438a8f149d2938526ca45948f289c5160a04140728304f589e813cc27a64d389a6932225c24b7896e92d925b04b5c96892cd25984b2896492d1251e4a38947124f242247408e9118e22984544888110b22144448826104a209e403880a0f921f1a3e647ac0f571eac3d447a68f4c1eb03b587680ecc1da23a3c7498e4d1c18382c7088d901b1636286c48d941a2634406878d0d1a18342c6870ccd1998323c6270c58182e305860a8c141826303060c0bd617a02f305e68b2215c22b7856e8ad915b02b5c5688acd15982b285648ad1151e2a385470a51141827444c8098c1316264446808cf111c225040688190fb01 <<< 3744)) |||
  ((0x106c20c8411083a0e6c1d58329064e0c941918321063e0c7418d830f042606440cf811d0236046408b8121003e007400d8019002e0083fcf7f9cff35fe63fcb7f94ff25fe43fd17f20fe39fc9bf527ea2fd39f89be507c1ef839f06be197ab0f55dea4bd517a20f43de853d097a26f349e68bccf791cf245e25bbca779aee31dc6bb0c761eeb39d693a917520ea51d24ba537398e72dce539d971b0e35dc6b38d47122e141c27b84e709ae151c09b8127022e041c08374c6e16dc3db6736cd6d98db31b45b6936ca4d949ae8b5cd6b26d149a26344b6894d149a08b40c6820cf3d9e733ce6734c96592c325764acc925929b20b6422c7418c6318e629ac54d88931156128c235826304b60a8bd4d7a92f475e0cbc39766aed25d3ab87170dae1a5c12b821703ae0e5b9ab7316e5adca5b92b7316c5ad8a5b12b6216c72d4d5a9cb435687acce599eb2396482c4f58a0b0396062c0f551caa1d44c28575098a15d40b2815502a9f513e526ce4d1a9a61325a64a4c92995d30b26104b9e97392e6a5914aa0953d2a7a52249c2937926ea4d949b0935d268a4cd49989329264a4cc49269149226244b48a08f3d1e723cd47988f491c4a34846948c31165a2ca4518882d10921d143a0873d0e621ca4212842108c20d |||
  (0x1d7a36f475e0dbc1f773aee75d0dba1f733ae715ca1b93d7276e4cdc98b92f7246e46dc8cb9157226e47dc0eb71b6e32da7db0eb6456b86d6f5addb5b36b62d6bdad1b59b6b32d655ac9b59d6a3ed075a10b31f6542c8858d2b11f6236c26d7ceae1b5c3ab69564aac91593eb075622abc3577aaeed5d9abb1575eae8d5cdab99572aae4d5d1ab215636ac9550da9a1523ea46548ca7954f3e9c7538ba6154c2698cd2d8a5af4b5a968d2cda5994b6294b5291a5174a4a927524ca4a74832905d20aa427473e8e8d190a31b45328a6d10ba21f423a846d00e9f9b3f3a7cc4f159e133c22787cece9db13a5a7484e8b9d1b378a6d0cd9e9b3b36666cc4d979b2336366c64d8a9b13364a6a6cd4c9a973532685cd0a9a11341e6864ccb999b3232645cc90989f313a626cc5398233042607cc0e981d2f365e64b90969b2d325a7ca4e94a9274a4ecc998932f265a4c8c98d931926324ac48d791952336446489590a9214e3c6478b8f151e3e3a747518d9f1b4e349468d8d251846308460f8c1d18322e5c5ca8ba316422c7c58e8b1b163e287450d8a19142e285451289a31342267c4ce89ab114a208c410881f103a206c40c881d0f361c6439486a70d4a1a8c350869f0d3a1a6c2cc85970b26128c210841f083a <<< 3744)) <<< 7488)) <<< 14980))

private def rawVector (j : ℕ) : Row :=
  let x := (vectors >>> (70*j)) % (2^70)
  let x := (x ||| (x <<< 344)) &&& 0x3fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 172)) &&& 0x3ff0000000000000000000000000000000000000000000fffff0000000000000000000000000000000000000000000fffff0000000000000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 86)) &&& 0x3ff0000000000000000000003ff0000000000000000000003ff0000000000000000000003ff0000000000000000000003ff0000000000000000000003ff0000000000000000000003ff
  let x := (x ||| (x <<< 43)) &&& 0x1f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f00000000001f
  (x <<< 48) + (Row.C-16) * Row.repeatUnit

def row (k : ℕ) : Row :=
  let y := (entries >>> (15*k)) % 32768
  rawVector (y % 512) + y / 512

private def offsets : ℕ :=
  0x8c028500131bec600d0130840545601f23d7740102100a1c4240010020d40308889558c46024024060030010060080180d02a35400000004028058090100300680207a04c0701216a02c010010280240103b776abc508090a0000021250000040100200c0094d1333140bc8684d0385fd7580207a19814873020e501502825f2fcc28ac2540513c2f622c02081b0fad4606fa8860051b4a39481860d06589a08a5ac4fa570601380080b066088008000000000000000000000001002000000010000000000b00c0040180101609c0201d01000065b30142018631670dc4a05b1ce05e9c00500008802ca58000cc0201c0052b80042580f074050220a70041f4010042380780791910e1700e0080400545c8f1006250410020be0980185c058da4948130ac0140181003a04800000036000000000460001503c02c000088272562e82d0c40500000985200c004000030340e40280e00a004dc80e0140040782f026100bb8560401a03e1170c2000150090be10c1414329c310720170160bc0411310a141160b7024384870f91e02d008823000000000691d013c218d90100ec1805902e07c088240100ac0204e0342bc038150122682b8201741783201a0420380480d01a0601b08e0000fc00821000004028081440b81100703e1500f00e0260640000300601c030000000000084300c0200a00300a01c0780000a0840001a0681909b83d0220000004b024000068b6268284818770141c45a8b00061a41901f0040b4050130120780a80a0660a04580c0220c80d0100a60941d0101023940780100e0cc0e85a00c1a88205d05206426019002030038011540600106a0fc1f00980b12a2ac1d8010081140080400c0b01581400c21c05002000014060010080440000606e0e8188050621780100900c0183083203800c1203a03002c2b802002020008010060080f0000000140000800402c01011036004280001581ec020eb

private def slots : ℕ :=
  ((0x288305f2a4faa2128001920fd07e3c9e2867c40cdf255ec7a21d6a6c12a1ef3d71a1647ce48d37d9ab355d08811b305eed1ba038a28e744ccbeacf8736576c0223e6fcdf927736c2881401e6335e72d77eb50f91298f56601258ec13a44a5cfd924deb788fd5110d91b8eea807f2610d4b805b7ea44c898521ea3d3dfa33fe9496c9c9103927a212902e4471fb0d79ecdae3393c92f3626146cf72dd6681ec5d62462789ef503b7b837388ff00800711bb8758c04a4071270274f26698da140004abd028385c19b7688a2c2a5bd503a0720e08894d4430fb6b89eabf1f47d9c8ecc9a5bf298b3da8d0d4913eaffb561f2000000560c5f44485de2066901b685e76463e2f943b577138cdf65fa13946dbe4fc9b56b1399d2cabc6026f9897cc59783e3028dccc86a3fce8155bc5000e62ddcd65055ce04dbc968465bb4023314428b11a2876bbd6a8b9e5350d195c8d09a0cf5d353b5a5a09d6314422f7a882705665988c8fe430c4d4b5d02a80007e34e1a6773297e1f2fa15c0999cfd53b1c3ae70b411567f0826833a10f7872981bd30a9203193702c6f28187505d81afaaf8f83ade754fd48573db21291f16d83fcd860f0525a920300d19df4505c8c398101f935113a3efbc88defacc5f6e539d6545ee68577996681e0254c78949975796a11239f154f0ce2a41d73ad8002a054c9e93c2b56a714344e0e0030dcc9f7eeaf063cacdd9b736316d753e8267951b17a6b2d35e91991d271144b452f599468a82aef003a663994db7d6c047eda0b5b5eb3519a4af04a14c93a7be98b35014cd39a5e2a77b954a64c39861f9a0c484120434cb2752d42bcf5b44265c6f757e2132f3576bf21697508d56d08f577a05d854f77a7fb3d4adb28b7ad70c2d8cdf90cd385967deb08e9cae30b728e157b366158cf4d7c193e697f43b1b17020ab0c7b2cb71d5046dfe2487531000397b1147497ce922e509e38b2 |||
  (0x76a6bfb0c940975e55706f679f090d0f7a483ac725b691a57d4d1f32daa09dc90f8909bdcf1188582b320dca06a211216d9b041d54cf7707b54b3296df2ff66af4f5f794e138817d90df95007399d10811769b47a19c4fcdc00061f99bdb7798a575f08893321b1ee917be7368180c9473af0261a8c0166a1a1000ab2906972faf3cccdf8c0595b41206c4acb8f65448cc942764326f80b368ecd9004a040b68e72e5a04c508ae5bd45f95e62a820f28ddb0ad0970b3309c34b198939e905675223b3b7aafd90aa83ab69596406f1b1bf254b84dae2d3387ded71d638a2aed51d0135fb2d0357338f3c9691a7c3c18a2af62c6bd2bcb5bc1c1598b355e156b3071f052750137dc98fb1e6b4f88bc02f7865e80e80eb62129d6dbaded4f6273d84ad5612a8007ec51c423af41d722a7bdb4a9022abe78b060af1ee3b542244ef71de6e1115a0c3bfeac67e71c93bc8bb27181ca9f68c26f8b9c7da077db4ce1d1f1f9487337d1b4f422ff36ed0ae67c489877ac162fdbab2e3a4900b3ee3ea2a2986a61ade9cd0e33e0e00d00bd874313826fcde4beb01bf9d44e5341da04bd3136ddd71bd4fd2dcd118f01e5baf9aadfb3faee0c45d4472468616a2f33d0eade075f168b69541b0f641914701cc960d27dc5f889b3a4111ef0b6158f31e156778eee4138b49e92adaf9c4ab69997b76464a0a4fa779af611a53a0da78794bf1abce4cb403e261269cd2e63c2bb59042c5361b99d796c0b8a4321095ac37510feeade0aab96624b3f58a0eeb68ff15ab555e3ffd1bc3f07c804e86d085a4f9901b90ddb94b600051ae21834555926b8010a45e3f74b5aed9a5b34f92fcdceda4bde90cbbcb00175319bbfa50495700851a92b21bca9e15e399c64ce0123803e80cff9fa0f98b1f211c0c1d8c3a1182296a3c08820f39f861c3653f4f479216735475a50755b59893ef52314ce7d38ea86ef73ca6df1fddf951 <<< 5576)) |||
  ((0xb2c5542dc103eadcf23668fd723bb445e34eae36a29d05968eec8a0014cc327b086e0cdb818227590dc1b794493773846d7400131a68c35962c1547d1e6ca82fcd00045e8b9fee3ea4623dc2be8ad5032059f7382000e040a246aeb610326163a28d61e55361760e414e38d16fca054b4704014b8ad1b60bf862655fca5097220e8ec758da99b506ddcd2d34ae9552997b465f3dda13f0b5fa4b2f8bbc292eef72dc961d934dfe137c80f1173ebb6dac74e0ec2f0cc18e515d99152d366b85becc6b053d1d24979bb18a7056c0bb7c5e8faab963f04004c84b77c2f2f31cae22344581d840d88fdf98283b68cf087068286ca6a5cc1ab800ce98c8c66ce5496060b322bba73aedd93001b14edf5de16329029aba93aae60176c5d9ddf1d712b716400386679ac4ac6b0f1eba43e53e63596fccb78cf7c6a87a2bd2618b0fdca7b8917b0f442d78e2d0a398c7e60412105a0dcd43955837c50d6e133399a883501e0a5c543418b0189b3cc980d7cb9dbd46f2779ef362a0401bdadf3b3c6c51011518323d9acaec0522a7808b02df242c5f5779eb07822923cc04412604f3ab31c80f239ab643a1636e91874482590f91d6bdf98542d0f8023df52ec931c59e113cf49cb676e3d771ccee872911442e3cd34fa4414655811807692e0009cd4407a687e107aa741e51e9ed80f839e4d485df1017eb289c3bf3ce596e6dcd4f11a474b4e37f60d09fc43be0c2ad8b9575ba9a9ac61e97c0f8e222ca3004cc835d519300074db881953f3ef4ee25e9c24976c678cdd3440c60bf95533e53178c15f93ada6a922b7255b5938892c6d6daac1b69a576f529aa11221bc146d5f29d5205125bd1704c5dc2643bfc504bf90f9d1d1ba2df8b2e8d9989498ca5d33ac47359e44699604c0bd591abbb8606ef9a17f36db5be0005edc640010aba32d8bbecba1832ded2940f1367b60000b116d7346bea8bfa1c2231ee8a6a |||
  (0x2a0dd85d554ef48ac0f5e07b310c926ee4b803578229918fc4289a419549bb67aba2c988d91349bb606869bb226c34772afa6a814b075cfb5f63eb5e941f451e7d19922d96b6d6bad359eb206c9fb57eae713a59b5135afb14ddc97c7c23197bfbc7be9fe5ce7a5e4a7a67a4cf74af90f89c6938c15cb8ac2fbc5b1d1f9fe17e9a0dc65606a19eeadd34ff73ee6dcaecbde9ba0015d84ef7f65a5b7a957a344007a50d7b495dc68f26a594e649e0990d8dca41050d16894d636340f82b76074f57abb03d7ac2fed90077e7db3f2065d9aea4730000b6a001c90efe40388cb40310ee4e519ee0a4b0a26c4c44838052d240a7c548de953b8c4d51600f65d0ec22ae5a75d46ed3be1c05724e92b85a448b2634edec50647eb893b2ce526f7d743686e2ee11db17800a6fb73dc775ae5588afca4c52fd621e2dd7e369c09c6e10b9fdcc8bdbd3af89a62f6ec2b384241c297457b26bc9943b74701a0a57014345c24a2f8e0ad1cb38e182d7379f7c61a656f54e89590166c0fc5552bb3761f3551f0e80cb274c86d94fd60833d5758165e5567a437978171d26557fafcc2d402d77172a0019572c9ea77fa9bc837e3fae4d89d92e9903ced838d79921b228a621dd936f2f0f7da0edc301c8aa789d48c55d16eb3d0d7ec928454d71c73c27366d77e4740763d24fe66324e2c68724d7ca41c6fe71c070801aaf9622ad5a51fd23db85928d63ff32ab27733de71063df7336477528e94c87d92390e3d69b151a344d4030ed13b9f22e89d0a70b85c0189c9e2e87a351737df7b7e19729b8ac2b86a18456b6576454588066d42f9e6f7a39f84acd8c5ccaf3305669e8067f8cdb343a35eaa2fb1c98d055da65f4afc57f25ca0968439632be56cab95146e5228c22c091b0020108641b58b5719625565384040680a01201404033005120e3e9e16c03ccaa26acfdd9bce19cd7d8f91dc5a79a6737e23a269456e27 <<< 5576)) <<< 11148))

private def rowIndex (r : Row) : ℕ :=
  let k := (r % 1000000007) % 512
  let d := (offsets >>> (11*k)) % 2048
  let j := (r % 1000000009 + (r % 998244353)*d) % 2027
  (slots >>> (11*j)) % 2048

/-- Hash an atom, returning its suggested literal. The matcher checks each use. -/
def lookup (r : Row) : ℕ :=
  if r < Row.zero then 2 * rowIndex r else 2 * rowIndex (2*Row.zero-1-r) + 1

end Linear

namespace Linear

structure Circuit where
  size : ℕ
  root : ℕ
  tape : ℕ

private def joinC (start op : ℕ) (a b : Circuit) : Circuit :=
  let k := start+a.size+b.size
  let xy := (a.root ^^^ op) + 65536 * (b.root ^^^ op)
  ⟨a.size+b.size+1,2*k + op,
    a.tape ||| ((b.tape ||| (xy <<< (32*b.size))) <<< (32*a.size))⟩

def build (lookup : Row → ℕ) (start : ℕ) : Form → Circuit
  | .ge t => ⟨0,lookup (Row.compile t),0⟩
  | .neg p =>
    let r := build lookup start p
    ⟨r.size, dual r.root, r.tape⟩
  | .conj x y =>
    let a := build lookup start x
    joinC start 0 a (build lookup (start+a.size) y)
  | .disj x y =>
    let a := build lookup start x
    joinC start 1 a (build lookup (start+a.size) y)
end Linear

namespace Linear.Small

/-- A library of weighted implications. Equal weight patterns and literal
    widths share a header giving their start and entry size. The first
    literals of each entry use a short dictionary. -/
private def common : ℕ :=
  0x363fd0252794f17f73bb03538d7f61f01cd4fb3098831980a20a60ae0b63941f45141c310b14c15229b20a01c14d1312dc01713566e1cb1c502331937518617a0683de03a33f1d72440273f93df36b21202a0e208b66f0ea3110ee29019e08f66d03066c3ba0660553712ea1eb11a0702190f13c204932414908854a2292470130ed10a23416401604b1e50df43a04f09517b12257b28e57916643b05a24b37339614607210e3dc12d14f3dd0cb09111b01428f2000e303802e02223a1ec19902106b17012322011924901225714e24e0cd21815024506a2563760fa00f0710392261e955a00a0c23702580580420fb04e04311d1600831e405e04619b050bf401905454705303106509216305721f19d04804d22400b04703408154802904c1c90101480282480110dd27632307a06e09a54904a20c1512270242f407b09019c2f102600e0e503d02c02021e10d2591710180ce10c0800330e70de16207d03f20d1ff0641210560cc12403b05f04428b01d07f00306f02d0320e904100500c

private def headers : ℕ :=
  ((0x39700000000010101000045639796f8000000000700000045636b96f0000001010000000066633b96e8000002000000000066630b96e000000000000100001362e796d000000000000000001562a896c0000000000002000035627296b0000000060000000056623816a000000004000000005661fd969000000000010000002461cb9680000000020100000056618a9670000000000000020123616416600000000001010000456127965000000001010000005660e0164000000000000201003460a596300000000000010000236078162000000007000000005560371610000000000000200002600d16000000000001000000465fab15f00000000000030000345f6795e00000000003000000455f1515d00000000000000000035ecd15c00000010101010000665e6d15b00000000200000000565e0515a00000070000000000665da515900000000000000003135d6115780000000000030000335d2e15600000050000000000665cc815480000000000000100245c6e15300000000000040000345c1d15180000000001010000345bcc15000000000000010000355b6014e80000000000000000365ad914d00000000900000000565a6414b800000007000000005659e894a000000000000020001259b69488000000020000000055594d947000000005000000005658be9458000000000200000045583a944000000001010100005557bd9420000003000000000066571b940000000000000200003356b293d800000000000000001455dc13b0000000000000030023554c938000000000000002002354b9935000000003000000005653749318000000000000000025522912e000000000000000004650a812a80000000000020000344f9e92680000000001000000444eaa92280000000000000000564d1e11e80000000000000000664bb011a80000000000000001134a90116000000000000000002249f61110000000010000000055482010b000000000010000004545f4904800000000000100003344b98fd800000000000000003541e38f58000000000000000012406a0ec00000000000010000343db50e200000000000000000133b0d0d7000000001000000005636bc0cc000000100000000006632ba0c1000000000000001002330050b480000000000000000022da70a7800000000000000002429290990000000000000000033264d08980000000000000000451ee3873800000000000000004418eb85b800000000000000002312e083f80000000000000000340ae1023000000000000000005500000000 |||
  (0x66adf99400202020000000000886acf99380000000001000000046abd99300000000000000007136ab199280000011401010100566a9e19200000080101010100666a8c19180000000100000000256a7899100000000005010000456a6819080000000002010000456a5799000000010001010000466a4298f80000010101010000566a2f18f00000000001000000346a2198e80000000b02000000566a0e18e000000009020000005669fa98d800000008020000005669e718d000000007020000005669d398c800000006020000005669c018c000000001010000004569af98b8000000030100000056699c18b0000000010100000055698d18a8000000000000000047697398a000000101000000005669601898000003010000000066694e1890000001000000000056693a988800000800000000006669289880000006000000000066691698780000040000000000666904987000010000000000007868eb186800000000000000051368db186000000000000060001268d1185800000001010000001568b5185000000000010201003468a31848000000020202010055688f1840000000000000000026686f1838000000010000000035685718300000000004000000456841182800000005020000005668271820000000030200000056680d181800000000020000004467fd181000000100000000004667e1180800000000000000006867bd180000000000000000007767a117f8000000000000000213678d17f0000000000001020023677b97e8000000010000010025675b17e0000000000000010025673a97d8000000000001010035671c97d000000102010101005666fc17c800000000000500003366ed17c000000000000400003566cf17b800000000010100004666ac17b0000000040200000056668b97a8000000020200000056666b17a00000000000000000676645979800000000000201003366339790000002010101010066660f978800000000000700003365fd978000000000030100004565dc977800010101010100007865a997700000000a000000005665829768000000080000000056655b9760000001000000000067652e9758000000000001000003650f175000000000000202003464ef974800000000010100004464d39740000000000000000057649b9738000000000000000001648f9730000000000000400012647b9728000000000000050023645f9720000000000000020024643797180000000000040100346413971000000000000101003463ef970800000000010101004563c <<< 7508)) |||
  ((0x486d8e1b800000000403010000556d891b780000000002010000446d851b700001000001010000476d7c9b680001000301010000576d749b600000000201010000566d6e1b580101000101010000586d649b500000010100000000366d5d1b480000010000000000366d559b40000000000b000000466d4e9b38000000000b000000456d491b30000000000a000000466d421b280000000008000000456d3c9b200000000005000000466d359b1800000d0c05000000666d2f9b100000000103000000456d2a1b080000090803000000666d241b000002010001000000476d1b9af80000010001000000466d149af00000050401000000666d0e9ae80101030301000000686d059ae00000000301000000556d009ad80000000900000000556cfb9ad00000050500000000666cf59ac80000010200000000566cef1ac00000050100000000566ce89ab80000000100000000576ce09ab00000090100000000666cda9aa80000070100000000666cd49aa00000050100000000666cce9a980001030100000000676cc71a900201010100000000686cbe1a880000010100000000686cb51a800001010100000000786cac9a780001000000000000576ca49a700000010000000000686c9b9a680000000000020100036c929a600000000000000000046c869a580000000000000009136c7e9a500000000001000001146c739a480000000000000201246c699a400000010e02010101566c5c9a380000010202010101566c4f9a300000000001000000146c449a280000000000000700236c3d9a200000000000050300346c349a180000000000030200346c2b9a100000000001000100246c219a080000010100010100366c129a000000010110010100466c0499f80000010a01010100566bf799f00000010601010100566bea99e80000000101010100566bdd99e00000100101010100666bd199d800000c0101010100666bc599d00000040101010100666bb999c80001010101010100786ba899c00000000000020000366b9999b80001000000000000376b8799b00000000006000000456b7c99a80000000005000000456b7199a00000000003000000466b6399980000000002000000466b5599900000000501000000566b4899880000000201000000556b3e99800001010101000000776b3099780000000b00000000566b2399700000000500000000556b1999680000000400000000556b0f99600000000300000000556b0599580000020100000000666af999500001010100000000776aeb994800000900000000006 |||
  (0x3010000046f469dc00000000003000003146f411db80000000000000003146f3b9db00000000000030002136f379da80000000002010002146f321da00000000000020001136f2e1d980000000000000c01246f291d900000000001000201246f241d880000000001040201346f1f9d800000000001020201346f1b1d780000000002020201456f159d700000000100000101256f0f1d680000000000000101256f089d600000000000000101246f039d580000011402010101566efd1d500000011002010101566ef69d480000010c02010101566ef01d400000010a02010101566ee99d380000010802010101566ee31d300000010602010101566edc9d280000010402010101566ed61d200000000002020000146ed09d180000000100000000156ec99d100000000000010600236ec61d080000000000000400256ebf9d000000000000000400236ebc1cf80000000000060400346eb79cf00000000001000300246eb29ce80000000000060300346eae1ce00000000007000200246ea91cd80000010100000200266ea11cd00000000000040200346e9c9cc80000000000030200336e999cc00000000202020200566e931cb80000000201010100256e8c9cb00000000301000100256e861ca80000010100000100266e7e1ca00000010000000100266e761c9800000000000a0100346e719c900000000000080100346e6d1c880000000001060100346e689c800000000000060100346e641c780000000001040100346e5f9c700000030100020100366e581c680000000100020100356e521c600000000003020100466e4b1c580000010000010100366e439c50000001010a010100466e3c9c480000010108010100466e359c400000010104010100466e2e9c380000010001010100466e279c300001000001010100476e1f1c280000011001010100566e189c200000010c01010100566e121c180000010801010100566e0b9c100000010401010100566e051c080000060101010100666dff1c000000000001010000246dfa1bf80000000003000000246df51bf00000030101000000266ded1be80000010101000000266de51be00000010100000000266ddd1bd80001000000000000276dd39bd00000000000060000346dcf1bc80000000000050000356dc91bc00000000000030000356dc31bb80000000100020000356dbd1bb00001010100010000376db41ba80000000100010000356dae1ba00000010000010000366da69b980000000000010000366d9f1b900000000004010000466d981b880303010003010 <<< 7504)) <<< 15012))

private def groups : ℕ :=
  (0xd068341a0d06030180c06030180c06030180c06030180c06030180c0582c160b0582c160b0582c160b0582c160b0582c160b0582c140a05028140a05028140a05028140a05028140a05028140a0482412090482412090482412090482412090482412090482410080402010080402010080402010080402010080402010080402010070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07038180c06030180c06030180c06030180c06030180c06030180c06030180c06030180a05028140a05028140a05028140a05028140a05028140a05028140a05028140a050281008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040200c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603018080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 |||
  (0x1208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190c84422090480401f8fc7c3e1e8f4783c1d8ec743a1c8e470381b8dc6c361a8d46834198cc6432188c46030178bc5c2e170b45a2d160b0582b158ac542a150a45229140a050271389c4c26130944a251209048231188c44221108442211008040200f87c3e1f0f0783c1e0f0743a1d0e874381c0e070381c0d86c361b0d86c341a0d068341a0d06432190c86432190c06030180c06030170b85c2e170b85c2e160b0582c160b0582c150a8542a150a8542a140a05028140a05028130984c26130984c261309048241209048241209048221108844221108844221108844201008040201008040201008040200f0783c1e0f0783c1e0f0783c1e0f078381c0e070381c0e070381c0e070381c0e070341a0d068341a0d068341a0d068341a <<< 4292))

private def stream : ℕ :=
  (((((0xa339413173a527b13763a221393743a6733134e3ac213741b3a3394170c3a52b20a973a52b213973a52b20a623a675213103a67330c103a13191d483e138e1d153e190f5e093ebc3769736c38817d116c6e7d11346c373d34086c381134366c373808326c373b341a6c37382b1a6c0e112b046c3d3932046c647c0b046c3b110b046c558803082755a3030827a30318082755038b082703188b0827031808a42755c60802275579080227b9180802277918080227af18080227af184f022703184f02270318021a27952d20b400d72d20b700952d20b700f92d206800d72d206800952d206800d72d2f6800f92d683000dfb4030600df68030600df7203020095df060200dfb4030500a774405846224a6209464a176209464aa61009464ab61009464a17610946190f5e09668a0f1509666e374773016e37478101c438731f01d129810e01386f81110138737d1101373820340137383034016e6f113401bc7d113401d10e3408016ec4812c01373b810601d1810e06016e372b0601815d360601373b344f01d10e344f0137382b4f0138113412016ed1290b0138698f0b0138478f0b01d1200e0b01d12f0e0b01d1300e0b0182e00e0b01d138080b01d1382c0b018f0e120b01373d341a01d10e341a013738321a01d1380b1a010e7c2b04010e7c3204010e113204013da23204018f0e0b04013b7c0b04013d7c0b04013d110b0401d1730e05016ed10b05019ab2940a079a670a7b0733c20a7b079ab29413079a677b13073375134e073322134e073313174e07520a171b075213171b0722ca801607ca80171607228093160780179316078017ae16079c67ea0c0775ca4a0c07ca4a170c07754a930c074a17930c07c24a4e0c07c2574e0c07a7574e0c07754aae0c0733221b0c0733171b0c079a139997079a0aa697079a0a996207753f0c62073f170c6207330a221007522213100733220c1007c24a0c100733170c1007e817164007753f0c40073fa6625807f4994e09073fa64e0907e8761b0907dab61b0907e8b61b090775f4970907f417970907db1797090775f4620907753f620907f4176209073f17620907f499100907db991009073f99100907f4a6100907dba61009073fa6100907e8761009073fb6100907dab6100907e8b610090775f4400907753f400907f417400907e81740090775f4610907753f61090722da61090722e8610907f4176109073f17610907da17610907e817610907 |||
  (0x46471392b043b71392b046486392b043b86392b043d86392b049b3da27e045a3d397e043b392b7e043d392b7e04f6aba23204bdaba23204dc71a23204bd86a23204dcab393204bdab393204bd71393204a1713932046471393204a1863932046486393204a1a27e320464397e3204f6717c0b04f6ab110b04bd11860b04bd7c7e0b04647c7e0b0464117e0b0452b27b13503313994e503313991b50c2ca740c50a7ca740c5033221397503fa66245502a190c5e842a19455e840a191d158413191d15840a190f1584191d161584190f0c15842a8a4515846e3773ba056e3781ba05952d6853056e37735105bc378151056e3773b105952d684905d72db44405f92db74405d72db74405952db74405f92d684405d72d684405bc376373419b0e7c04415a0e7c04415a0e1104415a3da204410e112b04413d392b04410e1132044164a23204413b393204413d39320441a17c0b044164110b04413b110b04413d110b0441558803083c55a303083c880318083c03188b083c557908a43caf1808a43c55c608023c55bf08023c559808023c55b908023cb91808023c791808023c03182c023caf184f023c03184f023c0318a41a3caf18021a3cf9b869b42895b8476828f9b8b47228f9b8b77228d7b8b772287768af182877b7031828952d682c28957718a4282d0336a42895b86f0228df82030228d77718022820031802282f0318022830031802282daf3602282d031202282d0302042842cd138e2e2a8a0c4c2e190f4c452e2a4d0c5e2e4d0f45152ea7801610d92a190c5e83191d1615832a8a0c1583190f0c158380171b167f228016107f801716107f42cd138e2342cd8a0c2342f70c48233fa6c062099e190fbe092a8a4c2e09191d4c2e09190f4c2e094d0f152e09db994ed9092a195e83092a8a15830980171b7f092280107f092a8e4323092a8e4c2309c18a4c23094b2a48230933757b135433b2134e54754a4e0c5475574e0c548017161054754a0c10544a174e4554754a4e09544a174e0954754a100954f1420a4b1ef1420a4d1e42cd0a8e1e13191d431e191d43161e0a4b1d151e4b131d151e4b1d16151e4d0f16151e191d43091e2a8a4c091e191d4c091e4b1d15091e4d1d15091e0a191d488913191d488913191d5e89138e1d1589190f5e098952b21397aa190f0c5e788a0f0c1578190f5e09788a1d1509788e0f1509788a0f150978339475133a520a7b993a527b13993a33eb0a173 <<< 7124)) |||
  ((0x8085598cf8b0855b9c88b08b9cf188b08b9c8188b0879c8188b08f10a191d920a8e0f4392d7b0e3b7065579a30870558d0308705588030870a3af1808708d031808708803180870a30318087055798b087079188b0870af188b087003188b704f5a0e1186123b715a3912715a3d39125a3d8639120e11862b126471392b123b71392b12713d392b123b86392b123d86392b129c6794c70c9c67ebc70c8e0f43920c178c1b6b0c52e40a7697330a22c797337513c797332213c797330a17c797330a22c762e40a227410330a99c71022746b0c10178c6b0c103720810eba372f810eba38737211ba2d63b403532db7720353372f730e513720810e51384781115137381f34516e47113451cd13191d5f139e191d5fad0a8e5f48ad138e5f4852e40a9940bfcf1808a498cf1808a479180870a40318704fa43b7139123264863912323b863912323d863912323720810eb138697311b138737211b1bc691134b12d69b403492db7720349647111120b3b7111120b641186120b3b1186120b3d1186120bbc372fba0b6e3720510bd11f0e510bbc372fb10b6e3730b10b2a19d40c5e55c6cf080255c6c8080255bfc80802bfcf180802bfc818080298c818080255c608700255bf08700255980870029818087002b91808700203182c7002af18704f02d72d725302952d725302f92d694902f92d724902d72d7249022d6f034902191d16d4152a8ad40c15190fd40c15305d34510dca8076166a9c67940c6acd190f0c85428e0c4885428a0c4885428e0c5e85f70f0c158577680318ff95771802ff2d033602ff38637311f8bc631134f8952d470244f92d7202442d6f030244653606024488cf03181a37d00e341aafc8188b1a3738d00b1a98cf18021a90ab0e110490710e1104d30e7c8604a190cba204d364cba2049064cba204bdcb9ba204d3cb3ba2049064aba204a19baba204649baba204d33baba204903baba204649b71a204903b71a204dccb5aa204bdab5aa204a1715aa204d3cb3da204d3ab3da204d3713da20490713da204645a86a204903d86a2049b3d86a204a1cb9b3904cb9b3b3904649bab3904903bab39049b3bab39049b3b713904a1cb5a3904cb3b5a3904a1ab5a39043bab5a390464715a39049bab3d390490713d39049b713d39043b5a8639049b3d8639045a3d86390438d0393404f6cba22b04dcaba22b04bdaba22b04a186a22b04a1cb392b04cb3b392b04a1ab392b04a171392b |||
  (0x125a526d9125a51619125a50ca4d4c896af0f15890f97b13aa6af2a5e786af0f157838c33eb3a53c52993a53a52993a0f90a7b3a0f97b133a384228c3a5228c1b3a86c52973a86a52973a3fb191d3e1f5191d3e6ad1d153e58c38116c8a811346c11efb312711ecc312711e8d312711e8d352711e8835272ab6305272a96305272a972052727d771400afafb3100afacc3100afa8d31003a1471f0023d471f00155471f00ac2e103005032065008c51465005a51465005a31465005a11465001ed2f6500ef3140800ef11408008f31408008f114080027f14080027f292c001552006005a56506005a36506003a336060027f064f00774e10200ab20302000ba2902000ba1402000ba5b0200a4e0602000ba060200a4c020d000ba020d0077603f8004b802f800ecf14040033b1404003a7630500f0b6905003a769050027d1f05001552f05001553005003a77205005f80205000ba020500af802240054b67ea461f65299460f90a7b460f97b13460f9ea1646392529746805e30e01377d60e0158a381101272815d011ea695d011ea725d01374373401ea338340130d1f34018a6113401aea14080178814080178614080130d732c0128c20060128682060111f90060122c36060120e360601503e30b011edd60b01e43300b01129290b01129140b01f250e0b0112b060b01129060b016d9350b01eeb0b0d01ee70b0d016f70b0d011290b0d0178a061a01788061a01786061a014dc2f05013002f050128c2f050120863050120869050118463050118469050130030050128c3005016201205011290b0501afd9b240161d322401e3b0b2401e370b24016d90b24013929a94073929ceb073929aeb073f83322073f852220754bea17073848017071c17b76071c7d5b60719f174e0738c331b071ad7b16071b1d50c075650a9707565139707318db97075589a62075650a62076aedb620738c3f62073183f62076aa52100719f75100752280100719f17100757d6740075650a4007565134007318db40073183f400738ce840071c1b2400738c3f61073183f610738cda61071b5d509071b3d509075167a090752b2ebe40a6733e40a7b9c67940ac79c67eb0ac752b20a7bc79c679413c752b27b13c73313994ec73313764ec7e40a22741b558d79cf08558879cf0855b9cfa30855cccfaf08558dcfaf0855cccf03085579a3c808558d03c80879cfa3180888cfaf18088dcf0318088d03c818088803c81 <<< 7124)) <<< 14248)) |||
  (((0xc480fc0a5f480fc135f481913322400855222402042d03a40c1ac14320c17131320c114d0320c1ac06320c1d006320c17135320c18635321ea5d06b12957714496e9147d496e7147d491772d034925b0612493af351249069601058209e00e0b409145d0b0fc0a5f5e2042daf021d42d0302c3a9553022f72d49022544b1d1508a4b1d150842a8e151651d9215d0bc1d4156af2ad4156ad1dbb156ab1dbb15521f5912568bf51c25521f51c258d5e52c0d26f30530d15387490d38cea576a55c331b6a195761b6a1f5f7f0850fc165e8524f1d15850370612492f7b868ff17795b8ff2957714447a32d0344619351244b212d024461b31e604619e635043b6741b50093190fbe24f0f15be0ca4d15be02f754a4e02f22804e02f4a174e02f80171b02f22801002f80171019a9e19840932a4d8405942198424f2a4c846afc115846af2a158419af7158419ad815841654215843a363e5052a8d0300511eb7d605ac0630305773d66505618e10805153e6360577263020544d701a053aeb11a05618f81a05217e50824180e14f240c17e32242ef44042402b5c215602b5ce75636d9126c91459126c94ef1c26c936d1c26c91451c26c90511c26c9c279125c94f39125c926d9125c97f51c25c94f31c25c926d1c25c91611c25c950237384180437344111ecc313c11e8d353c3c963053c30a0604ce2160604ce42e6905ce22c6905ce2160405ce7a395b8282f7b8b728b21b86828177d7b82827b471f28773df032823d1408283e731082830b3108282ab3606282a936062830b0835288052d02283772d0228225fc052821708242824ffe2a2e24f2a9e2e2132a8a2e147191d2e7e9190f2e213190f2e147190f2e093d82a2e089190f2e16542432e059424b2e6afc14c2e2136d582e2911d152e3b70f152e2350f152e0ca19152e0c819152e0c619152e1bf7b76d96ae3f62d91bfb240d919a9e19836af2a158319af7158319ad8158338c571b7f1c176407f1bf76407f2214b2a231f54bf0232212a4d231f52a4d233fb0a6d233c32a43233c32a4c2354c8a4c2354c4d5e235594215230f94ec0090fcfe2e091ad407f094fd7a23092937a230924d7a23093184a1054691535f541f54bf01e19a4b9e1e147191d1e089191d1e19af7431e7eb6d591e7e96d591e6afc14c1e6af2a4c1e2136d581e2911d151e2351d151e0ca19151eddb9209de6b12309de36d9126a51459126a50519126a57f59125a54f39 |||
  (0x90989077098907509891f20caa08e0caa22313780759f7807316780770c78075097807309781f20a3a1f2133a6b4f53a08a0c3a08c093a87d0a3e4430a3e2230a3e223163e073163e0770c3e875533e073093e6c9de3e26777272a98227321142722d30273e70827301042744d20002a7200027b20008e563003a782002a72f0027b2f008e769008e569003a369003a347005931f0044f1f0027b30003a372001272900127140032d080015508004512c003a12c0023d2c001552c003c9360012706002a335003a14f0023d4f001554f0006177000611f001270d00153d20032d1a0023d1a001551a002a904005a9050012705002a32400181240008e0c4608c0c462230a6622313662977a662517a6607316660770c6607309666c9de663aa820122c470120e690120e470120882012042f0180087011e687011de14011d420011d42f0118482012a030011d4300122c720120e720165a080128c080128c2c0179006013ae06011de060128c4f011e6120105c6f0135c0d011de0d0128c1a012ee05011de05015679407567eb072680a072300a072100a072301307210130764ef50764cf5072301607210160718c16072100c071e20c071b797071b597071b762071b562071b362071b540071b340071b140071af40071b561071b361071b1610724ac907434090721009071e2090718c090724ca50724aa5070027f09254f1ad4b22dbc377326495b0b74c295b068264d7b0681919c67eb442f1ad8e254adcd8e26738811129af1ad8a314f1ad193eff59126383f591263eff51c26383f51c263eff5a826383f5a826844e4228c1f3ca178c0c1cb315a2676e11340c1cb312b0c1ab312b31857d5c008d33942208d33eb221f3178cae19133761b4410a601bd08e48c1b08d67331b08d0a601b08d13601b55833c71b08552761b3e731e50832de55b08155e55b08099817d2c2214d1d923fb4b0f923f822746b3fb4b0fb56ad0f43b56ab0f43b511ee3b7065a4ac5d065a4d05d061eae15d0636aa36506246658b060c1d02b060c1712b3530be508354f05d067e11efb317006975574e847c119d40932a4dd40fcf10abb51d4b1dbb3854b1dbb81f4b0fbb51d4b0fbb8251d43bbcc50f43bb8250f43bb6e7e5061261be6351205d38731105dbc113405c29fc471f34a1797059191db524f2ad44c8250fbb4c3b674c01043960591027411345109838115126b5c21560975ce7560842a194808c6d0c4808a6d <<< 7124)) |||
  ((0x94f0c6c51ea95c52f66f032f51f18093139308220820ef22438430a1b8410a1b3fb131b3e7cf0830bc8083b64b161f7d5163b64d161f51b1635a292c2a8d02c88d0a925710a9231d0a9229d0a921bb0a921bb139216d139288d0ab55710ab51bb0ab51bb13b516d13b516b13b54de20063a58206b0be635217087061b35702aad04f2a8d04f30a711224fc20c6af750c24fa70c6ad220c1f7ea0c3b64d0c559760c6ae8a0c559b60c093ca0c093930c093ae0c3fb1b0c1f51b0c1bb920c1bbb50cc2f1759c2b17593b7175905d20e605b7b133950a973951397165c3970590a7b05999b31f516101f50c107eb59107e9591021359104ba82ba36069ba1d41fba20e06ba05c47ba05c72ba2a5295362d77532a17d53873bb5329e77514ba8251360725105c47510f2265611613a038f0a5f31b0a5f17d0a5f0670a5f067135fb98515f3f80a483950a4039513403950c4009b143236063b11802fb11d41fb105c69b1361204935f20492057d491d57d49153694944b06492a50649623354905d204905d3049059d54569153452352258d0b99586afa6583b7175829117580891b588479758213105814710588d1c50b3950c611766f020f55c253f11b2552710258645e25153700d51a136a07cbb6a852516a1f56d850670a85b98518503772530374749b1c68ff05c63f836120443c7634444b14442a5144418169442057d4437b4f4405d204405d2f44037474430bcf1a6e8ac1a2a8d01a217c81a2a5ff1a4fecb04678ab043e671043a0ac0423cd00430a86042167e04060fc0429fff0431b0abe11758be191138422de30544de60522cb10520eb105cf75fc922c6341618054142f2f3c181053c26e7dce2a008ce2042cce1d42cce27812ce27a04ce3a382283bd1f2837b1f2827b08288a5362827b4f2820512281d51228225f8282a10428bcf53fd08d132e0e1582e1b397d91ad40d93150a831910c8302b96830e0137f4410a233c10a232550a233bf96230936d2308d0a230fc432308d162308d0c2302f5923517c9235187a093be7a0937e7a0921a7a0921cc009116c009059d5091165009230d90908d230901a0a6b5367a545347a543bf961e069591e0fc4c1e08d451e069581e02f581ec5e51de11356deba809decf75fa5cf55fa511225a56b46aa56b26aa56b650a568e7fa52507fa551523a53bf09a51f109a529654a50150a5f01513850158509015be0907316890770c8907345891f3588907 |||
  (0xbf04c832a4d4c836d0c4c83d82a15839c67947f9c67eb7f22ea577f7b22807f8076ae7fb2801b7fca60167f9360167f60ae167f3fa6627fe876407f3fa6617fda76617fdab6617f2a9e4d23cd0a6d23cd136d23f72a4323f7f04323428e4323428a43239e6d1623f72a4c23428e4c23428a4c23424b4823424d4823424b5e232a195e232a8a1523191d1523190f152360c0100960106a0960105009fe6d2e099e6d2e09967a23094ad517548076935433991b54ca601654ca600c5493600c5460ae0c5433229754db9962543fa662543fb662543fa661544bf09e1efec14d1efe2a4d1e2a9e4d1ef09e4d1ed82a431ef7f0431ed8f0431e428a431e9e6d161ed82a4c1e424b5e1e190f151efe6d091e9e6d091e5c2156de1c2625a5a82625a5fe190f894d0f43894b0f4c89d80f158952b294aa67527baa22744eaa75741baa22741baa527697aa227410aa177410aa529940aafe190f789e190f784b0f43784d1d4c784d0f4c78d82a5e78d80f157852b2eb3a67337b3a22741b3af585de3a9e191d3e4b1d433e4d1d433e4b0f433ead8a5e3ef71d153ed81d153e3738816c6e37346c905d066c5d0bd26cfc064f2714650227655b02276506022765a40d2765020d27305105276502052720b465002fb46500fb316500cc3165008d3165008831650020b765002fb76500206865002f6865008d65350088653500a365350065a4d200a3652400658b240052b2944622741b4617741b46228c1b46227410464b1d43664b0f43664d0f43664d1d4c664b0f4c664d0f4c66f71d15663738730147735d0147815d0173725d01bc3734019b5d06015d2b0601145d32015d5b32015d0632015d2b0d015d320d015a5d05015d2b05015d320501527b22073322ea079ceb99077b3fa607ea3fa6073fd5a607337b17079a9476077be87607eae87607eadab60733b21b0752b21b0722571b0722801b0757171b079c676207b23f620733b21007224a1007225710074a1710079c6740079a674007b2e840079c676107b23f6107e97a090753cf10a393b20a2f5b86f2f6f9693bcfc4726efc4723b294753d0a7bd090a22d070a22d050a226ab0a223c30a22216fc146ad22136ab22131f6f10a3a22fd027a47d03af63d617669b41742082167b2135590a996ab0a173c30a173a382e53bd1fe537b1fe51748230277bc726ac0a8e6aa0a8edb30a763c763e6275143d51d0a9312cd11fdb30ab6291cac337468a95a50ea <<< 7124)) <<< 14248)) <<< 28492)) |||
  ((((0x507318dbd509073183fd509071c7a61b09071c1761b09071bf761b09071c7b61b090706c75f4090706cf41709071c7176209071d1a61009071c7a61009071c1761009071c7b61009071c1224009071c717400907cc83f610907cc63f6109071c1226109071c71761090738e11134d69d038be603188bca1774c017938cc033eb22c70a60c71b1360c71bf70f4392cd4b0fb54b9e0fb573e15d06cf658b06d35d067e905d067efe2a19d4f04d43d46d4316d4cd191dbb4b0f43bbe5e1354f604ec00c4a17c0977557c0624a17c0624bf0d44cf04dd44c6d16d44c6dd40c4c4a99c010c28cc010a78cc01060c00c1060c70c10381134ba67331ba0191d435f191d4c5f190f9248191db548190fb548ad8ebb48ad8abb484a17c040d6af9da4e6af18a4cf6506a4381134b1735d06b1815d06b1ab315d0b71315d0b315d860bac5d060bd05d060b715d350b5d86350b5d357e0b205dba0b2f5dba0b305dba0b205d510b2f5d510b8f0eb10b2f5db10b305db10b191d925e191db55e79d69d0279e61802c865060265067002031853026965530203184902476549028a1d92158e0f92158a0f92158e1db5154b1d5f154b0f5f156570a40de5e108d23394226a2293746a2274ae6a67331b6a80761b6ac2741b6a601b166a6733106a8076106a6016106a2280406a8017406a190f4385191d4c856d0c488542f75e854d1d15854b0f15852d6803ff952d02ff2f5d0bf80318a444af180244476502443394225033eb225022ca7450179374504aa64e502274ae501774ae5080761b5013601b50601b1650604e0c50754a62504a1762504aa610504a761050807610504ab61050c2741050a774105060161050600c1050754a40504a17405080174050d82a9ebe190f4cbe4d0f15befec11984fe2a19842a9e19844bf043846d4316844bf04c842a4d4c84f04d4c846d164c846d0c4c84d82a1584cf658b05c8658b05815dba05686553056865490565700205686544055d7e0b24e5e11a24a82625c9d35d0641905d0641905d05419b5d05415d0b24416506023c65a40d3c65020d3c2f51053c6502053ce60604cee60d04ce0d4404cee61205cee60405ce2d68af282db403282db70328e1354f28f92d0228d72d022808d2f828e1351a28e1082428f81a2428ca600cfdfec14d2efe2a4d2e2a9e4d2ed82a4c2e4a174ed980171bd9754a10d9228010d94a1710d9571710d9fec11983fe2a19832a9e19834bf043834 |||
  (0x4e853d7e0b04f110e7e0b045a3b003ff048cfb002ff043b617b374503b6ca740c503b693740c507eb190f59be773d72dd605773952dd605ac12db7d605ac12d68d6054e3a1875a41e89bd0b0441e89640b0441f110e0b04414e08879083c4e08803083c4e0798b083cbf20308023c4e298881a3c65e88031a3c65e98021a3c177952d1f28c3a68300328c3a95300228ac668030d285a5b00304288d1b002042851d13191d2e6ad4213482e6ab4213482e24f2a0c5e2e825131d152e841420a8e233fb42138e23817961c26233ef961c2623383961c262381796a826233fb428a0c236ab420c48236ad420c5e236ab420c5e23cbd961c252368b961c2523521961c25230842a8e4309318ca4a0c543184a930c543183f0c62546ae3f624554cc5f1420a1e825f1420a1e86d42cd0a1e16542cd0a1e843420a8e1e841420a8e1e843420a8a1e81b0a191d1e51d0a191d1edb3420a431e1f74bf0161e1f7f04d161e393f043161edb3420a4c1ed05420a481e6ab420a481ecc10a1d151e53d0a191d78392527b133a558520a103a1f7191d163e86d0a1d153e3931d16153e3743763736c4e364875a6c4e0887908274e08803082765e88031a2765e98a41a2765ebf021a2765e98021a278052d20b7008052d2068003772d2f6800a8ccc030800a8c8d030800a8c880308004a488030800a8ca30308004a4a3030800a8c038b08004a4038b0800a8ea3af2c00a8e798b2c00a8eb92ca4002d4296f0200a8cc60802004a4c6080200a8c980802004a4980802004a4b90802004a479080200a8a03080200a86030802000be030802000be032c02000be034f02004a698881a0060288031a005a503181a008d118021a000be03021a00cb4268c10463b6740c1046374376973011eabc3769014e33b875a013743773720130d731f720130d811f7201274817d11010986e7d11014e364872b014e33b872b0127411343601774370e06015995a0e12014e13d2b12015990e2b12014e13b12320132f291f0b01f1d870e0b015b1870e0b01ac237060b0159964120b015993b120b015993d120b016fd0e120b015af0e120b01e895a0e0401e893d0b0401f150e0b04016fd0e0b04015af0e0b040112f0e0b04014b8370e050132f1f0b05015589a0a7b0753c9a0a990757f67ea16071c1761b160738c9c940c0757d67ea0c073b64a4e0c0754b171b0c071c1761610073b64a0c10071bf1716400768be91c2507521e91c2 <<< 7124)) |||
  ((0xb31b33940a2243d9aeb0a9953c52e40a9953a52e40a9931b520a7b991f652e40a991919c940a991919a94139931b33940a172093863738f8023720e10e31e3873e11179d20e39d03209bc638f3431ebce1113408d52b27b135589c940ac71f6330a17c7085527b22130859a94139931b67330a1b17d67330a1b441330a991b4ea55c6cc084ea55ccb90836a558db9084ea55c688084ea55bf880836a559888084ea55fb790836a55fb790836a55cc790824655b98808246558d79085a23738ac085a03738ac084ea55c6a30836a55bfa3082465598a30824655ccaf08bf2a303c8084eac68d180836a8d79180836a98a318084eafbaf180836accaf180836afb031808246cc0318088ce37ac34088cc37ac340836a55c68b0824655bf8b0824698188b082042d68032c6abcd0a0f9253d0a4b0f923910a4b0f9286d0a0f439253f0a0f4392db3f1ad0ab54b9952de3067772de3b7067772de368064e0887908704e08d03087086df1ad0abb4e1906471124e1bd715a124e1d3713d124e1d33d861258e38ac39128b2ac393412274d039341209838d0391257d6794c70c395191d920c1f74b0f920c3930f43920c6abcd0fb50c4e77557d5594394ad5175905d3738811f05d6e47731105d6e47811105d6e371f3431b52b20a9739252e40a97441330a22971919a67139708d332213970859a67139739252e40a62441330a226208d330a99101ed2d6303532722d6803532723873115158c38112c5137d135c21561ef5c210c563fb13191d5f06780171640204770318a436ac61808a4246bf1808a44e1dc8612321ed2d6303492722d680349318574ec04508e4d0f4c450694ad51758202191d165eb1920e39d021d4b86f030220477af18021d477031802bf279c8080236afa180802246fa180802246c6180802272952d5302052952d7202272952d49023772d634902ac1df6349022028a1d1615db30a1d9215db30a1db51586d0a1dbb153b6ca74166a57d67940c6a1c17616406a55942cd0c8539542f70c8554e8a165e85393420c5e856ad0f0c15856ab0f0c1585377b86368ffc7e956830ff5a5b00312ff8d1b01202ff804372f0bf82f7b84768441771f031844272d72d02442f71f1802442468d03181abf5bd90cb04bf5a190cb04bf5dccb9b04bf5d364ab04bf5f6cb5a044f0ab0e11044f0cb3ba2044f0cb3da2044f0ab3da204274ac39340409838ac3904c32cb7c0b04c32ab7c0b04e89bd7e0b |||
  (0xb837f1f30f94e098470fc2e091f519a4b1e6b3296f5de29724cf5de24f0930f7854b38c943a8440f90a3a3f80f90a3a8752a0773e1f719af73e39319a9e3e8c511e14275a111e14275a511e062758c27411018a80981101eb13740b01868581670755853c9a0755853a9a0756553c0a0756553a0a075581f69a075651f60a075651f6130754b38c1b07868569160754b38c1007f93820f9382fd7382fc20a4bc20a4dd73830fc14e6f6cca9dc8da9bd88a96eb4a9bcb7a9a1a3a9bfd3c59890c5b99bc5d773c5795ac520b4342fb4344dc34e64a98bafc52b13934317b343cd0a1b0a9e1b139e1bc24b16a74b16f72216d82216c24d16a74d16ca4316934316ae4316e40abb200612e67e12d8750cf7220cc24d0ca74d0cf7170cfe4e0c9e4e0ccd1b0c75b34ccd0a104bc3109e1610fe0c10cd0c109e0c1082ac5382d0530a7b487b1648ea0c48d50c48f10a403ba9a4c50332e530b12c70b129fc49fc144982d049fc0649d81745fe62580a7b5ef10a613da902a7b3152082d2fc08ff367e44e1701a200604301205fc5305fc4905e57e24365341364941124941124441e60441e1083c4fb13c6953ce7253ce4749ce7249ce7005ce0d3cceac1428318628fc2c28357e28fc4f2820b1282fb128650228fc1a28244128604efd601bfd6010fd595ffd5885fd1384fd0c84fdc7162ec00c2e6d4c2e0aa02e13a02e0a6a2e0c502e6d1583601b7f0a847f13847f0a837f13837f16837f0c837f0ac7236d4323c70c236d4c230aa02313a023166a230c6a230a502358d923d87509f71709d81709b28e09f57a099e4e09fe10099e10097b48096a2e09502e09837f09a02309601b5416d4546010545f58540a84541684540c84540c83548309540ac71e6d431ec00c1ec70c1e6d4c1e0aa01e13a01e16a01e0ca01e166a1e16501e0c501ec0091ea0091e6a091e50091e0a6b89136b89166b896b0c89c058890a85aa1385aa0cbeaa45beaa8509aabe09aa0a6b78136b78166b786b0c78c058785850780a5f3a135f3a165f3a0c5f3a5f453a0a853a0c853a0abe3a16be3a0cbe3a5f093ae40a3ee4163e0a6b3e166b3e6b0c3ea0583e596a3e6b093e12496c44046cd2286ce108274fba272c512708f827b11a27fc2000fc2f00fc30006040461385460cbe4645be465f0946850946e40a660a6b66136b666b0c66586a665950665850666b09665d340112530153040149040123e207254f1add80a55852e40a7 <<< 7124)) <<< 14248)) |||
  (((0xbf5c214ee26b5c218165195ce77e44e55ce74ee4e55ce74ee3db5ce736c26b5ce738e0fcf10a31a0fcf10a53c0f9e40a53a0f9e40a1f60f9e40a885190ad197e73da91267e53da91268193be91267e726a91267e526a91264ef26a91264ef3da1c268173be1c2636d26a1c2681b38e4b1d53d442191d84138e191d84331a191d39129a191d81f254191d81e31b227451c17d2274cc5442cd0f825442cd0f8434424b0f8414424b0f3f8223228c36c0975c211440975c211440975ce736d09691264ef0961c2636d0961c261450961c262020934d0f1970e1174e3fb08aad8e51d08a191d86d3144243db3254ad4353f1904243cc138e1d43d074420f43d054420f433c30842a43db0441331b86c43f521b86a43d521bdb23c1331b392315331b392191521bcc431b741b82417d741b6aa2238c1b6184b731084ff2a23108679180310850311ee30679221708064273ae08353e718008358732a077bb23c12706124e70f94e5927405d811109805d6e1124f2020f4c3f10f226101970e175103b61f38c100f908d0c10cbc3bf21567f426b21564f226b2156cbc519e756c264e5e7567f44e5e7567f43dbe7564e526ce7563db26ce7564f226be7564f2097215626c097e7561090975c5685229f7da01f519af75fdb3442ad4886d38ead4853f31aad48cc5314424882531442486ab254ad482540fc0a480fc08a0a482f7177b849ac2503030bdb329aad5e825190425e6ad08aad5e8057740e024b83770e02db3314ad15db5190ad1586d4421d15d0538e1d15d0731a1d1553f29a1d15cc52541d158252541d1582508a1d15c293da9125c273da9125cbf3be9125c2926a9125c2726a91257f526a91257f53da1c25cbd3be1c254f326a1c25c2709691257f509691254f30969125c270961c257f50961c254f30961c2526d0961c251801554f0d7a32f7b844b21177b844af130a31046194b606045003c706044fe2a3060467818106043e615306042a315435042161530d0431802f3f401bf02fb2401f519a19842a8225d0053a3180630527b225e5051ed11ed6054b82095d0530a2a336052161813605619426120530a18112054b80c1ba054b80c1b1054b80c1f80561b4b604053e6181040530a153040515412704058d4153872467d1804f2414402b5c2126c02b215616105191c94b82f338417762f3344186854d22fd54b38ceafd86854d17fdd4c54d1bfdd4c54d10fd7eb0fc592e1f519a198329821 |||
  (0x2750720005052000379200026f20004eb310026f300027d2c004ed2400073666a29d66541bb665421d596629d09661bb096616b0966a248201282820126247011dc14011dc5b0141c06014a80d012060d0120605011dc05013b20a0722e0a073b2130722e13071fc0a071fc13077ae16071fc16073b20c0722e0c0708a58077fec90708d23073b209072fa090722e09071fc0907308a5070000a7a000137a0009f7a000167a0000c7a000097af21f1ae87e84db3db0d73d70d07d04cf9cf6cf7cf4cf7cf2cebce6ce9ce6c1dc1a94393a943938e9a8cf8d18cee9a8cd86d86a8678648438407ed7ea77f77ca6a757753750a6474f6b76b46b76b26b56b2d0b6aed086ab6ad6aa82768cf7f5bc7075ba5a55a28c45a1e885996ed59858157e57d57a57d578db255955b55854b54686c53f53d53a52752482452368b52081e51d80a51351551250d50a6784ff7f54f27e54ee6614e06154beaca4bb6054a4a304a35be47791c47543f43c4e74385a740c8473fc3fb3f85253f051b3ec6793e66ac3c36aa3c34403c1ed73a48eb3a488239586c39353c39151c3853bc37b3773744ef36c36135e33d33a45332c40d32c325322d3c31b38e31b6af31843e31543c3153e730ac1c3034082afe7f2ac5972ac3c92aa2ab2a844d2a652d29838729650d29450b2946152884bf2884a22852a727a2a727827b2782772743bd26e37b26e4f326c3db26a6292664ba2634402553c025568e25129725029324c24d24a3a023d29923862122c29a2233fa2213f82213ed21c3e721630b21626420f42f20e22d20e8a520453920253c1f73fa1f53171f237e1f137f1ee1f11ee2a01d52051d41d11ce1cf1cc1c71c41c11be29c1bb1b71b41b51b21b31b01b11ae1a71a41a71a21a51a21a51a01a31a043e1913141913aa18531a17d6681793021791ba16b16d16a23c15532d15436d144f53132f1b12cf1912c6f7128e8912011f11c3ed11621d116bf50dc0c90c69bb0b25db0b25cd0aa5bf09e3db09626b0961f308e08d08a31408519008516907607907607707431a06717c067a6406374e06359306036005d35e05d26705c20301a6ab38ef1addb338eadcdd0831b52eb6ad31af1ad5583159ceb6ab31442cd53d314424b880441332253c43f522253a43d52228823c1332253c315332237420f37733151f6332220f1eabc371f619152226ad19042cd53d38ead8e39131aad8e81f314428e3fb254ad8e51d190428e8163 <<< 7124)) |||
  ((0x188b1a000603ec021a0035bf18021a000d03ec021a000503ec0802000503ec4f02000503ec021a002403188b2c002403182ca4002479182c020024af182c0200068f0e2b3601366e113406015b3d11123201063b8f360b0106e00e360b0106e00e120b010d8f0e2b36010d3d112b36010d3b112b12010d873d1132010d3b113632010d82dd0e0b010d87e00e0b0106a1d37c040106bd907c040106a1907c04010690647c040106dc9b7c040106bd9b7c040106a19b7c040106649b7c040106f65a7c040106d36411040106f6112b04015b3b1132040114e00e0b04015be00e0b040106e00e0b0401055a8f0e3601053b5a113601058f0e2b36010564112b3601053b112b360105645a111201053b5a1112010564112b1201058f0e363201056411363201053b11363201053d1136320105e00e120b0105649b11040105903b11040105a15a11040105645a11040105bd112b040105a1112b04010564112b040105dc1132040105e00e0b040169bc8f3405012f529df5590ab23950a7b86d0a223930a221f8471f174471f1650a2216513223930a171670a171671317174721f76f31e661131e6c33310e4e40a7a3da0a7a26a0a7a4ae14030960a7a096137a0860a7a086137a0869f7a1275be5082471f53d0a1b39316223931617086167a869161b1f7161b1f82c6f1742c6f0822c6f44716923ff16922540a6b08a0a6b44916b532206d12f506df77406b4774066861006e112c06e0120068faa406035a5062b5a3062b61135e642935e62ec4f066af0ca73970cea3950cea0860c7a6d10c924490c9208e0c6b08c0c6b6d10cb54490cb50590a1b0590c4e86916101f71610e27537d073165f3c830b12a947494dd124905945107f1310b358140276206024fa561552b251035a0d3012c0de0aa20d036060d033d00d02308f56a4b606f84b73144427354420bd2440e158be02f585f3d5588477605f92f505df4c0052f35a053042805e145105e612c05e04e00511120058f60605034ae05034a405390dc05113d0050235805028cc247994324ee3ad244436069ce06004ce0670a23230d9234f409d836e099e1650975165091726a097a096097a086097a059094e059091b0590910073098507309be2fc09d908d09836a5f5de52df5de84ea550015092e07589501bb458921d588916d098916b098908eaa9211609aa51ac07811758781bb097816d097816b0978116453a29d163e29d093e16b093ead977 |||
  (0xbee24030802000dc24032c02000ec323714080134906200e0b016ed350e120b016fd0d0e2b1201f5b0d870e0b015b90d870e0b01e8906a1d30401e8906dc900401e8906bd900401e8906f69b04014f006647c04017035b0e0b04015b75b0e0b0401133060e0b0401f110d0e2b0401e850d3d320401f110d0e320401f110d3b0b0401f4f0d0e0b04014a5d23d3204016edd20e0b0401599d20e0b040159905dc123201349052f0e0b0134905300e0b01703050e120b015b7050e120b01a91243b2b36014e324870e3201605243d1232014e324873d0b01e9124870e0b0159b24870e0b01661243b120b0131c6fbcf9d0831facccf9d0831c6fb9dc80831bffb9dc80831c6cc9dc80831fa8d9dc80835bf8d9dc80831fb989d087031bfcc9d087031c68d9d087031fa889d087035bf8d9d087035988d9d087035bf889d0870063bac392b1206ac3d392b120d3b875a117e0d6487112b7e362d0306024435bf8dcf9d1a06f6d37c860406f6d311860406f6d37c7e0406f6907c7e0406f690117e0431cb0e7c0b0431ab0e7c0b0431cb0e110b0435710e110b0405dc715a1112053873728fba05d7df63024405bdd311860405dc9011860405dc5a11860405dc11862b0405a1d3117e0405bd90117e0405dc9b117e0405dc5a117e0405dc112b7e04240e117e0b040d3b87112b410d873d112b410d3b8711324106dcd37c044106f6907c044106bd907c044106bdd311044106a1d311044106dc9011044106f69b11044106f65a11044105645a11364105a19011044105906411044105bd9b11044105dc5a11044105bd5a11044105dc112b0441358db99d083c3598889d083c35bfa39d083c0d875a8f0e6c0d873d112b6c0d3b112b366c0d3b8711326c06bdd37c046c06dc907c046c06f69b7c046cd20e110b046c05645a11366c05906411046c05a19b11046c05bd5a11046c358db99d08273598889d082735b9889d0827358d799d08273598a39d082735bf9d8b082700d7df2f02f83155fb9808003155facc0800315598cc08003155fa8d08003155c68d08003155bf8d08003155988d08003155fa8808003155c68808003155faa308003155c6a308003155fa8b080035988818080035b988180800358d7918080035887918080035b9a3180800358daf18080035bf188b08003598188b08001403ec0802005b03ec0802002903ec2c02000603ec0802000603ec4f02000d03ec0802000d03ec2c02003598 <<< 7124)) <<< 14248)) <<< 28492)) <<< 56984)) |||
  (((((0x24c001f2cf4001a03870012eba6001095320013ae8831fafbcf0824631fafb9d08e8831c6fbc808e8831faccc808e8831c6fb0870e8831bffb0870e8831c6cc0870e8831fa8d08704e135710e2b124a535713d12324e135710e12324e1353b71120b66135713d120b4e135713d120b59935710e120b599350e86120b4a40603c80802a8c0603087002a8e0d79a3c82ca8e0da3032c70a8e0daf8b2c70a8e0d792c70a4a8e0db92c7002c3206d3717c047f006f6ab1104c3206d3ab11047f0063bab11047f006dc7111044f006f67111047f006a1711104c3206d37111047f006bd7c86044f006f67c8604c3206907c8604c320690118604c32069b1186044f006dc7c7e04c3206907c7e044f006bd117e047f006a1117e04c32069b117e04c32065a117e04e850d3b5a7e04e850d9b3d7e04e850d642b7e04e850da17e3204f4b0d0e7e0b0477305df63d60360205cf03a41ae862479a3c808e8624b9c88b084e3249b870e7ee8624798b08704f006bd7c04414f006a17c04417f006647c0441c32069b7c0441c32065a7c04414f006a11104417f00664110441c32065a110441c3206112b0441e850d64320441f4b0d0e0b04414e324875a0e414e324870e2b414e32464870b414e3243b870b41e8831fafb083ce8831fb98083ce8831facc083ce8831bfcc083c59831c6cc083ce8831c68d083ce8831fa88083ca8e0d038b2c3ca8e0daf2ca43ca8e0db92c023ca8e0d792c023c6ea35bf8d1a3c6020d03021a3c6020503021a3ce8624a303083ce86247908a43ce8624b908023c0be05300302282d869f9020528e8906f690046c4f006a17c046cc32065a7c046cf110d5a0e046ce850d3d2b046ce850d3b32046cf4b0d0e0b046c4a5d23d2b046c4a5d23b32046c4e324870e2b6c4e3243b870b6c59831bfcc0827e883198cc0827e8831bf8d0827e8831fbb90827e8831fa880827e8831c6880827e8831faa308276025baf08a4274a40603080227a8e0d038b2c27a8e0d032ca427a8e0daf2c02276ea35988d1a276ea35bf881a270be5b03021a276020d03021a276020503021a27e8624038b0827e86247908022780500df20e1025e05b0308a4005e05baf0802009ec060308020049006030802009ea0d030802009e60d030802009ee0d032c020065e3598881a005e00d03021a002d005630302002d005720302005e00503021a004920503021a00bf224038b0800bf224b9080200bf2247908020 |||
  (0x106247290105c36060105c12060130d200b0130d2f0b0130d300b0132f2c0b0132f4f0b012080d87011840d87012080d360130d1a320132f1a0b0105c0414012085b04014b40604014280604014260604013ac0604012e20d04012080d04012e20536013ac0512014b40504013ac0504012e2050401062630501062690501062720501ea62487015650a7b07565137b0719f75b30756916ea071af161b071ad161b075670cea071b10c4e071af1610071ad1610071b50c10071b10c10074fd237a071b5094e071b3094e071b3091b071b1091b071b50910071b30910071b10910071af09100786d6ac0a53d3f80a5593920a7504a320750285204bd26620289266203772f66342f262632a927a6f2a92786fac9a3082ac9a2e827424bb82ac94a2824bb4a28275635f82acb284824bb284826226132f62042b2f3772253836128847cbd6732268e21bf2acb20e20ac920e204bb20e2026320e208d527a148d327814451278144f51fe224df2a8d03a31d6636d11ba0a4491ba0a4471ba0a1ed176631ed176472a827b1f2952781f50a27b7d29f2147d6d31e67d29f1e67d6d116c1344916c1344716c13374277727eb4e86d3b6147b38cf5a4c5b1231e031ea09b692251ed3438f08a0a31b08a0a0e0085138163e24336f1fe1b8d5408084ff36a08e1c3210844b320084512ae086d225b082a525a08679246083a12280823d1d608d4c55b1639338c162531ee164aa2e32c1bb076161bb0740a45127a0627f23c0608e0671308c0670ab08619122a91d61227a18112a31062202850622020f06282263062062780612c2a70601227b060123b624f0c3181650c1bb0760c16b0760ccf9534596b22975926f05c29d7153053d6f530537db389537d9389537d738953bcd1175327305d53d1acf551ce369851ce1698518ad0524729f0527d0f30515c3f1051101610f45629824aa05301efa03881eea079631e0238937f853891ef8520e037823780377d29e037082040372c1d40374f6233ae1a29e25b1a4512281a3a11d61a2a00371a4502af042a425b046e72280427b060043bf251be3a32a80511302b56145114c9cf921a2e64c2987f24c21a7f6a564d2324d1f12325124c0921c1f3093181650916d0740923002f091f301a5807901a0907701a0984f6b6de36d114a5145114a5114051a508e015096b221a3a2011e7272a7225006a52976652d29766299297664c231e0163852c0764e21a0764c21a07 <<< 7124)) |||
  ((0xc260757f55eea160757f55cea160757f558ea16076ac57d940c0757d38c940c0768c520e8400768b5161c25075215161c2507880f15789c54b4254633517e94e155844cd842cd397eb6acf7377bc8056e374f9372f9372d76acd838cd887ce4442e43b7c22a4fc8a077246cb2ad823b7a7291a72aeac8244b24f22503731fe0a21bf51ed73503811eab41e8b41e8b7228d01caf41c8f41c8db1c6db1c63f1c2da1c0e81bee81a1c11a12a19f2a19a4a1948020bd63fa9e4077d167a624f174f35c26d5c181e553e8e3928e1657630be6217e621393e899de86111207c167b6165b62987a10f1c0fd6d0f860c3003bf5180dca20d11d0cf0f0ca740c8740c88c0c68c939ef15e9f3c0c7254c7213ae147ae51c430931b07c13077920759229a6b2226b075b5073b508206439d405b6209310214511e651052ba36d561455608ca008aa0390481f64805940052b105b61059610820d08c6a07e1a08c501f3be069840820526bc9097c9181281532821d2e1172e0698302f831907f0847f15e0909409084541171e097a502ba52038901b8901b780157817c3a25d0022b000156666a01368013060130401178072de296f032024dc30f33508b01432220c4064b735087006722b3740671bc37406716601b3221211062f61203060670c601b2024cb30f31b0a601017d0a60100671660100670c60102a5471f49204022da9172296f0217636060217612060244f0d30532065b08f80ecaf18440eba4184442935701a176041402213586dbe02f4e57c34b6057e042f26311052de6303052de6903052f52f18052f53018051726302051726902052ae2408f80f2261cc90f5251cc93a305633c20b242c3c69f535ffd1f5236dd91f70c6d230590a6d23059136d2353d0a6d1e3910a6d1e0fc0c481e0fc09481e0f22691a50f52591a589345533e69f536a3e38959de3e32f080b6c4b606046c3ac0d046c42605046cea824876c4b73108274273508273ad354f278d30d2c273ad240827187242c2720b244f275a9471f00127471f00907140800903140800c75310800c7331080050131080027f0620003a706360059120060044f20060030b354f000612006002d4470200f290d2c009030d2c009010d2c003cb0d2c00679351a003e7351a002e6040200f3d05630027f052f0027f0530003e724080030b240800501242c004ff242c00217241a000f04b0f660f04d0f6630d4f2b01208061201184061201062296f |||
  (0x71404291f0cd450166bbe0aa08405111805e3b105d6b1121f0524980e24880b0a7ac9137ac9167ac90c7ac913a0837f5f8309228e09178e09758a09178a096b5f091b4809104809105e09d46a097ac909a0830a7aa5137aa59f7aa5167aa50c7aa5097aa5502e89e2fd89aa92be092eaa9f1eaa091eaa6a2e78e254786a1e780a2e3a0a233a16233a09233a5f543a131e3a161e3a0c1e3a451e3a091e3a3e6ba0a02e3e58543ea01e3e6a1e3e14ac2735ab0024cb00248600d24100452e46092e460923460c1e46451e46091e46666ba06a2e666a1e665584419a940a5583c19a940a80222d37382039231b520a7b31b1f652b20a31e18738738f68c3f096571c68c3f096801c5243be9e1c2679d2162003188432540a191dc7a22d37203431e187bc8f3437431ee1113484308a0a191d55831b330a1b3e33bf5c211b3e321b5c211b3e51f15c211b4ea4e098cc084e036a988d085a32ae0318085a52280318085a322803180886d81f0a0fb58436ab0a0fb58416ab0a0fb5cc553d0a0fb582553d0a0fb586d51d0a0fb51f719a1916d4db353dad0abb5a325ab00312274098ac391254b38c946b0c6ad3fb0fb50c4393b69374594e7318574e5955843d9a0a97441392330a1055831b330a107742f3bc06baac22f37306ba50331e2d03534b931edf035367321b2221566751f1222156cb821b211956cb61f121195650331e2d03494b931edf03497ea4394a17457eb4e8190f457e94e6190f45c2e4e74a1045c2c4394a1045776209372f0bb192162018028cf2281808028cf25ab0120280531e2d490277731edf49028101f15c2115db30d00a921539319a16d415ea31ea38510dea337434510dcb50895c0f855593fb420c856ab395420c855a4037d10e088d0037d1080b2f71772d1f4465e246988d1a65e24698881abf54f064cb048c5320b003045a125ab003048b040938390458e2af383904e2e4093934048b22af393404e9b320b002048cd25ab002048162965c2150cbc29621565039319a1615844b82f3bcba057762f373ba053771edb8632851f5121c25d91f719a19168339319a1615832130e0191d092130e0190f0936e069754a0936e0695717093b70e01d15093b70e00f1509db381f420a1e6ab53d420a1edb351dad0a1e69153053a0de8055032d20002d817747030030d1ea1f72012740988711017742e5200601eb11ea380d014b82e52f05015163ef1c26075163831c26075123811 <<< 7124)) <<< 14248)) |||
  (((0xa3399103a0a5299103abc3763a96c3da939126c03c518082702a91808272fb403180020b703180020680318002f6803180030b703180020f918020020d718020020951802002ff91802002fd71802002f95180200093fa66246093fa6614620c4730e012fc4730e0120c4810e013811a936013411c536014fc43b810120bcc40b012f6ec40b0147bc8f0b01476e8f0b013da939040132c5390401139a941707139c674e07139a674e071333c24e07139c671b07139a671b070c9c9417070c9c671b070cc23f62070a9c671007139a6710070c9c6710070975dbd50709753fd50709dbd51707093fd5170731b0a9c67eb2040377c51808e199e170f36ab9c518080670a9c67940670a9c67eb0670a9a67eb5590c0f43923930ccd0fb55590c1d43b54e75917938c4e7594a179731b0a33226231b0a3317624e7594a176243959c274104e759c28c1037434b41151253165c21564e7594a1740069581774ae06958a7741011eb42fd60b3351f0e510b4e7594a17612040277a91831e06e36502a1c820353025590c425e853930c0f158524679c5181a0f0ca740c507eb59c119847e9592a1984c2d59c11584c2b592a15840be050302447eb59c14d2e7e9592a4d2ec2d59c14c2e6affe2a612e6af9e2a612e213582a19833b7582a158305913428e233930c4248236ab0a0f15230e009190f4c0e0094d0f156af092a5e2e36e094a17544f4094a10547eb59c14d1ec2d59c14c1ec2b592a4c1e86d0a42481e213582a4d1e3b7582a4c1e21358190f89c2d590f1589c2b590f1589089e2190f89235e20f15890cae2191589c2d590f1578c2b590f1578c2d590f153ec2b590f153e38c6a57103e1bf6a76403e2d869b40300503200318002cc82950200805201802003772f180200a160d030200c2d590f1566c2b590f1566052016ec4815022fc40e014e35a87c5012253437c501c7a20c40b018042fc40b01ac2828f0b013352c6e0b01ef50d300b01f630d0e0b014b8053738016afa63f4e071c116ca76071c1167693071c11676ae0757d0c94220757d0c9417075580a9a10073b60c3f40071c74575d50736e09db990736e093fa6074f4093f620729372d0af17b14d1b030147d0a228e13228e0acd93145d6536771406557c06551135c60e1277140cd8a70a6b5f136b5f166b5f0c6b5f131b48161b480c4e481610480c10489e104035cc0b0c4e5e0de3b1d2790ed28b0b471fd22c6fd2136b850c6b85047 |||
  (0x9d0205683003184405f930180244059530180244052d033606023c2d030612023c952d2f680528952d68300528df69030205282d03061202272d1403020427df0336060200df0306120200df140302040073147d8f0e0114817d8f0e016e37813606013b113436060138112b360601373b2b064f0137143d083201bc296f8f0b016e296f8f0b012947e00e0b01d1143d080b01388f36060b01d13b064f0b01373b2b061a01373d2b061a01d10e2b061a01d10e06321a01d13b060b1a01d13d060b1a016ec4733005016ec48130050169e00e0b05018443950a3f83950aabb67831abd4fe31abb3e631ab93e631ab730a3176f21631e4f2147de0116c1312911c140c30ba146d961c5be748d508e74451086e63a1086e823d0855b38c1644707416bf5a8c06aba67906eab500068d7500065004530650040d06ab83e70650032d06ab630b063e623d0676e217065001550676f3e63561130a354b72163567915435501154352ab23c126ac55b0c6aa55b0c3fa3970c3f83970c55b38c0c22308e0c4490740c4470740cc2f31859bd321d5369b1ee536981ef5194392a0d9439220d27f2780df5f12c0df5712c0d1801270d5f80c30d94309e0d6e84511a6e923c0467840d0561030b0540d30a054b62170530a1550512911c05a8e9f52495694324e9512c24e8d12c2430802fc944907409b6a00109fadcfabdc6bdc6a1bfa1fbd3fb90cc90bf649864b2d8cc9b8d9b983bb93bcbcfabcf20698d5a885a57f07b9eea9efed5224d47302f72b93d793d768a21a8abc871c8882ba32b71708670135916591b4ca3328b3253b1e1490c58405e14d206d25f6ac08553f849f8e1442c044f045f508550c0bed205292414240624863c7e3cffcefd2316e20ce245e22354fd1ebb3aaa3e7e2741273e46aa6679cfc518086471a9391238d0a9391234d0c539120c3394176b1333c2c7970a6733e4100c67336b102f370e34ba69d7b8b45372f9b8b45372d7b8b75334bcb411513287c5397e69f9b8b449452a4dd4482f3738510b06e3031802a1aba9390438aca9390464a986390405388f34ba3ba93904412bc5390441d7b02fc53c03c5181a3c02a9181a3c022da9362813428e482efed82a612e9ed82a612e09190f5ebe09d82a5e2e1333c27b540c754aae540acd191d1e154b1d1b1e154d1d1b1e25f3190f1ee2190f15780a52b27b3a139c67943a133394c23a1352b27b3a0c9c67943a0c9c67eb3a135217973a0 <<< 7124)) |||
  ((0x20b01a55242b01a51243201b01240b015670a1b07565131b071af16ca071ad16ca071af1693071ad1693071af16ae07569161b071b50cca071b10cca071b50c93071b10c93071b50cae075670a10075650a10075651310075691610075670c100729c42d1f4bf0c3d44d2ac3d443f0b3d4169e6dd40cca60c04c2ab3d43811a9513411c55135bfc50b1693606a03c5184402a9184416ca60500c9360500de3874119c30f2e136d482e0c6d5e2e15b30f2e136d48230c6d4823096d482e096d5e2eaec38c5419c31d1e0a6d481e136d481e0c6d481e0c6d5e1e15b31d1e096d5e1e4bc30f8943b30f890a601baa13601baa4bc31d7822b38c3a13604e3a1bc38c3a0a601b3a13601b3a0c601b3a242cf80017b374460c604e460c601b4610c374460c6010460960104643b30f660dd636015bd6040106e3040106d604010de3040105d6360105d6120105d604011757b3071057c3075249622571c263f09657171c26865e9c11c1926409d1140e080b82696571c1b2568c96571c1b2568c96571c1025d4be9c11c1525d49e9c11c1525272681f031844272951f1802442f33bd02b061a2f3d03d2b061a2f33bd006321a2f3ac3d06321a2f3d03d06321a409140e113404409143d39340440938143932044093814110b042af3814110b04ac12fd6180205273680318440527395180244055a5b00306123c5a3b00306123c8d1b00612023c8cfb00612023c3f7961c264523828f7961c25236a9961c4525235a5b0030612278d1b0061202278cfb0061202278c5b0140304275a3b0140304275a1b014030427e9bb0140204278cfb0140204275a52d030612005a32d030612002d082030602000be20030602008d12d061202008cf2d061202000be3003020d008c52d140304005a52d140304005a32d14030400e9b2d140204000be2f0302050033529811f0e01349140e080b01349290e2c0b013490e064f0b01f31300e0b0d013490e060b1a01335731f0e05013356e1f0b0501863e97b1c2607d47e9b21c250720e3b79d030620e3689d0306ac0e113406123bac39340612ac3d3934061238ac392b061237ac140e083237ac143d080bd1ac140e080b38ac1106120bd720e39d06029520e39d0602b71f7203184437ac0e2b061a37d00e2b061a37ac0e06321a373bac060b1a37ac3d060b1ad1ac0e060b1aac140e1134042f68d69d03056e373034ba0537382f8151056ec4811f51056e698fb10b05952fd6 |||
  (0x24870e0b01db3843254ad0adb3841254ad0a86d53d254ad0a7742f322d38204f93841ef5c2168c526293571c828524293571c8283f0293571c82652424d571c68c52424d571c8263f024d571c68c3f024d801cd498671cae9a8d478671cae9a8d4b8651cae9a8d498651cae9a83841ef0f2f3216753e5250211d7f94f9388210f6754f9386210f7f93e5386210f6734f9296210f6753e5296210f7f93e3296210f6734f9250210f6733e5250210f6753e3250210fcb6812537218ccb8810537218ccb4812535218ccb6810535218ccb880e535218ccb4810533218ccb680e533218ccb480e531218cac22f322d203480e1ef0895c213812930841c2627522809918087f95221ef2156cb42351ef215636e19f069a6584f419f069625851f2930841c2558e40927439048b240909839048d15a5340ff044b83742f3ba054b83742f3510580550331eb82886854b38c164652829322571c2652629357171c2652424d57171c263f024d80171c268651cae98aa826867516c11c1926863512c11c19264f93865c21190f3e52965c21190f3e32505c21190f810537175c218c3e32395c211b0c7742f338200651ac22f32034065167323922210c56cb823921190c56cb6537218c1056cb85352119565fcb65332119565f3e52395c211b4567523922215645cb6239211956457f9386210f5615673250210f56158125355c215f158105335c215f1582a293571c1b25828293571c1b25828293571c102582624d571c102568c24d801c1025d4b1cae9a85e25d491cae9a85e25d4b516c11c1525d47512c11c15253e53865c211b6a3e32965c211b6a6753862221566a6732962221566a3e32965c211b504b82f3382f5105861512ea1c26d95123f51c2616d95261f5961c26235241f5961c26233f724d1c2645238cf5a3b00612008cf8c5b0140400e9b5a3b01404002250be030205007742e9bc2006018655167b1c26075163f71c260c07d49516b21c25076a95161c45250717d0a93609075be508409471f490599f6d8442724e5082e324e52c4b40d04ce3ac0d04ce4b73508284b524082820b242c280ba5b02273a7471f003cb0620002952006000b22902000b21402005da5b02000b25b02009ba0602000b20602009be0da4009b80d02005da0d02000b20d0200909052f003cb052f0090d051f0040f051f003cb0530005da0502000b2050200e3224a3001295b3201ee10d5a011290d9b01ee10d2b0161dd <<< 7124)) <<< 14248)) <<< 28492)) |||
  ((((0x36b230c6b2309db2a093f2a09801d094a0f09570f09800fe261150a6b1e136b1e0c6b1e9f83aae2d97816843a0a833a16833a09833a09d446098346e23e07e26607db33fb31aad7db3892a0777d93892a0777d73892a0773742651ea3769e69129f7d4f33da36d913da36d26d9136d26d26a914f33da145914f326a1459126d26a145914f23db36c2136c26c26b214f226b1442126c26b1442136d26a1611c3da26d1451c26a1611451c26c26b144e781f6ab4420fcc581f38e0f82581f38e0fcc551d38e0f82551d31a0f81f6ad29a0f8253fb29a0f2741e70981126c14409721161145096912351160890f5223840678c3891ef07cbb4f326a0519126d26a0511c4f30960519126d096051911610960511ccdb38b007bb57d0a425460a9a12c29dd49c140354b0a1d54b0a0f5e45b03a3e06205f2062012c06dd12006e0a00060357d0cad57d0c42356140272206028d30de34e20d8f12c0ddda8e0d119fe0d035e40d033cc0d02904d2f80779f8412c05dd5e4050349c05033cc0502356050294324ed074e2d91da140123e5b011da5b0149606014980d014940d0123e0d0123e05011da0501db30a223950a1b55b161755b0c2255b0c175590c171b10c6d0ca0c4a05b9f930599fae3970a103950c107eb59407e9594019f450f3b758b636f5862a820d3007316231c7092a197091d19f090f29d095f089e262073161e02fe2894e759780e158784470978069583e02f583e43845466340a076300a074d00a07b44130763413074d01307b409f076309f076300c074d00c07f110da19b04419f60d79a32c3c9f60db98b2c3c9f20d034fa43c9f20daf4f023c4920d03021a3cf0e24798b083c5e05b030802279f20d034f02274920d03021a27f1224b9a308275ce5b03080200986060308020048806030802009900da3032c009840d030802009800d030802009900db92c02009880d032c02005ce0d03021a0048a0d03021a002c405630302002c405720302005ce0503021a0048a0503021a00e862479a30800e8224a3030800e8224038b0800e8224b9080200e82247908020035106200e0b015af0d3b2b12017030d0e2b12015bd0d870e0b017075b0e0b04015bb5b0e0b0401f77060e0b0401137060e0b0401f110d645a0401f4b0d640b0401f4b0d3b0b0401f730d0e0b0401f6f0d0e0b0401605d23b0b0401661d20e0b04014e1d20e0b0401351052f0e0b0135105300e0b015bb050e120b01bfd |||
  (0x34f02004760503021a0095e0daf4fa43c95e0daf4f02275c25b0308020047e5b03080200934060308020047c06030802009320d0308020092e0d0308020093e0d032c02009360d032c02009420d034f02005c20d03021a0047e0d03021a002b405630302002b405720302005c20503021a0047e0503021a007070d3b2b12015bb0d3b2b12016e5721589f25e5b1385b4da0876a0660c066584f3b4451e0451e1584200d2600de99ff6561a2fe1a424054220515c0915a090c9c67946b05e00e34b1092a8a5e2e09190f5e2e098a1d152e098a0f152e138e1d151e139a6797aa13527b173a04b803020009754a4e4620c40e34014fc43b2b0120c4380b012fc4380b011ac43d32010a9c679307139a991b070a9a9910070922e8100709e81710079900d792c70029900d792c023c2bc29470302005c65b030802004825b030802009500603080200480060308020094e0d0308020094a0d0308020095a0d032c02009520d032c02005c60d03021a004820d03021a002bc05630302002bc05720302005c60503021a004820503021a0046506200e0b015b70d3b2b12015e3d20e32040146505300e0b01a9524870e0b015580a9cebe44e6454d0f4c3351aac0e0b2d872030228a1c0d680328345080e0b6c2c8296f02002c08203020045d291f0b013452c0e0b013354f3b0b013454f0e0b013351a0e32013351a3d0b013451a0e0b0145d051f0b01c2e45f4d507c2e45dbd507c2c45dbd507c2c453fd5074f4093fd5071c709171b071c109171b071c109171007654902147d650244147d801b7f177657107f227657107f177622807f10402a4d1e4c5e191d431e3e4b1d151e3e190f432e66735d01147d815d01147dda620722763f620775b63fa6074e62e840072276e840071776a74a074e403fa6074e40a74a0710403fa6071040e876071040da610717b63fa6074e613fb6074e61053003ec02285b03ec021a271403ed0802005b03ed0802002903ed2c02000603ed0802000603ed4f02000d03ed0802000d03ed2c02000603ed021a000d03ed021a000503ed0802000503ed4f02000503ed021a005b3d8f12320106dd0e360b0106dd0e120b010d3b875a8f010d875a3d8f010d3b8f2b12010d87dd0e0b0114dd0e0b04015bdd0e0b040106dd0e0b04010ddd0e0b040105dd0e120b0105dd0e0b04010c3f2a0ca78a0c4a1d0c4a0f0c570f0af11016ca4816934816ae480cca480c93480cae480a6b231 <<< 7124)) |||
  ((0x2000603ef0802000603ef4f02000d03ef0802000d03ef2c02000603ef021a000d03ef021a000503ef0802000503ef4f02000503ef021a005b3ddd1232010d3bdd2b12012f52d0290c30b2146f761c5b61c1295b6bf252532fd08c58f8312c0df7b12c0d5e10dcd22f52d005a909932498c94324ea820b248d220b24c0112c24bf912c241bb116090a9aad0a9c420a9a42139a420a331d0a521d13331d13521d0a330f0a520f0c9c420c331d0c330f0a6b840a6b830c6b83e29207053003ed02285b03ed021a271403ee0802005b03ee0802002903ee2c02000603ee0802000603ee4f02000d03ee0802000d03ee2c02000603ee021a000d03ee021a000503ee0802000503ee4f02000503ee021a005b3de01232010d3be02b12010da19be0040132f11c08142e60c336063353224f0633d23c120633b23c120627d2780d3049a20b0d4f32531204147eb0fc59be44d3ae051a2f52d863052ab22c69052a922c69058445650a075653f80a075673fa0c075673f80c070f20015621f675be5089115be50873d2408280b25b02270aa2902000aa1402005cc5b02000aa5b02009700602000aa0602009780d02009740d020096e0d02005cc0d02000aa0d0200911052f005cc0502000aa0502002776e147d09b73296f09b81296f03749147d03744147d3a300296f155007714155001f0526401296f22c01296f20e01296f65a01771428c01771428c01291f22c01147d20e01147d28c011f051f123f20782c52a1cf2577fb38a21f30f4e706c594a173771ed63b8494e60ca45194c4e60ca454d154e80c8454d154e80c6454d153953930c42856ad3950c42230e00ca09194c0e00c809194c0e00c609194cc2d01a590f1569f53053a0de4b82e92f0e01ac22e9200b017762e92f0b018635121ca8aa826cbc4f92964b210fcbc4f92504b210f68c52021b9680104f93883845c21a07f95223882156a0d471ca051e9a85ecb453123521568577731e2cc8202ff8d15a534006123cd4551238c1c25d968c3f03be571c7f52624d1f51c26238cf5a53400612278d15a33400612277f93e3299210f66ac27742d72006017764b82d72f050109e14030802004765b0308020009e29032c0200474060308020009e06034f020091a0d030802009160d0308020009e0d030802009260d032c020091e0d032c020009e0d032c020009e0603021a005be0d03021a004760d03021a0009e0d03021a0009e050308020009e05 |||
  (0xe5ffd51de2c8294702002d4360602002d4061202002d4140402002c8630502002c8690502000f0ae09744632f20060b0132f2f050b0132f30050b0152a1c26f2755752a1c26f2571738a5c21f3190f36afa319dc50882c1c25f2574e9a2820d0353022cc6905b403000be3005b70300ac22006c40b014b82f05c40e014b863058f0e012de061203172063602172061202172140402b3e5ffd51677097a2327f471f00efb0620008f9062000157062000062063601062061201062140401bea291f273147d07e771407e291f1f1f25f1f51b40203b5be08c543a79400013b000011f80001174000108200010503ee02449fc2db93aa9fc23f93aa9fc23faeaa9fa7f493469fa7db93469fa73f93469fc2f4ae469fa7f4ae469fc2dbae469fa7dbae469fc23fae469fa73fae46c4ec47c4fc46aaa795dbb6b675a4c1e6439fd1538660035b41a35bc20307d122978bd27259527218815fa8c4ea06fa0802a8c4ea06b90802a8c4ea06af0802a8c36a06030802c324f006717c04e894f006f67e046022460598021ae89c32069004417732cc63030528e894f006bd046c2cc17729470300e894f006a10401f4b8cc0d0b040168c52009e8100748e296f03354296f0249a0d4fb149a0d4ff873a0d046c411062000411052f00411053000429240800429242c00427242c001d8296f01062471f017380d04015670a93072cc82e303022d8720353022d8720349022d8720302440e009190f5e0e0098a1d150e0098a0f153b7582a4c3e9980d030200f450d300b01f870d0e0b01c2c45db4e07c2e45f41007c2e45db1007c2c45db1007a3175031f39f37727477f31f2663bd278225c5350f1ee8aa2661e739e2661e77eb4e60fc1611440f28d15a40ec2721ea09b14411309739f1e605d26c0f505114411302bc5337c0076e113451147db70318447714680318447714951802447714373881511f056e3734511f05952d68281f05df030200296f6e378101296fbcc47301291f6ec47301291fbcc48101291f6ec48101291f8f0e3401147d388f0b01296f6ec473011f052d029470302282d005690302282c406820302002d006033602002d006031202002d014030204002250503ec02002cc7203020500351140e080b01351290e2c0b01335200e060b01351060e4f0b01f690d300e0b01351060e0b1a013352f0e0b0501335300e0b0501053003ee02285b03ee021a271403ef0802005b03ef0802002903ef2c <<< 7124)) <<< 14248)) |||
  (((0x291f51277714a74b5466516051c11c19265ecbc2504b210f5615516161c18a1c15253f03be57171c267f8263be571c1b257f68c3be571c10257f81221ba75c218c546704f63e03b823618e14a01e13e9f13c9f43045362451fa091420914009141e212006dda8e0d8f94324ec1c1091d1c7090f1c1090f1bf090f4d1e27850012706044261530d0430a1270536611180244f3950fc0c1e7ec1b545077ea1b3450736e1b3090748e0612033540636023540612023541404022f50530ec1d80636011d80612011d8140401509471f492a90612496406a3e518337a3efd38b7a3efd8dd471f0027d471f0027d3005005115c215645393f043234b3932a43234d1f74bf023438223fa607618203fa607618223fb607618203fb6076130d8101291f1c1400722761c1400717761c176071b401c7a60710401c7760710401c1760710401c7b60710409460d0302001d19fa793461cf9fa793461d19fc2ae461d19fa7ae461cf9fc2ae461cf9fa7ae461c79fa7ae462082388f34badc057111a91272056e738f510224a9182c002f01c4d60e0b36066e8f0b01720573e00e01640511a9360136b80306022812b803060228062003ec02000d3003ec0200052f03ec02002947dd0e0b010563dd0e0b010569dd0e0b010634a2d6386c41503866775001a079c001a077c01f351a891f311689297bc43e297bc23ecbc4f938429921d4b8675161caa8d4b8675121caa8d4b8635121caa87fb5221ef0f5218d15a534025a128cf5a3340320048cf5a534025a047764b82f3209053931f70c0f924e80ca454d4c3b7213582a2e6af0e0091d153b7213582a1e5a2345080e015a0345080e017ec31845db077ea318453f072bc05690302282b406820302002bc06033602002bc06031202002bc14030204002250503ee0200f930d300e0b0146105731f0e01461056e1f0b012c405690302282bc06820302002c406033602002c406031202002c414030204002250503ed0200f8b0d300e0b0134d05731f0e0134d056e1f0b0127421511a923521cc30f52217db38c38417dc38c09821511c508921cb30f522067b38c0980ec1151297ccc503e27b1801f002cc69050302288cf1206b8a4002b882060302002d836060302002d812060302002d8041403020034d08140e0b0134d2c290e0b0134d4f060e0b0134d1a060e0b012235f5416d895016b89504e6c0891bb786a31d3ea029d3ea01bb3ea00e1be4629d66a029d666ab8 |||
  (0x19a20d680328089e22a1978235e22a1578486296f02002b805690302282c006360302002c006120302002c014040302002c005690302282cc06360302002cc06120302002cc14040302000c601b6b0a6d48849f6d5e83e26062d93f021bf3968017805062200e9d028c5228b014a9045a1228b014a9043851ef5c21190fbb56812239a75c218c0c54812535a75c218c5f54810239a75c218c455496dad5b6a826259622571c261025e9c11c19265e25e9c18a1c261525adb29e774ad180244f4165091160730936e059092ad296f35a291f2ad147d4c0051f0733e546752390f522213f02990f2f3e7cb62390f519213e52390f21b218102390f21521c7a8022e920e17fb4d819ae7f3c2d7eb4e859c1ac17732cc63498045022e92ff85113845c21f380d0841c26f22390f4564521cb30841c25f264029fa03e7d2f729df02281f2d86f030200293351f0e340129349290e0b011f349050e0b011f0c3f0f09e81d09db0f093f0f09da0fc2e7ec45f4d9235089e22a89c2b7e9592a78c2d7eb59c166c2c7ea45db077fb38a21560f15cbb0841c25f22651f0841c25f2268150841c26f2253810841c26f2252b805630302002b8057203020034d06200e0b0134d052f0e0b0134d05300e0b012c063050302002c0720503020034520060e0b013452f050e0b0134530050e0b0124d57171c26102531896daa826612582696daa861250968c96daa8612509810175c218cde465ffd6b5f7f6b85546baa922e6a7883666b547795681828147dbc731101147dbc811101147d6e8111011429e00e0b016f14e00e0b017d0a9c1d0a9a1d139c1d139a1d0a9c0f0a9a0f2c8063602002c8061202002c81404020045d06200b0145d052f0b0145d05300b0182896daa86125b62682696daa86125b62668c96daa86125b62652696dab6a826612552496dab6a82661253f096dab6a826612509e06200302004720603360200472060312020009e0d30030200472140302040009e052f0302002b405690302282b406033602002b406031202002b414030204002250503ef0200f970d300e0b010f2269657171c10386195c21c30f56386155c21b30f560f5259657171c1024d17801cb3262524d10801cc32625ce6c9131b750a312e326677f217750a3120b1ee5111fec465110081eecd9007d7b5f5449d7fa03e498df471f00333471f003332006003332f050033330050049ce296f49ce147d44ce296ffc287714fc28 <<< 7124)) |||
  ((0x1f1403ee0200772903ee02001f1403ec0200772903ec02001f6a996dab6a86125263f796dab6a82661258cf5a33361206ffe9b8c53360414ff3e52390f20ef210f663e50f20ef001211d1e9680d6803282bc05b403009620d030200f8f0d0e0b01e862ae247908022c0177294703007762092fc40b058cf3121206a428461051f0e510b2b80569b40300fe612a8a2e9e612a8a2e751c2625f257b31c264e25f257c309e053003022809e5b03021a270538dd34ba0503ed02449fa74a93aa9fa74aae460538e034ba0503ec02443606b803023c36066e8111011c2625f222574e1c2625f257174e053003ef02285b03ef021a27a82625f275f5da40a82625f275f5da61c53ce6c9150fc49ce6c911fec4d7fb5220072f52bc059f912c249430be24472290302006f09e140302007709e290302001f1403ed0200772903ed02001f2938dd0b016f31e805503b85331e805503b8495a334025aa9044860636020048606120200486140402000695817b3740695810c374345080ea90137d3845c21f31321b7fb17e7f3b321b7fbe710f3c3177df0300291f0be03020077140be030200291f3f0f348092a96fe5002a96f280046e063603020046e061203020046e140403020047a063603020047a061203020047a140403020046906200e0b01469052f0e0b0146905300e0b012b806360302002b806120302002b8140403020046106200e0b01461052f0e0b0146105300e0b01225b49da95367526c31d1ecb55cc30f669680d8203530234d051f0e510b2c00569b40300655382680215e2b30f899faec38caa5161ca0518aa8265e6753851f1210f56667fb0f5001210f152ec3206ab11a9040f226f3190f2e3f009f3e817073606b80302440530b703ec00057273dd0e012726e37811f5131edf03065302272952d681f44062003ef02000d3003ef0200052f03ef0200062003ee02000d3003ee0200052f03ee0200062003ed02000d3003ed0200052f03ed02001f723962a4d1c2625cc807e93fa8266225cc607e93fa82662252f52c4290c30aa142f52c405a9912c247a8457a6097a4094ce097f95222530f521cb42352530f5214f93842530f221c4b0f2384007f33a729006f27f1400774be7d01142887d0114a740074a3f3fa66207463fb66207463fa66107468675161ca1618aa85282932210841c266913892a01ef77bbd4b5161ca051a85e2751d6c518082350e0c31d090890e0b31d090980ec1136 |||
  (0xc53007c9138e2a06bf252776bf38917c5301a3ffc037ecf7dd35f1f24e9aa2f509e0530297b583e50459051f003331f050036e3fa6076238bd65007de3e7fb52251121563a723c061246e296f03020047a296f0302002b8296f030200461291f0e0b012c0296f03020034d291f0e0b012cc296f03020005d052e7b1fc4c50e37d0f5215f2291fc2e7ec43945f43d5583ef35471f001ee6bf53de411471f0027233e1fdd3891ef8932a0bb773cb471f001ed96b19af5a82625da38bc94007debbc0800738bdebbc4a37d50e38421f32a069f3891ef77bb2f50530ef2f50530ee41105001f2f50530ed3cb05001f3f02997fbf3e7c3530b8edea0513450ec1408320137d7fb5222156132f72c42902281f2c41772903001f2d01772903001f5126a71c25d9266750f50011d151e212b4290302006f2bc290302006f2c4290302006f2d0290302006f14dd0e0b017d44f278771427233e1fe0c4b7fb00731ac30f68c5202994d980b37f9522253161215680e2531170f20f0218c0aa5b0227c2e7ec45f4547ec1c7457507698deb51de3e7fb0f50010f0210f2e530b3ede51a01823450ec1404017764b82f3056301465209052f0e0bc4c37d50e31a21f3b30f46be76b374097af2233e53860015c21b30f0f20f0261c4ef2570ec36810611016732500f02156090f3a2930843f51c26dee9b2280ecb014044ea09e0603080209e0503024422509e050302002b405b403002b81772947030034b41f6edd517fb26c30f2e34b41f6ee05152029968ce7f34d101f17fb21f30f6634b41f6e8f511ef0015c21f3b30fbb25f3b30f2e0503ef0244208238dd34ba31e06dfe303022721f6e818f5124d0f52580171c100530b703ef000530b703ee000530b703ed000f2261cf275574e21b520e710f396801753f3f04c23962a1c26d47e91c25c1264307cb653321b3268c5639124d232a4d1c26251e7266e7001a1f31bb5301ef11707ccd938b17c0072f52b4292f52b4052a087917c7729f6981ef7d2f52cc05632f50be0530469291f0e0b01469051f0e0b01345291f0e0b013451f050e0b015202990f5e7001d930083e57d0a1d57d0a0f90d471f0040f471f00459062000459052f002a069f770c0f582d25752930846a71c25262930843f51c26252b41772903001f2f72b42902001f465290e0b011f465050e0b011f351290e0b011f351050e0b011f6a9e91c2507263f7e91c2607251403ef0200772903ef0200 <<< 7124)) <<< 14248)) <<< 28492)) <<< 56984)) <<< 113972))

private def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, s, w, x =>
    let k := if s = 0 then x % 4096 else (common >>> (12*(x % 256))) % 4096
    let tail := expand n (s-1) (w >>> 8) (x >>> (if s = 0 then 12 else 8))
    k + ((w % 256) <<< 16) + (tail <<< 24)

def code (i : ℕ) : ℕ :=
  let g := (groups >>> (9*(i/8))) % 512
  let h := (headers >>> (104*g)) % (2^104)
  let n := (h >>> 32) % 16
  let s := (h >>> 36) % 16
  let pos := (h >>> 13) % 524288 + (i - h % 8192)*(12*n-4*s)
  let x := (stream >>> pos) % (2^96)
  n + (expand n s (h >>> 40) x <<< 4)

def clause (tab : Table) (i : ℕ) : Clause := farkas tab (code i)

theorem clause_ok (v : ℕ → ℤ) (tab : Table) (i : ℕ) :
    sat (sem v tab) (clause tab i) := farkas_ok v tab _

end Linear.Small

namespace Linear

/-- Resolution on opposite literals. Toggling also works if a pivot was
    already missing, as only an extra literal can then be introduced. -/
def res (l : ℕ) (x y : Clause) : Clause :=
  (x ^^^ unitC l) ||| (y ^^^ unitC (dual l))

lemma sat_toggle {σ : ℕ → Prop} {x : Clause} {l : ℕ} (h : sat σ x) (hn : ¬ val σ l) :
    sat σ (x ^^^ unitC l) := by
  obtain ⟨i,hi,hv⟩ := h
  have hl : l ≠ i := fun e => hn (e.symm ▸ hv)
  exact ⟨i,by simp [Nat.testBit_xor,hi,unitC,Nat.shiftLeft_eq,hl],hv⟩

lemma sat_res {σ : ℕ → Prop} {x y : Clause} {l : ℕ} (hx : sat σ x) (hy : sat σ y) :
    sat σ (res l x y) := by
  rw [res,sat_or]
  by_cases h : val σ l
  · exact Or.inr (sat_toggle hy (by simpa [val_dual] using h))
  · exact Or.inl (sat_toggle hx h)

lemma no_zero (σ : ℕ → Prop) : ¬ sat σ 0 := by
  simp [sat]


def chunk (n x y : ℕ) := x ||| (y <<< n)

def readN (x width i : ℕ) : ℕ := (x >>> (width*i)) % (2^width)


/-- Find the low bit by residues. The orders of 2 modulo 47, 71, 83 are
    23, 35, 82. No property of this heuristic is used for soundness. -/
def pivot (a : ℕ) : ℕ :=
  let x := a ^^^ (a &&& (a-1))
  (25830 * readN 0x9000000000a11000700050000000e0b0012160000080000100604000d001500000f030c14000213010000 8 (x % 47) +
   49036 * readN 0x60000000b00180700000e000000160c14000019000800001f001b0f2200000005000a17000d0015130000001e1a21000409000012001d200300111c0210010000 8 (x % 71) +
   57155 * readN 0x292a1f2b4420312c1545412124323a2d0f160646274213220d250b33353b4f2e37104c173d071a4751281e4330144023390e0526120c0a344e364b3c19501d2f3f380411094d4a181c3e0308491b0248010000 8 (x % 83)) % 66010

def infer (x y : Clause) : Clause :=
  let mask := (2^20000-1)/3
  let ys := ((y &&& mask) <<< 1) ||| ((y >>> 1) &&& mask)
  res (pivot (x &&& ys)) x y

def omitKnown (cut c : Clause) : Clause := c ^^^ (c &&& cut)

lemma omit_ok {σ : ℕ → Prop} {cut c : Clause} (hn : ¬sat σ cut) (hc : sat σ c) :
    sat σ (omitKnown cut c) := by
  obtain ⟨i,hi,hv⟩ := hc
  have hm : cut.testBit i ≠ true := fun h => hn ⟨i,h,hv⟩
  exact ⟨i, by simp [omitKnown,Nat.testBit_xor,Nat.testBit_and,hi,Bool.eq_false_iff.mpr hm],hv⟩

def learn (c : Clause) : Clause :=
  let j := pivot c
  if c == unitC j then unitC (dual j) else 0

theorem learn_ok {σ : ℕ → Prop} {c : Clause} (hc : sat σ c) : ¬sat σ (learn c) := by
  unfold learn
  dsimp only
  split
  next h =>
    have hv := (sat_unit σ (pivot c)).mp ((beq_iff_eq.mp h) ▸ hc : sat σ (unitC (pivot c)))
    simpa only [sat_unit,val_dual,not_not] using hv
  · exact no_zero _


def chainC (get : ℕ → Clause) (width x : ℕ) : ℕ → Clause
  | 0 => get (x % (2^width))
  | n+1 => infer (chainC get width x n) (get (readN x width (n+1)))

theorem chain_ok {σ : ℕ → Prop} {get : ℕ → Clause} (h : ∀ i, sat σ (get i))
    (width x n : ℕ) : sat σ (chainC get width x n) := by
  induction n with
  | zero => exact h _
  | succ n ih => exact sat_res ih (h _)

/-- State of a resolution proof. All stored clauses are true and every
    literal whose bit is set in cut is false under the given valuation. -/
structure Bank where
  cut : Clause
  tape : ℕ
  size : ℕ
  get : ℕ → Clause
  last : Clause

def Bank.Valid (σ : ℕ → Prop) (b : Bank) : Prop :=
  ¬sat σ b.cut ∧ (∀ i, sat σ (b.get i)) ∧ sat σ b.last

def putC (b : Bank) (rest : ℕ) (u : Bool) (c : Clause) : Bank :=
  if u then ⟨b.cut ||| learn c,rest,b.size,b.get,c⟩
  else ⟨b.cut,rest,b.size+1,fun j => if j = b.size then c else b.get j,c⟩

theorem put_ok {σ : ℕ → Prop} {b : Bank} (h : b.Valid σ) (rest : ℕ) (u : Bool)
    {c : Clause} (hc : sat σ c) : (putC b rest u c).Valid σ := by
  unfold putC
  split
  · exact ⟨fun hv => ((sat_or _ _ _).mp hv).elim h.1 (learn_ok hc),h.2.1,hc⟩
  · refine ⟨h.1,fun j => ?_,hc⟩
    dsimp
    split
    · exact hc
    · exact h.2.1 _

def stepC (w : ℕ) (b : Bank) : Bank :=
  let n := b.tape % 64
  if n = 0 then b else
  let x := (b.tape >>> 7) % (2^(n*w))
  let c := omitKnown b.cut (chainC b.get w x (n-1))
  putC b (b.tape >>> (7+n*w)) (b.tape % 128 >= 64) c

theorem step_ok {σ : ℕ → Prop} {b : Bank} (h : b.Valid σ) (w : ℕ) :
    (stepC w b).Valid σ := by
  unfold stepC
  dsimp only
  split
  · exact h
  · exact put_ok h _ _ (omit_ok h.1 (chain_ok h.2.1 _ _ _))


def joinB (b u v : Bank) : Bank :=
  { v with get := fun i => if i < b.size then b.get i else if i < u.size then u.get i else v.get i }

def drive (w : ℕ) : ℕ → Bank → Bank
  | 0, b => stepC w b
  | n+1, b =>
    let a := drive w n b
    joinB b a (drive w n a)

theorem drive_ok {σ : ℕ → Prop} (w n : ℕ) {b : Bank} (h : b.Valid σ) :
    (drive w n b).Valid σ := by
  induction n generalizing b with
  | zero => exact step_ok h w
  | succ n ih =>
    rw [drive]
    have a := ih h
    have v := ih a
    refine ⟨v.1,fun i => ?_,v.2.2⟩
    dsimp only [joinB]
    split
    · exact h.2.1 _
    split
    · exact a.2.1 _
    · exact v.2.1 _

structure Script where
  width : ℕ
  depth : ℕ
  limit : ℕ
  facts : ℕ
  tape : ℕ

def initial (s : Script) (tab : Table) (root : ℕ) : Bank :=
  let d := deck tab root
  ⟨0,s.tape,s.limit,fun j =>
    if j = 0 then unitC root
    else if j-1 < d.size then d.get (j-1)
    else Small.clause tab (readN s.facts 13 (j-1-d.size)),unitC root⟩

theorem initial_ok (s : Script) {v : ℕ → ℤ} {tab : Table} {root : ℕ}
    (h : val (sem v tab) root) : (initial s tab root).Valid (sem v tab) := by
  have hr := (sat_unit _ _).mpr h
  refine ⟨no_zero _,fun i => ?_,hr⟩
  dsimp only [initial]
  split
  · exact hr
  split
  next hi => exact deck_ok v tab root i.pred (by exact hi)
  · exact Small.clause_ok _ _ _

def table (c : Circuit) : Table :=
  ⟨1997,row,fun i => readN c.tape 32 (i-1997)⟩

def runC (s : Script) (c : Circuit) : Clause :=
  (drive s.width s.depth (initial s (table c) c.root)).last

theorem certify {f : Form} (s : Script) (c : Circuit)
    (hm : matched (table c) c.root f = true) (hc : runC s c = 0) : Unsat f := by
  intro v hv
  have hi := initial_ok s (matched_ok hm hv)
  have hd : sat (sem v (table c)) (runC s c) := (drive_ok _ _ hi).2.2
  rw [hc] at hd
  exact no_zero _ hd

end Linear


namespace Bridge

open Linear.Term (con var mul add sub)
open Linear.Form (ge neg conj disj)

def replaceT (ρ : ℕ → Term) : Term → Term
  | .var n => ρ n
  | .con n => .con n
  | .add x y => .add (replaceT ρ x) (replaceT ρ y)
  | .sub x y => .sub (replaceT ρ x) (replaceT ρ y)
  | .mul n x => .mul n (replaceT ρ x)

def replaceF (ρ : ℕ → Term) : Form → Form
  | .ge x => .ge (replaceT ρ x)
  | .conj x y => conj (replaceF ρ x) (replaceF ρ y)
  | .disj x y => disj (replaceF ρ x) (replaceF ρ y)
  | .neg x => neg (replaceF ρ x)

def rebind (i j t : Term) : ℕ → Term
  | 0 => var 0
  | 1 => var 1
  | 2 => var 2
  | 3 => var 3
  | 4 => i
  | 5 => j
  | 6 => t
  | _ => con 0

def anyF : List Form → Form
  | [] => ge (con (-1))
  | f :: fs => disj (f) (anyF fs)

def eqF (x y : Term) : Form :=
  conj (ge (sub x y)) (ge (sub y x))

def ltF (x y : Term) : Form := ge (sub (sub y x) (con 1))

def distinctF (u v z d e f : Term) : Form :=
  disj (neg (eqF u d)) (disj (neg (eqF v e)) (neg (eqF z f)))

def twoA := mul 2 (var 0)

def withinF (k : ℤ) (X i j t : Term) : Form :=
  let l := mul k (var 1)
  conj (ge i)
    (conj (ge j)
      (conj (ge t)
        (conj (ltF t twoA)
          (disj (ltF j (sub l (con 1)))
            (disj (conj (eqF j (sub l (con 1))) (ltF t (add X twoA)))
              (disj (conj (eqF j l) (ltF t X))
                (disj (conj (eqF j (add l (con 1))) (ltF t (sub X twoA)))
                  (conj (eqF j (add l (con 2))) (ltF t (sub X (mul 2 twoA)))))))))))

def good (k : ℤ) (X : Term) (U : Form) (i j t : Term) : Form :=
  conj (withinF k X i j t) (replaceF (rebind i j t) U)

def cond (C : Form) : Form :=
  conj (C)
    (conj (ge (sub (var 1) (mul 2 (var 3)))) (ge (sub (add (mul 2 (var 3)) (con 1)) (var 1))))

def stabilize (k : ℤ) (C : Form) (X : Term) (U : Form) : Form :=
  let f := good k X U (var 4) (var 5) (var 6)
  let g := good k X U (add (var 4) (con 1)) (var 5) (var 6)
  conj (cond C)
    (conj (ge (sub (sub (var 4) (mul 2 (var 1))) (con 12)))
      (disj (conj (f) (neg g)) (conj (g) (neg f))))

def plusRange : List (ℤ × ℤ) :=
  [0,1].flatMap fun h => [-3,-2,-1,0,1,2].map fun g => (h,g)

def pairRange : List (ℤ × ℤ) :=
  [0,1,2].flatMap fun h => [-6,-5,-4,-3,-2,-1,0,1,2,3,4].map fun g => (h,g)

def plusEq (k : ℤ) (X : Term) (p : ℤ × ℤ) : Form :=
  let (h,g) := p
  let l := mul k (var 1)
  conj (eqF (var 4) (add (var 8) (con h)))
    (conj (eqF (var 5) (add (sub (var 9) (mul h l)) (con g)))
      (eqF (var 6) (sub (sub (add (var 10) (var 0)) (mul h X)) (mul g twoA))))

def pairEq (k : ℤ) (X : Term) (p : ℤ × ℤ) : Form :=
  let (h,g) := p
  let l := mul k (var 1)
  conj (eqF (var 4) (add (add (var 8) (var 11)) (con h)))
    (conj (eqF (var 5) (add (sub (add (add (var 9) (var 12)) (var 1)) (mul h l)) (con g)))
      (eqF (var 6) (sub (sub (add (add (var 10) (var 13)) (var 2)) (mul h X)) (mul g twoA))))

def plusBad (k : ℤ) (C : Form) (X : Term) (U : Form) : Form :=
  conj (cond C)
    (conj (good k X U (var 4) (var 5) (var 6))
      (conj (good k X U (var 8) (var 9) (var 10)) (anyF (plusRange.map (plusEq k X)))))

def pairBad (k : ℤ) (C : Form) (X : Term) (U : Form) : Form :=
  conj (cond C)
    (conj (good k X U (var 4) (var 5) (var 6))
      (conj (good k X U (var 8) (var 9) (var 10))
        (conj (good k X U (var 11) (var 12) (var 13))
          (conj (distinctF (var 8) (var 9) (var 10) (var 11) (var 12) (var 13))
            (anyF (pairRange.map (pairEq k X)))))))

abbrev PairGuess := ℤ × ℤ × Term × Term × Term

def plusGuess (k : ℤ) (X : Term) (U : Form) (p : ℤ × ℤ) : Form :=
  let (h,g) := p
  let l := mul k (var 1)
  good k X U (sub (var 4) (con h)) (sub (add (var 5) (mul h l)) (con g))
    (add (add (sub (var 6) (var 0)) (mul h X)) (mul g twoA))

def pairGuess (k : ℤ) (X : Term) (U : Form) (p : PairGuess) : Form :=
  let (h,g,u,v,z) := p
  let l := mul k (var 1)
  let d := sub (sub (var 4) u) (con h)
  let e := sub (add (sub (sub (var 5) v) (var 1)) (mul h l)) (con g)
  let f := add (add (sub (sub (var 6) z) (var 2)) (mul h X)) (mul g twoA)
  conj (good k X U u v z) (conj (good k X U d e f) (distinctF u v z d e f))

def guesses (k : ℤ) (X : Term) (U : Form) (ws : List (ℤ × ℤ)) (wp : List PairGuess) : Form :=
  anyF (((ws.filter fun p => decide (0 ≤ p.1 ∧ p.1 ≤ 1)).map (plusGuess k X U)) ++
    ((wp.filter fun p => decide (0 ≤ p.1 ∧ p.1 ≤ 2)).map (pairGuess k X U)))

def missing (k : ℤ) (C : Form) (X : Term) (U : Form) (ws : List (ℤ × ℤ)) (wp : List PairGuess) :
    Form :=
  conj (cond C)
    (conj (ge (sub (var 4) (mul 2 (var 7))))
      (conj (ge (sub (add (mul 2 (var 7)) (con 1)) (var 4)))
        (conj (withinF k X (var 4) (var 5) (var 6))
          (conj (neg (good k X U (var 4) (var 5) (var 6))) (neg (guesses k X U ws wp))))))

private def env (a q r s i j t m u v z d e f : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => q
  | 2 => r
  | 3 => s
  | 4 => i
  | 5 => j
  | 6 => t
  | 7 => m
  | 8 => u
  | 9 => v
  | 10 => z
  | 11 => d
  | 12 => e
  | 13 => f
  | _ => 0

private def sem (k : ℤ) (U : Form) (a q r s X i j t : ℤ) : Prop :=
  Within (2*a) (k*q) X i j t ∧ U.holds (env a q r s i j t 0 0 0 0 0 0 0)

private theorem eval_replace (ρ : ℕ → Term) (σ : ℕ → ℤ) (x : Term) :
    (replaceT ρ x).eval σ = x.eval (fun n => (ρ n).eval σ) := by
  induction x <;> simp_all only [replaceT,Term.eval]

private theorem holds_replace (ρ : ℕ → Term) (σ : ℕ → ℤ) (f : Form) :
    (replaceF ρ f).holds σ ↔ f.holds (fun n => (ρ n).eval σ) := by
  induction f <;> simp_all only [replaceF,Form.holds,eval_replace]

private theorem holds_any (σ : ℕ → ℤ) (l : List Form) :
    (anyF l).holds σ ↔ ∃ f ∈ l, f.holds σ := by
  induction l with
  | nil => simp [anyF,Form.holds,Term.eval]
  | cons f fs ih => simp [anyF,Form.holds,ih]

private theorem holds_eq (σ : ℕ → ℤ) (x y : Term) :
    (eqF x y).holds σ ↔ x.eval σ = y.eval σ := by
  simp only [eqF,Form.holds,Term.eval]
  omega

private theorem holds_lt (σ : ℕ → ℤ) (x y : Term) :
    (ltF x y).holds σ ↔ x.eval σ < y.eval σ := by
  simp only [ltF,Form.holds,Term.eval]
  omega

private theorem holds_distinct (σ : ℕ → ℤ) (u v z d e f : Term) :
    (distinctF u v z d e f).holds σ ↔
    u.eval σ ≠ d.eval σ ∨ v.eval σ ≠ e.eval σ ∨ z.eval σ ≠ f.eval σ := by
  simp only [distinctF,Form.holds,holds_eq,ne_eq]

private theorem holds_within (σ : ℕ → ℤ) (k : ℤ) (X i j t : Term) :
    (withinF k X i j t).holds σ ↔
      Within (2*σ 0) (k*σ 1) (X.eval σ) (i.eval σ) (j.eval σ) (t.eval σ) := by
  simp only [withinF,Form.holds,holds_lt,holds_eq,twoA,Term.eval,Within]

private theorem holds_good (σ : ℕ → ℤ) (k : ℤ) (X : Term) (U : Form) (i j t : Term) :
    (good k X U i j t).holds σ ↔
      sem k U (σ 0) (σ 1) (σ 2) (σ 3) (X.eval σ) (i.eval σ) (j.eval σ) (t.eval σ) := by
  have h : (fun n => (rebind i j t n).eval σ) =
      env (σ 0) (σ 1) (σ 2) (σ 3) (i.eval σ) (j.eval σ) (t.eval σ) 0 0 0 0 0 0 0 := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _+14 => rfl
  simp only [good,Form.holds,holds_within,holds_replace,h,sem]

private theorem plus_mem (h g : ℤ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hg : -3 ≤ g ∧ g ≤ 2) :
    (h,g) ∈ plusRange := by
  refine List.mem_flatMap.mpr ⟨h,?_,List.mem_map.mpr ⟨g,?_,rfl⟩⟩ <;> simp <;> omega

private theorem pair_mem (h g : ℤ) (h0 : 0 ≤ h) (h2 : h ≤ 2) (hg : -6 ≤ g ∧ g ≤ 4) :
    (h,g) ∈ pairRange := by
  refine List.mem_flatMap.mpr ⟨h,?_,List.mem_map.mpr ⟨g,?_,rfl⟩⟩ <;> simp <;> omega

private theorem plus_guesses (σ : ℕ → ℤ) (k : ℤ) (X : Term) (U : Form) (h g : ℤ)
    (hh : 0 ≤ h ∧ h ≤ 1) (hp : (plusGuess k X U (h,g)).holds σ) :
    Plus (σ 0) (2*σ 0) (k*σ 1) (X.eval σ) (sem k U (σ 0) (σ 1) (σ 2) (σ 3) (X.eval σ))
      (σ 4) (σ 5) (σ 6) := by
  simp only [plusGuess,holds_good,twoA,Term.eval] at hp
  refine ⟨_,_,_,h,g,hp,hh.1,hh.2,?_,?_,?_⟩ <;> ring

private theorem pair_guesses (σ : ℕ → ℤ) (k : ℤ) (X : Term) (U : Form) (h g : ℤ)
    (u v z : Term) (hh : 0 ≤ h ∧ h ≤ 2) (hp : (pairGuess k X U (h,g,u,v,z)).holds σ) :
    PairSum (2*σ 0) (σ 1) (σ 2) (k*σ 1) (X.eval σ)
      (sem k U (σ 0) (σ 1) (σ 2) (σ 3) (X.eval σ)) (σ 4) (σ 5) (σ 6) := by
  simp only [pairGuess,Form.holds,holds_good,holds_distinct,twoA,Term.eval] at hp
  refine ⟨_,_,_,_,_,_,h,g,hp.1,hp.2.1,hp.2.2,hh.1,hh.2,?_,?_,?_⟩ <;> ring

private theorem guesses_correct (σ : ℕ → ℤ) (k : ℤ) (X : Term) (U : Form)
    (ws : List (ℤ × ℤ)) (wp : List PairGuess) (hw : (guesses k X U ws wp).holds σ) :
    Plus (σ 0) (2*σ 0) (k*σ 1) (X.eval σ) (sem k U (σ 0) (σ 1) (σ 2) (σ 3) (X.eval σ))
      (σ 4) (σ 5) (σ 6) ∨
    PairSum (2*σ 0) (σ 1) (σ 2) (k*σ 1) (X.eval σ)
      (sem k U (σ 0) (σ 1) (σ 2) (σ 3) (X.eval σ)) (σ 4) (σ 5) (σ 6) := by
  obtain ⟨f,hf,hf'⟩ := (holds_any _ _).mp hw
  rcases List.mem_append.mp hf with hp|hp
  · obtain ⟨⟨h,g⟩,hh,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (plus_guesses σ k X U h g (of_decide_eq_true (List.mem_filter.mp hh).2) hf')
  · obtain ⟨⟨h,g,u,v,z⟩,hh,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (pair_guesses σ k X U h g u v z (of_decide_eq_true (List.mem_filter.mp hh).2) hf')

/-- Four universal Presburger checks suffice to certify a chamber. The last check only
requires that the supplied candidates cover the complement, so there is no trust placed
in the method used to find the witnesses. -/
theorem chamber (c : ℤ → ℤ → ℤ → Prop) (x : ℤ → ℤ → ℤ → ℤ) (k : ℤ)
    (C : Form) (X : Term) (U : Form) (ws : List (ℤ × ℤ)) (wp : List PairGuess)
    (hb : ∀ (a b : ℕ) (q r : ℤ), 0 < a → a < b → (b:ℤ) = 2*(a:ℤ)*q+r → c a q r →
      (b:ℤ) ≤ 2*(a:ℤ)*(k*q)+x a q r ∧ -(2*(a:ℤ)) ≤ x a q r ∧
        x a q r ≤ 6*(a:ℤ) ∧ 0 ≤ r ∧ r < 2*(a:ℤ))
    (hc : ∀ σ : ℕ → ℤ, c (σ 0) (σ 1) (σ 2) → C.holds σ)
    (hx : ∀ σ : ℕ → ℤ, X.eval σ = x (σ 0) (σ 1) (σ 2))
    (h1 : Unsat (stabilize k C X U))
    (h2 : Unsat (plusBad k C X U))
    (h3 : Unsat (pairBad k C X U))
    (h4 : Unsat (missing k C X U ws wp)) : Chamber c := by
  intro a b q r ha hab he h
  obtain ⟨hle,hl,hh,hr,hr'⟩ := hb a b q r ha hab he h
  let P := (2*(a:ℤ)*(k*q)+x a q r).toNat
  have hp : (P:ℤ) = 2*(a:ℤ)*(k*q)+x a q r := Int.toNat_of_nonneg (by omega)
  have hw : 0 < 2*(a:ℤ) := by omega
  have hu : x a q r ≤ 3*(2*(a:ℤ)) := by omega
  have hcond : ∀ i j t m u v z d e f,
      (cond C).holds (env a q r (q/2) i j t m u v z d e f) := by
    intro i j t m u v z d e f
    simp only [cond,Form.holds,Term.eval,env]
    exact ⟨hc _ h,by omega,by omega⟩
  refine ⟨P,2*a,q,r,k*q,x a q r,sem k U a q r (q/2) (x a q r),2*q+12,by omega,hw,he,hp,?_,?_,?_⟩
  · exact fun i j t hf => (legal_iff hw hl hu hp).mpr hf.1
  · intro i j t hi
    have hn := h1 (env a q r (q/2) i j t 0 0 0 0 0 0 0)
    simp only [stabilize,Form.holds,holds_good,Term.eval,hx,env] at hn
    have hn' := fun bad => hn ⟨hcond i j t 0 0 0 0 0 0 0,by omega,bad⟩
    exact ⟨fun hf => by_contra fun hnf => hn' (Or.inr ⟨hf,hnf⟩),
      fun hf => by_contra fun hnf => hn' (Or.inl ⟨hf,hnf⟩)⟩
  intro i j t hlegal
  constructor
  · rintro hf (⟨u,v,z,h,g,hg,h0,h1',hi,hj,ht⟩|⟨u,v,z,d,e,f,h,g,hg,hg',hd,h0,h2',hi,hj,ht⟩)
    · have hm := plus_mem h g h0 h1' (plus_g hw hl hu hg.1.2.2.1 hg.1.2.2.2.1
        (Int.natCast_nonneg a) (by omega) hlegal.2.2.1 hlegal.2.2.2.1 h0 h1' ht)
      apply h2 (env a q r (q/2) i j t 0 u v z 0 0 0)
      simp only [plusBad,Form.holds,holds_good,holds_any,Term.eval,hx,env]
      refine ⟨hcond i j t 0 u v z 0 0 0,hf,hg,_,List.mem_map.mpr ⟨(h,g),hm,rfl⟩,?_⟩
      simp only [plusEq,Form.holds,holds_eq,Term.eval,twoA,hx,env]
      exact ⟨hi,hj,by rw [mul_comm g]; exact ht⟩
    · have hm := pair_mem h g h0 h2' (pair_g hw hl hu hg.1.2.2.1 hg.1.2.2.2.1
        hg'.1.2.2.1 hg'.1.2.2.2.1 hr hr' hlegal.2.2.1 hlegal.2.2.2.1 h0 h2' ht)
      apply h3 (env a q r (q/2) i j t 0 u v z d e f)
      simp only [pairBad,Form.holds,holds_good,holds_distinct,holds_any,Term.eval,hx,env]
      refine ⟨hcond i j t 0 u v z d e f,hf,hg,hg',hd,_,List.mem_map.mpr ⟨(h,g),hm,rfl⟩,?_⟩
      simp only [pairEq,Form.holds,holds_eq,Term.eval,twoA,hx,env]
      exact ⟨hi,hj,by rw [mul_comm g]; exact ht⟩
  · intro hn
    by_contra hnf
    apply h4 (env a q r (q/2) i j t (i/2) 0 0 0 0 0 0)
    simp only [missing,Form.holds,holds_within,holds_good,Term.eval,hx,env]
    refine ⟨hcond i j t (i/2) 0 0 0 0 0 0,by omega,by omega,
      (legal_iff hw hl hu hp).mp hlegal,hnf,fun hwit => hn ?_⟩
    have hgot := guesses_correct _ _ _ _ _ _ hwit
    simp only [hx,env] at hgot
    exact hgot
end Bridge

open Linear

/- A shorter way to write the affine data. The variables s, i, j, t
denote floor(q/2) and the three position digits. G requires a nonnegative
term, A takes a conjunction and O a disjunction. -/
namespace Digits

def a := Term.var 0
def q := Term.var 1
def r := Term.var 2
def s := Term.var 3
def i := Term.var 4
def j := Term.var 5
def t := Term.var 6

def opposite : Term → Term
  | .con n => .con (-n)
  | .mul n u => .mul (-n) u
  | u => .mul (-1) u

def G := Form.ge
def A : List Form → Form
  | [] => G (.con 0)
  | [u] => u
  | u :: us => .conj u (A us)
def O : List Form → Form
  | [] => G (.con (-1))
  | [u] => u
  | u :: us => .disj u (O us)

end Digits

open Digits

local instance (n : ℕ) : OfNat Term n := ⟨.con n⟩
local instance : Neg Term := ⟨opposite⟩
local instance : Add Term := ⟨.add⟩
local instance : Sub Term := ⟨fun x y => .add x (opposite y)⟩
local instance : HMul ℕ Term Term := ⟨fun n => Term.mul n⟩
local instance : HMul ℤ Term Term := ⟨.mul⟩


/- Family 0. a>=2 and q=0 and a<r<2a. The membership period is 3q times 2a plus 2a+r-1. -/
namespace Family0

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-2))))
    (.conj (.conj (.ge (.var 1)) (.ge (.mul (-1) (.var 1))))
    (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.var 2)) (.con (-1))))
      (.ge (.add (.add (.mul 2 (.var 0)) (.mul (-1) (.var 2))) (.con (-1)))))))

def extra : Term := (.add (.add (.mul 2 (.var 0)) (.var 2)) (.con (-1)))

def bodyF : Form :=
  O [A [A [G j, G (-j)], G (a-t-1), O [A [G i, G (-i)], G (a-t-2)]],
      A [A [G (j-1), G (-j+1)], A [G (-r+t+2), G (r-t-2)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (1, (-1))]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,1,0,0,0), (0,1,0,0,a-1)]

def script0 : Script := ⟨7,5,89,0x4005696bf5,
  0x1540c9832a0cb83060c383220c48b4aa4699066e0c389a3872ea7c976f1ed008d9bda06f9fc0a2104c1bc9af9b448d2255f24e9eb20d3dbb9747152c5d509244ca290860c9a561079022a024d9c0914858ba29f826c4898f050c1b106bc1ad0414111046b3130c632130c5b1130c041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,163,0x31541ac82b575702181194f89cc53a269945546c9373e59b14dc26e2407262102881040b20493f5245730,
  0x6408dc19d82b7048a0d0c13882bd05020b4418c82dd063a0ba4191832704de09ac13c3d3e94928d8fa3686e191b9d5b407175968b1f1daa490656092c120219c8d8f905b686e7440161305f20cdc188833f060a0d0410482c90666085412782a3066a0a2c19782970662080c10b82acaf14383240473d45267c6e6b340a081c105824d062608041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,7,376,0x8fbdb923db645c38d68f164c37c3cda4b1036a2bb55d83055829bddc39a0df06ec54c1b72c18a8cb0dbc2c2d611b08586ac33617b09d84ac37618b0ad852deb6f2b78dbdade96f307e1f50fa68033e93e39f1ef64848d14e0c382b02d575a0ab9a9cd0d752def9a03151bb47103a81d3c9724ba2a4140a66c4e050a299cf627b33e09f090dde0f730,
  0x6a046f06a5047b06a905e306fc3ca7d32c35eab56c6aeb72b0606f77e8e0bb2f64d31bda46ac61e8f87f5dac53aa34aa23f5eee575b0a0a5d2854825182588253b41458c592d16ef9499730a0b7d1b8d47d47a04f1f0ec73175f4fe9bd203e1dbb4dabd42b97c72bddd6fd2e8a4541484192c1b34193c10dc178bcaa7421b8f86a1c39043304402211ca2f174b8d0c22ec733c8197a0a146c4582c968b6909acb98505bd8d46e38acd5e8cfd7bb24bb94783d08d56b40c7bbf42962b3a418c5d1c532a5e02379060d4283d1fd8abb58afd128a907ebdd830564974b8dc7011b0d7ab7569783183037ebdd92142ed8920490106ef04f506ed061706eb04e906e7064706d504c506d7063b06d904d106db062f06dd04dd06df062306e5059f065b053f06e10533067f05c3067105b7067505ab067b0487044f05790661056d068305490673055506770561067d04030417050d05148b468441814b1d92ca581e580a2352a0e263339a4c872551d95e572c2e1b0141124112c120c1204194c10741954101c104c10c41934102c105419b52c461c0cc502412141134192410041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨8,7,173,0x1bd3a92a79720ab04f627b28989c4cf826c0ff67fe3fe67c33529a9920e72042a2ca22ad77c43321610dd28f368268912e2e913255dbb8d5a8a9ab97dca2931730,
  0x7006760d4c123825f06720ccc1908267048a090c11b823d0494acb0b53248e63c7c13f828104f20d1c128831d062608a4145835506a20cdc148834b052a0c541a18227043854585c7e7a7e828a36b2ac6e92689179de0df149e9ad8e3186d05417182e5065e086c198834d06520c3415882b3062e0aac19182dd06220814187832d04060824110834f040e085c11a832705a60cac1058219061608041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C0 := by
  apply Bridge.chamber C0 (fun a _q r => 2*a+r-1) 3 dom extra bodyF singles pairs
    bounds0 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C0 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family0

/- Family 1. a>=5 and r=0 and q>=1. The membership period is 3q times 2a plus 2r-a-1. -/
namespace Family1

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-5))))
    (.conj (.conj (.ge (.var 2)) (.ge (.mul (-1) (.var 2)))) (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j-1), G (a-t-1), O [A [G i, G (-i)], G (j-1), G (t-1)],
         O [A [G i, G (-i)], .neg (A [G (-a+t+1), G (a-t-1)]),
            A [A [G (j-2), G (-j+2)], A [G (i-1), G (-i+1)]]],
         O [A [G i, G (-i)], G (-j+1), .neg (A [G (-a+t+2), G (a-t-2)])],
         O [G (-i+1), G (-j+1), A [A [G (i-2), G (-i+2)], G (j-4)],
            .neg (A [G (-a+t+3), G (a-t-3)])]],
      A [A [G (-q+j), G (q-j)], A [G t, G (-t)]],
      A [A [G (-q+j), G (2*q-j-1)],
         O [A [G (-2*a+t+1), G (2*a-t-1)],
            A [A [G (-2*a+t+2), G (2*a-t-2)],
               O [A [G (-q+j), G (q-j)], A [G (i-1), A [G (-q+j-1), G (q-j+1)]], G (i-2)]]]],
      A [A [G (-2*q+j-1), G (3*q-j-2)],
         O [A [A [G (-2*a+t+3), G (2*a-t-3)], O [G (i-2), A [G (i-1), G (-2*q+j-2)]]],
            A [A [G (-2*a+t+4), G (2*a-t-4)],
               O [G (i-4), A [G (i-3), O [G (-2*q+j-2), G (-q+4)]],
                  A [G (i-2), G (-q+4), G (-2*q+j-2)]]]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1), (1, 2)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q-1,a-1), (0,0,1,0,1), (0,0,0,q-1,a-2), (0,0,0,q-2,a-1),
   (0,0,0,q,0), (0,0,0,0,a-1), (0,0,1,2,a-1), (1,1,0,q-1,a-1), (1,2,0,q,2*a-2),
   (1,2,0,q,2*a-1), (1,1,0,q-1,a-2), (0,0,0,q,2*a-2), (1,1,0,q-1,0), (1,1,0,q,2*a-2),
   (1,1,0,2*q-1,2*a-1)]

def script0 : Script := ⟨8,6,235,0x172eb96802bff9690b95,
  0x11607160e341fdccd0c3892b9b3187a416260e4418e831506220d6d77e6dee5b58d7c8dd83615b5d5fb76bbe1f820f5419c9d9fd4894143abad47af454b236a0dec17882f307da0bd4197832106520cd418d821104282c33bbe53cb8cbe0687083ebed6bc15d607698fc122824d05899194a8274412c82bcbec04e10a608d8505867727f8fc0d19b3b4349a9b9a106c827e80dbee828486dc21be0f3c147487106e507a60f341bef4f57fbf7e7b8283f214fb7de9e706f701038026161a1f08242bedf7941603dc0888085bec17b840c5c5e6062cc14282c33b93fbc68b8bcc5985f2c104820f046c71541a875f676868a0a8b298911121352082e3032a810383c414420041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,6,261,0x1656bbde420c98e8e17ab880c0a5db7308e3073839a4d00ad533e2b21598ad2a82e8115109c6525524488926d2208e848423dc9864034912272073135571bcf1e63730,
  0x2140a1a0bd20a2e0bda0aaa0c2e0b85f4aa22b7c80de1f8d5ba331943126ae583ae00190c0bdeaf74322d0b689d050705a705c90509061304ec778539954e469c2df4456f901bc3f1ab7466328624d5ce7740645a18b4d66cb6dd4e57fbc03a2c0d86059360ac5e2936d84793ccf27b3c0583ac60ca9552adc6fd840685e5f2f1cceb017c3e47a331a860645dc0e37eba6021a178c07a1814e27e180ea5e0b052f17cc0e0713f9e2d36da4c59cceafe7e34de2936d8801410241044167417dc1644182415e418141614181c101c15bc177412841524177c14c4176414f4176c1054104c100c127c16e410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,683,0x2382ce18dbc84e42521190a48423bb1de8e8e0264051f6c0448024031f48faed023ff1f3cdc4aba3fd2af8df46ce4431dcb3a31538b1b98ad547c3030c29a0c59ced295a7c105016aad6a4c645676ec58d8a64dda71c009286d02361b20c6a1850cc1bf434a1a9d1a0cf6fdb7f5be6df9428a14d08c03e0f9c19cbb014009ea3dbe025cb2e67c13dfdf027f13f843e90d886b42f21742d8f847c1bee5f767eac883ee8fa2f7e7bebe58fd36c2b609f425c878202c81a9f12f8a0275aced65452c804f254793c89dd4f1d372a064dc18b068ea3651ba8e27629da4eda770d343401a08d08686e9319c8ce867633c74918acc5464f1760c6c5db24b1720c4648c62f9309c464c66e53559840db86e01b49b1d3982ca4d50bbc6b25e33060bacc6aa0251a284cb8a67833d0d906c03611b119a8cd06d636b9b64b885c61858c0846c24e18196ecb9666374fb916a74eb7b1cd8c2e297106f3162ab8450aae394cd2e69596eeb7e6c4f3659f4bfadfe08f780440251f900d8075c92f8646e2939639252fe52c43796b8c50d81f3cf5e3aeec5443b6e22ef0889abbc6290aad794ab4d5d6ae379e3cc563eb205992cd1667730,
  (chunk 8872 (chunk 4436 0xe43b360e3b9d334d6f5c795a906c9330a52a4850bd57a008120902c0d5d07e2288f2c3695eb67174655c8e037272b0b36d06029a5baeebc2c0aa2c65a2d0b68c62d1a8661909c5e3036a350cc368c8358829a59960aa2c2338bc701b84880208843014d2bcad5c958599632f9543596036c58462a8b8601986d1a8641ac40bf1e384e1b990ac1738aa4c6324a535c0c86216a880c07d5bd6b00c6f5b21441b346d0bc820eb5308ad487e202492e4a104460fc28f6d28f03c84a96a3114400fc2b8f333ecc9295578620c848f2649a15263192369475254a52d4c85e027b02009c3dac885218872224c94a200d5a7090330c8180681e09529164611b0bca326c4f0f0401386ad385412066190300d03c12850544d8249c1a6299a74791ec8b698782185e2145a88a2bd34c5334e8be3c8f645b4c3c10c2f10a3e627a58c510da0a398eb1e05f1acbae44cea9334a64c6c93186d288a2b5d364c2f58600d07a0c196f6729d6aa92e47aa68a5147b1e54c6a99a1e1dda7a9b6508b218da2158c992627205f1cc5e3c04414fe0d2105818346414e60d11057b83434145a0d0b0510831c414ce0d0505758340414720cff052d833ec15be0cf90527833d415a60cf30521833bc158e0ced0587832e4100e0ab1068782d041a0e0abd06818204c125a08a104f78345c13f60c7b04df833c413c60d0904e5833dc13ae0cfd040182054113e0994e238a52972520640503854190602d0be71852751c86117868050404824ac113a092905a1820041
    0xd6c661b45f90a65a94a617c2f0e63acdf5414a5d94890416a1bd1182f0fc180f49d2cdc5ab1bd6c17aa4cd0301e87d35358c6586398bd6b882d407e2317a5e9fa708b218850c22b521f880105f181b098a669ae3b6319266152b0cdaad03d51d495294b530a585ed0076d1290c97fad40602fa58d1690cb33120350bda61004f0e0480f04b22198659a3228501544b124466b1a8699633db606a17338d60802732cd1b4a450901e094280aa2488cd434cac330d1a66a042e4bb7d26e9782c06c18105ec2ef7040160300d47e5f97c60c840f042123e10e4366298c619571aac2f61c2b048321883016b9738082e0bc712689905f1826b6498c1c9f68ed98ac14a548da4010140d04856cd064180b6c172ca47f0c94018d80304aa5c179653f8649485357f274a76586730065661585515a57160dbc201c86f160cceb0c8338d0353b0ebba86ca7756c2180370e61283a1119cd9191d319868741e0c053427078ce568c8550cc5645635cb728138f628bf0e688f2c7acd92548daad2c851d4ab185f062171781d1ceae7d41b2a1e87d343d935324a53306d0941d0a6c60dad6150b4180644a8ea52963bd6d0bbdef6492100581e8300d48c0f0f2120f1100fa5484721c91cc771783330cd3cf1a512288a81c5d82ed4116a0bb9045782f041721eb99d4a648da0cdb0c11645c330d432070b42f295cd72e0d9c61283a10845bd9ca739d1c45420141c76814a7b02ad20c3d2a6ab75463365d3401ab4e19066124e950330d4320a1e94a530)
  (chunk 4436 0xc83410106d937d76a9f775e179b4778dcc521306af26fad752cda63d9388a940901e1845b4c4290c10d1690cb3302318c6bc6ef17b6b94868b48659982e6999592630da0a5c173004d332a92c93186d096badb800b809725cb0b832a5bbcc904f75896c98d3694f5415154a8f8ecbb7007517876ad9fa324a42f2e6ba208904bf8e8be09648900796ec78ba4280a82b89629ba87f1f48020a267e0c6314c360d7bf0fb98a641861a188721b87620884c6200c31f4c51fdd2744d91edcc110b8341004f7383d1c84412379054190c43a6c918f8256ea480860b445f17e11e599c771cc5e0adc3bb0b83571aa4ca0411fc8c2f17e3c8ef5b0f0f149349b180f3466d04212182a55a9104425f100520fa5c8fef9251c8731d5b87741906a1798d52651b28fc20630bf369495294c7eea8324bb290be3064207821091f28721b314c630d294a535bb6acd1324780c834c9318a90586d28ea4a94a5c2f6fdbc0e8400f5c22f0e7573ea0d9e20e17808270964c2188522ee0934280aa278a229238902349c3d0fc4047120468608424991f37c61f88221630821fc8e24089b247d6d0b835248400f48c108483cbe6f8c403c1043f8fa46dc0603d0fad69aa8e661ac6b55263192b20da2954a52dedb60b9345a3690c1688cc2fccb2f8a43e1605a17daaf23c3625b4e0b24c62966d29ea8aa4d751f1dc785db80530eb6d9062f0ed5b3f72099260b445217e5f25739fa7fcc92f0a40cdc3bb6c3c3625ab4dd254f534a932868b48c610c60b4445
    0xbf00a070504837d41b1e08630609825c416ae0b7f04bb8382c1738dfa1885a818306d07d63c0e53178524f64a0b87054a82390ece71062f0c17f148536088558f5058038c9837d14a530e43b39c8020481a08418bc3059c1edad0340b8160225366243695f08e218881fc06200d12b4af81959158cc368c835a929a042b8aa2c4b38ac661b6ff14db1603007b6b14a5315859cb7029555e9632bcb45a0805b16e1fb9e2588e2409316c06330d0321f8b0a5298721d9ce0f6d6c00661b65820e051a85e180641ae561b8401c0710fe337404b11c4812632bfcac451845d1607b6b14b02890560cc36dfe220995f0f810a5298721d9ce2ba0320caa1a05e964601ac64205e5cd67c121e87d6b06303d496cb608548761a06418c82e1415420b9b06c482a2416ba0b9905fc7f40b036202f05d9820a4176e082305df8305ce35c0621694c0c5b21f486fe5cc649483819830ac12e0bbb3c3eb5ab781e01a9eb61c8831805e1c80b6283df57da88a2b5d30d2b55034d1de217dcc52172f53da2f87b588303986136db294a6be945ac2aaab83dee18063603c8f0d8946b24c62a46d292a5296a65457cd425d8eb7c0bc41de4fcd2264dcc5214d28ca44610e42a417c60a89f67ba5093cbb294bd334d2290cb1c3bd6cf7d2652b4778dcc5209b76d5bd9956619a85a348d6368de8a0741b230871d5e821477178adc56adba0d5e97ab7ca3a9ac65def14c65c8ee39de02f12bd147534dabbd8f648b9859e6b94202f6f3292f1208020d0bdd80))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1668,0xe4513e89f04fc328b180a685322af1580ab455c2ac73939cee2089945a11ac84c427807a4711deb9c6c38ff07f64aa7f4a3711e700445c141516edca45f11e9fd6ff19ee2276ccab6c5b59390990dda6ebb65db404d65cf134ac43622217b7649f2dd627c24f8b489852729339b2ad968b69119b304e927437edbf8ddc8cd37e9bb11996ea4661ba719722c11648b4ed576dbb3622d11b768bbaddd512c8924496222ef577caaca24112e771bd095a8ad65632bbae59489a4d5266911732b98dcaa931730,
  (chunk 6016 0xe7a833a20e798342a0e76832de0cde82cd60e1e8387e0e290743fb1c64dc4a7a09f686410c1ca59f0cfe6e47de3bd2d8d71a2b8072bd81c1857d055fc158505634159d055cc15c104a31eb2827989e1f521f8e4467782456091682466091d824960910824de08f1340a6b0ce511d866d4ae18055a5732e64d1242c5d687a388f4964dd20f7e1a629ca83d884e1dd2799f4a38aa678aea6b62a160b74754a04153012e503608a2de29ca999f13e6b81987699e8ca1794ea502f0400972844ca9912ea71617439c748ea0639c831b40583cf11d8832d85f26e9186842747992174644739641d39c818941de3ac74028048087268e70402e88590d0639c87648c9388ec464d21a3ab29c34d1a0b0798e7175a3c120210404816667c4f951c5533c3ad8a85e8ea9408012e50899532b054dcd767a25827819174c578835ea0d7b839f20e69836d20e7d835860822046e833884c5265b0be4dc464347568aca8f7e1a0f4c3a39c5d667d18e2a99e2ba9ad8a8582d74152b38d4c04794010025418f60bb3839320e7082da20b6982db20b7082de20b638208b35c5bc5395333c0cc3b4cf45d0b04152812e5089953225d4e279a20d5c83a0a0d0c834460d19834560d1283476082c05b12e03629898eddfb3f77f0fe5fdbfa05c3b4041d0305e7c17a305e9418490612c17710606c1035040dc1c5189cda9932c8644362d825960e11825aa096d825da0973825be0e1c826320a63cc79354806a538a754f88a111924448c01b97b2e65bcb5a20082632162e94d619ca39032768752a1a94829c53aa7c45088c92226d27a8389a0e4a829920e13821ae0ab582a2e0e568238a0e59820372ea0a0206e7211f70f9e20e4b826fe09c08270e09c78273e09ba8384209e18395e0a925263e0180fc400361e59cca3e7320e22162e83e2e8200a0e73822ee0e0d8383208c08230608c48232208cd8386a0e1b8393821010086034281383a0e0816839fa0819839d20803839780d8430340c810048084200241013040541017071641003040641c1f070741c17040041
  0x68041ac1613071941619055c41c31042441d0b0720c1d23047bc15cb0576c15d30573415e30718410670742410610428410990424c1051041241043042a41c5307566add578a313ea93366d4c9e6e2c865b0be4d0d5aa8c888233a21315087ac3c0cd19ed59aac76618d2a0a415e6acaafdddbbf61f02a0e528391e0e2fc60e8819832ccee85c5362138f8d0e43c8991750b073286dc15e505d58ef1fea5cdc5915c6aa335a9d74196c2e644ce28d539344186a104189fb3dc318a33695ec7da875466c626d84a0b3fc76d1b0a13cc7ec3887b0d7152259d3628c2d09a23a794d2a5d563375129d262a950ea71f15e60f91750c5b057940a0aeac778ff52e6e571a9b2a64d27eba09e6a721f8a1c54896c5185d3ca675129f19e365debd172a828b04a4c15dcbc97283c9e1ab2808310558226628b3d9aa25c0c1999ef6560bcf4cf526a2c3b93e85e94a95536a60e7bf06c85b5ccf7b2f3c89a67186506a394b28af8de2bcb52e85d4a25666f75e7b257b2f15e494763651597178ab47de3bdd93ef15b50f6da0dcd8373a0e09838560ddd836220c348388e0e3168b8cb1d63ed3f28750667941226308c9650737c18cf063bc18df0636418d10631410640d01a836098a313e6dc759b019313c280d1870376bb8a99db3e61ad199d12c430732625c484fb43666cb198b4d23d1f48db0a33dc30c3b4d95e4ba43d0769e1f72d87e4e39cb6d0a4142b050c4143905124141f0709416c25052033fc2d8ef4e13c290524a614b07198122b44c798dd8983c61ba759d03f0820f8a5249cbe8ecf34607a0f9a4040cc218a214528c0e330634694c4c1cb0d0740eda133a1d8a6721442804f712e8629138c7d4b627858c878e4c7a654c29452014af208c719374c263c4a7a09f14b3e19fd4ae35372a434b29996d88a71ce52ca820a938391a09e9c8a57904665cc78949f686ccd98b1c64dd2e20c351b91f5850a59f0692d759db3e684209870389cb98271b1396cc371de966758d01d8395333a0cd0833460b1a82c7a0b1f82c560e75833ca0e7b833b60)⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C1 := by
  apply Bridge.chamber C1 (fun a _q r => 2*r-a-1) 3 dom extra bodyF singles pairs
    bounds1 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C1 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family1

/- Family 2. a>=4 and r=1 and q>=1. The membership period is 3q times 2a plus 2r-a-1. -/
namespace Family2

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-4))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-1)))) (.ge (.add (.mul (-1) (.var 2)) (.con 1))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j-1), G (a-t-1), O [A [G i, G (-i)], G (j-1), G (t-1)],
         O [A [G i, G (-i)], G (a-t-2)], O [G (-i+1), G (-j+1), G (a-t-3)]],
      A [A [G (-q+j), G (q-j)], G (-t+1)],
      A [A [G (-q+j-1), G (2*q-j)], A [G t, G (-t)]],
      A [A [G (-q+j), G (3*q-j-2)],
         O [A [A [G (-2*a+t+1), G (2*a-t-1)],
               O [G (i-1), A [G (-q+j), G (q-j)], A [G (-3*q+j+2), G (3*q-j-2)]]],
            A [A [G (-2*a+t+2), G (2*a-t-2)], G (i-2), G (-2*q+j-1)]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (0,1,0,0,0), (1,1,0,0,0), (0,0,0,0,a-1), (0,1,0,q,2*a-1),
   (1,1,0,q,2*a-1), (1,2,0,q,2*a-1), (0,0,0,q-1,a-1), (1,0,0,q-1,a-1), (1,1,0,q-1,a-1)]

def script0 : Script := ⟨8,6,155,0x802bff9690b95,
  0x320188831306a60c5c167831b1cd50d860b941626173919275747c7f9694dcdee321124e0b4c166834f06020a8c15282a7069a084410a0b0c9e39a0a2aa1a20ab44a141421da03f048a0a32391839a82565894965c5a6a709e26660a641515253a680a8a7616e6f7190193105898e181b5b636c78481a5588257a4a35b5e5414ad0348b706b546a8bc2566068d7a1151743ae40aa2fb042862728292a490a1416193c73413e344e505492325e082410782484a4c90106c70fc19d4dce4e868b8c0c9f091415163d082224267810383c40ec20041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,215,0x595eef99097239931d4a6943019770bb23993800f2078639837f8f1c55099e154b91ac7429f1375c5651d52048823a121050280440248064002022489139730,
  0x4802b505620e9c1a982a706de0a4c1b6836b069e0edebbf33c142d8e766a52a2c242cdcdd0c91ec0c145529d985677d7e7fbbc3c5495c635bda2c2b3336ccd258534830090727215161202e3e596199585cf7e67828485c4b1c6cacdce5c4a2c3358542b48185b2666b8332107520cb41d58339075a0d7c1c28205062e0dfc109827505e20e0416c837905ca0dec10a834306ced0ecf62044147837d05120e0c14183a3040e0d967e80d14120c0701827306c208041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,556,0x11c68e146c235f6e690b47863c11df65632ae3a91d38ebc7563b71e290cc86242f2158eb482e3f920c902c7f7321209901c7e2cf12b0cdcd3524152048fcd34e9b11bf8d646ae35d1ad8e959d58995ab8f6606587b411b385a56b45821a05553ed4b8c9acb5d8f1b34bebb5e38421b0f408643cc115475063030c1bc0df8345c12e0d6fdb7f1cfce8e00c00780741f409d02b02700a8061423bebd090846422c42a2161980cd3ec0efa8027ca9df10036c33bdd12a89745502981540af4494dca6e0c583401a0ba4c67233a74918acc5464f176492c5c92463179b54da06ab2f49840bd060f36e1b813982ca1778c006b25e3175996c6ea3762e299e0cf46d736c99ac608378759bad06062372e5198cb926617583a95ca0eb1b1e58eac63717b8adc44a145334b9a5651fd00d8072f6cb10bdc286c4ce22511778444d6288f248a44445e54f2b798ac81667730,
  (chunk 6700 0x21200c8b22d4a128ca527a072a98aa22132b10c4430edec02a52a4881305a309524f61588441445295026054a6140301242b098c62e0b626026e8841e8780ab64250a8b8318b6196a699a56ac23098190604052154902c8b52849eb2c9881a892718a642d4d0438cf9043d10a3c16846141706316c2ac716b0f1810c1429921bb7fa4d549108c185528984210a880841e0791e98f71c360b02b2e43110ddbfcc3c3ea9220a52144c0b2fcc166dc41985c16c38532447f21c8ea21911f17c6018524c942c0a8240922544ae71083c0fce6b9627058280561a86cdab3c40a288e221e8841e02adb11c45108f4421103c080cd620ac2c088120814c8a2b0b0c6c8c3c8f041908ba430c58581b056488885e260b0330ac3052152cd2210c4431824890298a8ef4321b05815908c0298f4791e083211df1244814c5463a1a0d82c0ac8aff210a8b68b024094e343616066158c87a160cc2c0ac2c592018a642d4d3356118320c04cd234a412d0292d2428aa3c0903d094e7988ee3c8fd448f9038ae2a090280605ac716c70358ac36b081e318ec588f2338e2394414a222308d1502610842a3d1e47820c8477e2912454120d324f00922989014220a56b060250a0d44eea28a81c622c4671c47288294444611b468a813082a108535a0e8371d092240a62a323148f2420f088378233c1649901e4831e02b7b00c6f1c2a488214a513026321ac6d75dd514c4912043a5140942a09016308c4588ce328d110529502610842a35120548a5d12107a1e0a092253a6c91083c8f01dd87644914c480adcc00250a82405591d676053124480cde3ff172a4881111845e85130a52c8eb30cec0a62b0922413229725cc7920c780ce82da3d4523c10819bd8056d78d5244228530984285011047782bdc13f60c07053f82fec11d20afd04f782fdc14e60bf304d482fc413c60beb047182c14133a0b71053382f9c136a0be504eb82f8414b60bdf04e582f6c149e0bd904df82f5414860bd3055882dbc145a0bf5055e82fb414720be904098235410ea097705be824ec17ae094705ee8254c17c6095f05f7825ac17f20815056360d850f43b0a23c15ea0889057d8220c160608030403825f982d5bc80c8500c046123c2d43cc412d03d90a3c1100a08090469821c410e608d1055f820041
  0x300117a08c305dd82d9c15d6092f056e82b8415da092106778248c17720b5d05b18285c10860b4705bf8287c12320917049682cac117208b7046682ccc14360931067682a5c18420835063c820cb10c2aa0a513086a1f3c0301305102c12460b8458b64b0ccca550a648621857f950529102624915050383334116a097f05098305c19d6098b056a8334c122608b305458306419d20adb06738339419725e91c290aa4890e3f321448f8be2fcc030a491626192a4b150801217812a25210781e47a7327a0ac2c9ec319883069da99e74b1224cf2c5040d4366d99d1442b90e5094273922812ebb8808c24226725999a165961989616c8b1708c8107852b5c7844ccd394e9384d0d3034818b339cea62c4eb6ceca2c20a593085a1a87b2ad1b344b0cc458b64611c2e37ed80429d4d545ac8282007830c6b08b62e0424d6022c8c08b7ae22e0c62d8599c8922a669be6840d6b8f1a606a70316275167115858619bc7fd4a54910260cc671c46888294a81301d0541d096b420079c02308b24c95259c26bd9808480331fcce44a893718ad33481184c0c0c99c8922a669b66b9a103426338e2344414a5409821360500c04907c1049918458983a0724c8c22c28aa2b0b044915332d2c3378ffcd081a94a92204c20e84cd40c0510740e49918459a08c2465a082588c22c3b42d1016068405e0af3041482be410460b0104bf305ab785e4064230a0181215115334c681cca1a068348c24c8b0a14c9121cc91fb76ff1902b0b0a22a48830d0ea94851304a338e234922434414a58d50321442610842967878541204912993718360b02b325f982b2b2ee092c46116225c978290aa4891e438fcc85123e2fcc2924589866092c802642910cfc482909424078c25c978299224391e2d321448f8be300c292a49150581204a894841e0791e9cc97c2b0d4366d99d145085817394da09c2806972411f57897640314c85a9a69497f6ac231496906418154268dc4869088128821e1cf1e8e97e60b56f20321403011848f134ed5352f3bcaf40a4b492e2aaee2409a25981665196cbf305ab789e4064230a018192b8b22d4a128c7881ca40d4b062c4ea2cb32a4b4882a0b2130a5158c1db768831e4780c43110c3b7b00a94a92204c0941507425ad0801e70c5c16c6319466715b267)⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,749,0x7280e406e4268133899876770e72ab952c6353da9f2867ab17114572f151368b5499a4d08388f42558ff07f63fd2553f9d1b88f38023f9969e8bee605e52f26fda5b82db16f64ca265b671b324d36e3588484451d27694712429466dfb701b8f18327813bdb98d9b8b73668890dcb76abb3625111788b3b45dd6ee28924446220aac54e4471db2ef456a2a6a911489b98dcaa931730,
  0x12b02ad4151e0d4505428363410ba0d4305f78313c10be0859042b8355c1576297dea2b1d475092b90a5c15220a9b0613830bc18520c330437821dc10e2087b06a782ac44816dfc1585980d57592990c60109bef515ff63a8495e04a7a8ea4a94205796aaeab14aa1547a194d0f0cc350d861568585616b1eaeaf14253c404ad4951c5d7b0674a102dbfa5d0aeb20b045a166df97dce8d455f2eb221e5097e8721b87a1fd0d5850a4e87aa2d5a143e6caf90ed736087a427c2408f87afa0d370650b422abe824832102abdad0f1b50dee60e838630432837c56f6ddd7755cb6bafe1404b76853680413a042114bb4153b4a0d1906d68331c199e0cc90669832f41b72f1adaf708ecfa9080a62a71f024208261ec200a6c7b60762405f2c465b978deb5b04767d4965a4240531799057b0f62fd8e3b1343ec13e11fbc920082be094484c40b62d71195b58160db9789014c04767d4979b503dde9640ec2f84012d7cc8b6edb1cb569a082d0b98256d6be645ad9422a906421c3e0fa3f5356058367d4965db17335014b6b6821e7c23f7904012d7c9032290b6ed8b5cdb35b2845520c848ab1837041b7a09fd04ff8281414160da706d1836541ba20c6106348318c18da0b87065c8370c13e60b2505a282d1c16960c5705298374c106a0837042609c2876df1485edaa2bf482d47b1c47ac75cf05c582eac175a0bb106a51f48eadad5200b3a6048166efbc2c71d85f1ec8120ea7ae05b168b09306c5b34921d8ae17cb0bb8418504b42daa7ae05b16835404216b5315c5886a7e081b64c4c0782162d9d5159b66092610382ed675a0ec470350e3ee59d7a240b22d5705b2ff769242f95c581624254d94658233411a608d905fd8300c17fa0c07046082fc41a5a0c1d04a9835ad736c8554f3056231c6e2bc62af4762f6769dc42da82afc15be0ae1057282bac1a720d3b06c3b080f036202706ec820b41b8a083306dd8371c132e099904cf8269413da0dc904c68250c1b7e08070531829ac14ca0a7106a3835dc1a4a0d3306978354c1aaa0805052c8349c124e0d2b04048204c102a081906ba8200c102e0d290691820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C2 := by
  apply Bridge.chamber C2 (fun a _q r => 2*r-a-1) 3 dom extra bodyF singles pairs
    bounds2 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C2 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family2

/- Family 3. a>=4 and r=2 and q>=1. The membership period is 3q times 2a plus 2r-a-1. -/
namespace Family3

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-4))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-2)))) (.ge (.add (.mul (-1) (.var 2)) (.con 2))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j-1), G (a-t-1), O [A [G i, G (-i)], G (j-1), G (t-1)],
         O [G (a-t-2), A [G i, G (-i)], A [G (-2*i+j), G (q-j-2)]]],
      A [A [G (-q+j), G (q-j)], G (r-t)],
      A [A [G (-q+j-1), G (3*q-j-1)], G (-t+1),
         O [A [G (t-1), G (-t+1)], A [G (-q+j-1), G (q-j+1)],
            A [G (-3*q+j+1), G (3*q-j-1)], G (q+2*i-j),
            A [A [G (-3*q+j+3), G (3*q-j-3)], G (-q+i+2)],
            A [A [G (-3*q+j+2), G (3*q-j-2)], G (-q+2*i+1), G (q-2)],
            A [O [A [G (-3*q+j+3), G (3*q-j-3)], A [G (-3*q+j+5), G (3*q-j-5)]],
               G (-q+i+3), A [G (q-2*s-1), G (-q+2*s+1)], G (q-5)]]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,0,a-1), (0,0,0,q-1,a-1), (0,0,0,q,0), (1,0,0,q+1,0),
   (1,0,0,q-1,a-1), (1,1,0,q-1,a-1), (0,1,0,0,a-1), (1,0,0,0,0), (0,1,0,q-1,a-1),
   (0,1,0,-2*q+j+1,a-1), (0,1,-s+i+1,-2*q+j+1,a-1), (0,1,-s+i+1,-2*s+2*i+2,a-1)]

def script0 : Script := ⟨8,6,178,0x6dc2c6f70bb863ff9690b95,
  0xe807020d8416c82d705e5eafa8e9296be3b636b8cecccdce37087382e106f60c9c15b82b905760de4108821416196a856d7e343639624640989094963b487e09141ad8250536ea4a6a95c1de5e9ee8425641767778a00976c4c6c92c1652e2e9a2e579943b34a5c2f34b54c07689794b8675e0cbec0c32a10a0a4a940255c104820f0494989d3c221d959da068a0a8b230917181947082224268a10383c411020041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,214,0xce0196cb177dc853958d285dcaa0392c53e26e9475482011009201a489139730,
  0x288153838705860e7415e83a9065e0bcc1ae83a7068a0e8c1a883a507060e6419d8395050e0c541cb82fd07220c241c9821506420da41cd8373778ba18f8cc2baa4a3280a0824108821307133f5468a09462380c1038285070a08041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,533,0x6e035c1803c506523293a90e2872831f5899bda59237d17b1bd85ecef65646b2559259511c78dc46eedcf892ca8b1072a1b588dd46e63811b1b3b46cadd4c3f6213142b591eec0d30fa829671b4b569304540baa95a9b195599bb2636a98b76cc71043a18d478c285c1fac17d4e8820b2d89302873eb629f17d30635f441860de06fd3e6881441000002003a1a208103ee1e406403401880cc76e04fe0c218f0c83c051340c6067a2618acd99259365e4c0c9e2ec9258b9248d2549289794bce5e6d041714cf067ab435a1e76e2ce167c8f647e3a41c23a98c1260aa9fd8eee2c9414a614297805336d4a56d2eebbf5f244fa22ef0889abbc6289730,
  0x1990259410c20c710429831dc18ea0c11042e831cc10b60c79058682c4418de0831042482e6c161e08b30457822d0b6e68480c4611bb111e16416b33178613a3d68da1164240b4570605a16e378bc310ca139ec3b98c9b461685c120311bc751dc101486219426401982d3c15fa0b42d11640c3f0f1d0061a86cea0364d942c81862190b7090ae2c8624a30240932523665a328d42e16c571658574dcf844350c82d0a4ac12e58b22d0ae159665c2e0ce34665a20c02d0a45460cb4651985c1685218064cc39e590c14a0b43089640c07821f8781ec1ad40b2e88ae2d0b706462593310a0701d86e49b382ccc0e1c0761b856185915c5a16dd573a0a654320b42e8bc9224093251cb65c330a43c0f60c3003416da0b6905b283043a4ca86a170521f879058937e09c104e18245c10aa0b6b048c82454125e0bf104538228c117a0beefb12ed9114464638e0c4915c5b171cad6046bf92e294400e84c450a20c116460ba2f386d731cb5a560d966cda47745c70a248b4515ace525c53229af22d2b670b348c83df1245674b5811aff1003a133f80c0bc288a429b84d7b1eb5a560d966cd246656583144189e09324d4590e1b85c113114449152ca728a5100a22e8bce1bf8d72d64ba564516645a46e3168a6265941c50dfc4e4c84701c11104608284162e089b058c822541642092cbd9144584896192597b2688a22c3c482e384e29ca28ad6918a659b5e958c60216588e9865ef7c09a25c8c22859b46e42ad3bb047832143100c04812b92d1b4ad3352d53562e314289642a30c2b5a17c60186235f622368dc69dc9760190902806279c071c340e212597b22c8a269d686d67124c382f6aca74c40dbb704b918450b495816352b5b4b30d0fc14691c4751e6b1ff7f9be080250a0180681e6edbc6f4210889c18d8964592721ca81a05812032806729c6e1d46b2b8a48721e1757d802101486614462604b2f70e1162eafa450a428c3a4d93ec2402ce8c4333070716451c48086219822f8c13890841f0092c4593e451362c40823cc18621914ce038d7e869a7144191705e725f67dc246c8970608c228272619f30b04117c615f97d7d1a77248c0642406027679a0260952288bf2fd3f61404a0d0311db07b9f28616d3a52b14cb3495fd6e461178511efab5edd360f71c695a4ab69d2598b595676fdd71485e1443811051a481266015c589682cc423105f382ad417c60a2505eb82aa417a609df05e88286417960a9d05e3827ac178a0a0d05e0829e4176609f505da82a1417720a0105dd82a44177e0807057382d6c14c60bd5057982f3414de0bc90409823e4110e09a105ec82654179e098905e1826b416c6097105db825f4177a0803040a826d1b8d3bb00c8500c04812b8ed23524aaf646930451100a0809047b8220c110a08f5057a820041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,864,0xe5872a3ad1dc0c9964c74b13b0d1439444ee2763030c9064b6321538a99cdb7128b122c526a93621093d6b815cbba8dd487f83fb1fedd40954fe745c2d3d6a17567f5bfc2c4b00abca5e41fd57e89b1adbecc8b6eb319335b3d62149293317b04532b195888a044f227114a224ed576044a624cee188bbb45da4b3859cbbae25911155d4471db511f896bb755a8ad656aa9f15bf60db065226935488b98dcaa931730,
  0x6c0046783bec1dba0f0f073ddef76084225e9ac5e18854e56d505368388c1df42cdcde00835c1c260e7989677b20512205924d17aeecb63cf33fe8617609ac705afebd697016670bc358548d2f4ef03c1ecd871d8216861c203b02f5c1291d9a97e0e9d11a2e881783c4f14b8ee9099f05816eb212f5be345ce35bd702f0c44684166861760816eb1616b348da54bd994e53bad6278a5f174ecd7196d4e0d5d074a83bfe79890d38bec3be0d685613b06dfb4a113936c4423def7ddf360df832da09e2707f1af0919c864f930ce35841a46a09c1e93b70520f70de93ddd219dc77208039c39f2ca466e1bb84186e55a96a21204bb8c2e9fe530d6f01328fbca3ca1286554d5434b078e276a823c130e0cb3dca767dd8390e97ac71785415347b751eb5ad8093fc153b069f27b87c330b8547d2085888cfb06d9a4ec614bb5a509cf770d9da00cb2ad4a17dc76d0842208d886b0784812be5948482a0b04830cfb103d276b0a01841b38640f6bd80100d06e68367c1ad20d63069a8385c1a4b2fcb61cf9065dcbf2d8613e3409ee7bdf00ab480a2348f05dd83aac1681a1d841e4b04cccbf2d864be6998c3cb72bc486e33101d1b61c690942b093a5061c3166998c30ff3cc1f08ccc9f25c9c1fc4e7a1c0781ee4591af2bc2a6b5ad82f248381d8c0ade83abc10160d53065cd84cccbf2d0b3a41c060cc506678331c1cae278fc1c5b06328317418a20cb3073982f9c188e0e7505f882fec17e60e644f62f976604b998eab7a3fec24e624375482e1c17220b8905be82c74164e0b1f074082dcc1d1e0b13055982af4156a0e9b073f82aa416120e37074f838ac1d060a59052e83959d2808346e0e21073dc9cb40c8d134cd4ccf0825c3f1fc9e270764104a0826ac1216090d048a8259c120208943d8fa138406a0837071e8219c10373703c10cdb351ef32c5f2ecb02b46c1cc186233101068d82d02842b09d24e912906421091bb46c004c102a0e3f074e838b41ca2097504bb825fc13a20e43040c8209c1d5a082d0750820cc1d320807040b8225c1bfa096b0700827541c0a0dfb045082024114608ab070a83864100609ed0718838cc100a0dff06fc820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C3 := by
  apply Bridge.chamber C3 (fun a _q r => 2*r-a-1) 3 dom extra bodyF singles pairs
    bounds3 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C3 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family3

/- Family 4. a>=5 and 2r=a+1 and q>=1. The membership period is 3q times 2a plus 0. -/
namespace Family4

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-5))))
    (.conj (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-1))))
      (.ge (.add (.add (.var 0) (.mul (-2) (.var 2))) (.con 1))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.con 0)

def bodyF : Form :=
  O [A [A [G j, G (q-j-1)], A [G t, G (a-t-1)],
         O [A [G i, G (-i)], G (-q+i-3), G (j-1), G (t-1)],
         O [A [G i, G (-i)], A [G (-i+j-1), G (q-j-2)], G (a-t-2)],
         O [G (-i+j), G (a-r-t+1)], O [G (-i+j+1), G (a-r-t)]],
      A [A [G (-q+j), G (q-j)], G (r-t), O [G (r-t-1), G (q-i+1)]],
      A [A [G (-q+j-1), G (3*q-j-1)], A [G t, G (r-t-1)],
         O [A [G (-r+t+1), G (r-t-1)],
            A [O [G (q+i-j+1), A [G (-2*q+j), G (q+i-j+2), G (i-1)],
                  A [A [G (-3*q+j+3), G (3*q-j-3)], G (-2*q+i+6), G (q-4)],
                  A [A [G (-3*q+j+2), G (3*q-j-2)], G (-q+i+2), G (q-3)],
                  A [G (-3*q+j+1), G (3*q-j-1)]], G (-r+t+2)],
            A [G (2*q-j+1), G (q+i-j), G (t-1)], G (q+i-j-1),
            A [G (-2*q+j-2), G (q+i-j)],
            A [G (-2*q+j-1), G (q+i-j+1), G (-r+t+3), G (t-1)],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (-q+i), G (-r+t+3), G (t-1)],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (q-2), G (-q+i-2), A [G (r-3), G (-r+3)],
               G (-2*q+i+1)],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (q-2), G (-2*q+i+2), G (-r+t+4), G (t-1)]]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (1,0,0,0,0), (1,0,0,q,0), (0,1,0,0,a-1), (1,0,0,2*q,r-1),
   (0,1,0,q-1,a-1), (1,0,0,q-1,a-1), (1,1,0,q-1,a-1), (0,0,0,0,-2*r+t+1),
   (0,1,0,-2*q+j,r+t+1), (0,1,0,-2*q+j+1,2*t+2), (0,1,-q+i-1,q-2,2*r-2),
   (0,1,-q+i+1,-2*q+j,r+t+1), (0,1,2*i-j,2*i-j+1,2*r-2),
   (0,1,-q-2*r+i+2*t+7,-2*q-r+j+t+3,2*r-2)]

def script0 : Script := ⟨9,6,267,0x3240bc85e62f425992c8960ffe5a42e54878feb7f8c45d593111,
  0x1ba05bf060d052f05c90537053b053d060f05cd0541061105d10543061305270545052a9352295d2ea8d0482a682fd51bb12aa949c67ac16bc1814141c142416c366121608220828160c86c3c5a3039c83e417e4180412f438117cc008140b0642cbe5e86068522a158b0e0711d01821b0e0743d0a84c205027129bcda22321ac78920c0e099a0c16081e0bfdfc2a0e06828b9f6a77fbf854a30e2543493044c02410041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,4,261,0x50de87142da17248913919c8ced61f0c5730,
  0xda04e305ff0507060304fd0605060b060103820705c290c47643b1f6fc7f33de6fd5b36978e061399aaf9589101c100c12f4104c17d410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,690,0xd405dcaee3770bbaddd2ee79c0ce0dd72eb78a1b9ee6c6ff575dbad5e72e7373ab9dde6eff72c796453829bfbd8965cb2a9a52bb95ccadf4012b1c1d5357403206903c87a44121f911cb065b92c29624b769ad5bdadf56f2f1b78abc5de32b7f8f1ad946f237b9c9bc4646b8019d1cece48661d2eb415bef9f812f897dcbf25fd2fd97d4bfe6012ed3e31f20f8a0c69739ef8f800c306161470a709abf25b21ef8f7b7e4037a86cfca9854c2261330b986d0d2e0a0dd06e51c403e00100f206d0510ab40e424c348106082868c2060ff3b881acee406f0508289ecc62c3159bacd99259365c9614bea1052ea834c9e2ec9258b9248c62f327292d4a09e24f397a05fe2fe32f8bf05f665c32b98d847c5c512799e0cf45c42e35a1ad0f3b71670b3e47b23f1d20e10cc17411e8544533827f4ce8a1858e2c8b42da267763a81d3c9724ba7136d59428a664bb6ef25cdc049592849421b4d00d81c2fe97853a59cd2b2227ceee7a4445e26b14458a44be27f730,
  (chunk 6812 0x69e6829d547cbcfe9b24692249c8a43ad3b8ef832870914da314044170316a92b1b8401184947cbd403fa469224990e441134697b4a3c0681cb4e06790268d46f79a5d97285216d0284a7b50258ea388ec9e2106d1f6a378aa1a8906415040c3e8de369084d93946092b4ae2c01aa3a3b094392e4c5071d84a14270a0298a27c9fa7d896270a8ea75495214ed3ccf841498278a32c2d085a18368fc29ecd1be0c3bacf1f46d2129d9fcd2748d9310c2564c935268385a9fb38fc349d2364c43084bbd2202786169fe9d8169e3f0d2310ef308d919658f8e9c7a403675a0da9eafee0a0e9625c9843f140341703014052154ad2ac3b0f4390dc4b1344f1242f0a9a26a8e4610e863bce64a0cf42d1becaaceb44f57f705074b93087e5a8a01a0a02e0608b60d9b68ebc7cfdc7964888a0d2748270b8c4060c2070268d632aaa579625b976a9a6e9cac2abab2afab6ae214da2b8fc3d8a728503258eb7809c3bc9a3c4d91f4ea1b67b2109560313a0304319a08d905d98234c176e096ee796b0cbb8260c176a097d05dc835945c6c18cfc18469870ac2e752284c1726d2b841eb25dcd8930c23107bbb062314ac31104593c3094258995340014cd33a6a0621892270b6fd080eb05e180911045938188c2389262522f999e1df78661a31871af0cf068287d1ed7a8181ec400c266afc7a7d5f210c4e16c2f11045a4265330cd32904330d188633eef68341419e200315ecc95f0842285e2509900cd06719865181585816601a54ce330ca10f7c330d4c8268341408422830178582b0b22d3fcffca2f83e35220c584611c48124c67bdf21ea63a48cd330ca1a278a42a1886340100be83c99c3d8eb33c56661944222a961986852068280602f11045938656aef40d14ae20fa0ebaaef03c13258f213ba83a8563b8311003a545c8258c14dd796ed0708dcb77591b15b0de368fa3f4813d1886998439d38fe40778c4348c20e04415b9745e9d76c1b66f107113a4ea3f0e236852008374e734f57f705074b93096a1f8a0280682e0608809052a82b6416ba0ced052482b3416a20ce5051e82b04168a0ce1051882ad416720cdd051282aa4165a0cdb050c82a7416420cd904028205412ce08bd054382c2c171e0ce3054982c5c17360cdf04b4822fc1176096506799e2301f8831c46d0e00c100e081305ce820041
  0x58604458332c11560d2704cd8265418be099906c683164199a0bcb047c823fc133e0bef05f9823f411b608de38dd375becf5583603ce68061743c74d3e4f9d843d19f3258b7788417880f5bd8f75e01f5e2f45dd53d508364330ca334ceb1296a643c0e0320cc3477c6c037699cf4194660616059a501bd1155d8f38801abd77687c190701cca435fe7fd06061e07b34831dc6f1c6e97d9eab00d00c2e81d5f31e07933e6298600980421144a1583e11c2f101ec7baea328cc9ade90f2540e0320cc3477d499a67400204bf0107cf58681d0641b07101c0929ca8831231a08a4378e35dbec3b9a1113c625358238bec683c7738f03a8ef4d585618b30a09a3066298445b0c21890a1843e1a66a0dafc46238bd516cee180862489c2d8815d0ee3a8f03cd2f4c4a0228ab61de3620d6504838364414de08590418820d418660851061a829a41b320ae9052d4cd398a6cc07d755dd79b99b06f17cacac8360831b46f1c60a310c2348d3352318b6b9ba3e0fa3f596fcce8baaeebcc629eafee0c1759591179a76399c6c0fe6118863195044991619813c420c03a89bbadec820e22dcb85cb0d715ca29b5ad1b6e3c8a2d8b9022349d20ba453101808cc20681cb4c26081d49765797212846328d65892a34b5ca13f0a726c99368853d8eab76dc09585ad7182b46e18f228b60d27486f0b8c4060c20681cb4c267525d95e5c84a118424290e328d6dfb82d7284fc29c9b264dd3d0e8390da216e2366dc3b025922de60754531e0340e5a613469198452bcb91946af34b16fdc010130519f8539b442da07b04612516715b26e109410da3ea574e0581a298f228b44c4348220b8c20601a07026752578ca58b7ee0a1ed73f0da3d8ec364ea8d02008c24a0a817f259a2cde3a0e6388dc588120745033c0f1a241bc2ea41d214baf34b837dae781e87ca0050da053dba6c9d9424923e92e369086688a1a471f46f25c6d21044731d9da79a0a4c1b344495430fa420de368e7809c746298f228b5ad1b607d74c97268220b8d2b688ba437830620da0d0396984c613a92ecb92c4af21c1f20c1b1ac656b942539ec7e1c86ea00741e0429b442563251c16c84610468751b2761db2447212b076248918ec370d90c4ac531e4516b5a31b844171a4e9030620340e04013184ea4272c4af1946d3d846125ae441ec7e1b47)⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1490,0x60e7931cd0be84ed9d05681ec45416a0c36f1ca4f4e7a93d5d04f6e14349a3d24e9227a2a03a81d40aa1b50eba2dd0f7f1849c240e4872750b15f61289803ff1fd0fe494c49447a125892e4921fe0fec7fad8b6ca5b46da0d726bcb5e9af64aa46e23cd17049a24ca282daf6d65a7ad4117cff16bf229a0144392395992cc0b6bbfa14e96f247029bc0d203f62a6f6b6b1bd8dee29c947c9ec520b15c0f5792da126bd885290def226c67efd4b6622d4e21d84ec0563c4a55a4af2568aad156aab379bc45e22ced17693baddd512c8924495651115888bd05e42ed976d44b9dc6ad456b581ec0760aa4a526e91b48eb02580a92f601b995226935488b98dcaa931730,
  (chunk 5712 0x71b036c508610e0846090b4e3746cd96a8e9eaa7586b4a0b87cd83374726eb0d34a97bd18196be00c0578d83568ef71c438e6fc29df3c566c188320b64ec95534bc98531a590e9760d89bd379af55ebba969c175d50582aef65e83be78acd8310644845d880c421820a93bb622f4086116188388e11f6a01602e0a5b4b70205b586b6551aa60b0cb02f0700c2f39c937e714e303206244e1c1b7504e39c806e0cc5562b5369acfde50700b6b082f0582cc09922920eacd95b2f776ef5582db57ab05e32ff7881502b3156aeba9902925f8c0950525feb9d74328526ef97e1165edadde2ff780b6aee5945faf0827ba608812301afebfc8db7b70524ca0432408ee9d95b2f7781396dadf6dca4981306610131212763f09b1342968a0d8d823f609458363a09028240e09078242a090c820a014d73ae8524c49810e096d4daa0420a8145d30f6d6edd47b680a90a21742777012daa0420a2e98eb2a8b4f1a0c41a83ed607b576a6c5d97b6a641151e30365b577547b68b280d217a8c84d0adda41883d0817fabe5f8a4d73b6e0a41382004409180d7f5fe9589c15970568415ab0568c15b1056d410540aecad97b576a6baa2d2da640f194941883d0817fabe5f891f8827e60da1834e2094a8256e095c82790f2c207f61ab703e63a112ebdd8ba4ced9e0b698d3c135082d360d886815b99db1dba41992c1645058f4164f06b54169706b8c168906bec169306a64168f06e441027069e41a7706b941711040cc1acb040b41acf040dd4e0343e6c1dd51a7658178d815e2c5841a730460c1af7046141b117504302c05e2ac45862102b6b0d881162183106b160800d81a095b98bd8b0880fc1f06acd06be41b5d06b4416310404c101506d7c100506b6c101906dcc10070405c1463069bc10c704cbc1a6b069a4146d051bc1477051f4148106abc133904cec134304d24134d0434410090434c10db0438410e506a441a930400c1a75069b41a67040041
  0x546028560abd835660a14828320a108284e0ab68285a0abe82ad60a7d836820a7e82b1a0d6382a0e0a8882a120a8b82a360aa15450ad6c1b2f049a934843f209202430aa3db442f51909a15bb8832d5a0f420640bfd5f2925fa85b6837a609e3828b60a078211424da9b54138265d98f6320b6182d02feb5e6c4d8c46090b49696e3d6b12a24eea4ebf90701c1b0f6180780d897f2ec596b2ad818b8663b06b741a9552edadff1c238c6fd4701b632c5e029803ecb372aab61ec1836038d81ba1babe57f2ec2546ca06afed5eac0262f9db0b8c0bc1c5ef0600c4cb27c38d5e6fb2306d5612c8dee844eadb25f7c020e6fc59e39ac22c80db180e2ae00f8b760ecc59906d66a2640e8180c605260af30130003baf516228c4b9252581ed693d0220a62b00036c654f01f55623a5986698dff58a1b0d60d5682ffe081b40f61aa554bb6b7900d1babf8250708961c624aa3dfe6817b6b05fd6bcd88465c7ba86acb5954f553ac30dfa8ed82f8d833757caec5fc3ba950cb5fd46157ab05fb1317ccc31d62e099db3c056c2d8db7b8d659b9555aa806dd6c94a9d652c2bf87bd4fddfb7478206ac182f764d962603806116ecfdfa3f5c2bb58176eec6fa9c64c15e6fb5826d5391b25f7ab912efc9cdb3c0e6cec59a89672e5dca9491464cc588af5ea67d45b2163c1d49e4c56012cccd4c7262a84bca86c1de4177105b7c16d70637c1a7d06b2417ab063a418f9063f418f7063c41a9c0e2fc5828b767ecec59a89672724a48a31622bd7a99f5141d262aff6012c9cb99a98ee5dcab2163ea849993d50e4c4bc4929a0ca8831560dc98328a08393960debf8472b569c6b9708e520d4d82e460d3d835481c5e73926fc2d14afc0c6ca5ceaef5e2dd833a134628b5ccb856f2875f47c156eaebe47c4f68bd12836ce0dbd06b6fee7dc3b89716e6dd1ba1702734f59e73c675ce5a594bae0dbe0685ad941a8106a0c19df06a141b2c3e6c18ab1a61885789)⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C4 := by
  apply Bridge.chamber C4 (fun _a _q _r => 0) 3 dom extra bodyF singles pairs
    bounds4 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C4 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family4

/- Family 5. a>=6 and 2r<=a and 3<=r and q>=1. The membership period is 3q times 2a plus 2r-a-1. -/
namespace Family5

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-6))))
    (.conj (.ge (.add (.var 0) (.mul (-2) (.var 2))))
    (.conj (.ge (.add (.var 2) (.con (-3)))) (.ge (.add (.var 1) (.con (-1)))))))

def extra : Term := (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [A [G j, G (q-j-1)], A [G t, G (a-t-1)], O [A [G i, G (-i)], G (j-1), G (t-1)],
         O [A [G i, G (-i)], A [G (-i+j-1), G (q-j-2)], G (a-t-2)],
         O [G (-i+j), G (a-r-t+1)], O [G (-i+j+1), G (a-r-t)]],
      A [A [G (-q+j), G (q-j)], G (r-t)],
      A [A [G (-q+j-1), G (3*q-j-1)], A [G t, G (r-t-1)],
         O [A [G (-r+t+1), G (r-t-1)],
            A [O [G (q+i-j+1), A [G (-2*q+j), G (q+i-j+2), G (i-1)],
                  A [A [G (-3*q+j+3), G (3*q-j-3)], G (-2*q+i+6), G (q-4)],
                  A [A [G (-3*q+j+2), G (3*q-j-2)], G (-q+i+2), G (q-3)],
                  A [G (-3*q+j+1), G (3*q-j-1)]], G (-r+t+2)],
            A [G (2*q-j), G (q+i-j), G (t-1)], G (q+i-j-1), A [G (-2*q+j-1), G (q+i-j)],
            A [G (-2*q+j-1), G (q+i-j+1), G (-r+t+3), G (t-1)],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (-q+i), G (-r+t+3), G (t-1)],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (q-2), G (-q+i-1), A [G (r-3), G (-r+3)]],
            A [A [G (-3*q+j+1), G (3*q-j-1)], G (q-2), G (-2*q+i+2), G (-r+t+4),
               O [G (t-1), A [G (q-3), G (r-4)]]]]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (1,0,0,0,0), (1,0,0,q,0), (0,0,0,0,a-1), (0,1,0,0,a-1),
   (1,0,0,2*q,r-1), (0,0,0,q-1,a-1), (0,1,0,q-1,a-1), (1,0,0,q-1,a-1), (1,1,0,q-1,a-1),
   (0,0,0,0,-2*r+t+1), (0,1,0,-2*q+j+1,a-1), (0,1,-q+i,-2*q+j,a-1),
   (0,1,-q+i+1,-2*q+j,a-r+t+2), (0,1,-q-2*r+i+2*t+7,-2*q-r+j+t+3,a-1)]

def script0 : Script := ⟨9,6,258,0x6481790bcdc50ffe5a42e5487843d,
  0x4e817f4189c180417fc14a414941522954f0474454a25934a04fb89cce46e379be97191082d6830f820883082f446241a0e40a0300350a04e6e36424cc670fd2148a8566f082d8540c1a8544a373846bc361d0c43c2d0a8d10894522db2111e9048b6c2225aed84442d1a8548245b6291ed742a311cda0c2c168bce010381e32032fc160d07068502a1631090b860326308110904cc2101c0f0818023e9e208f2f9049c8299821c113fc4a1049044305fb05f905f70409040f041884044305a0c110c148204430041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,6,274,0x3c5d14705027b7105d12e8d50fa883931d4e2a313957b6527525804900c80050b4912271551730,
  0xda04fb061b0505061d05e704df06030409060105e3056305d7059f05f904e30985208fc6d8cfb7fc00c4608a08826682fe826c83048269830782f98308820382d583058209825f82e6831182b6830282bc830382c2830682da830f82e08310820a82c882fd825e821c85c305a290c4600c101417d410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,682,0xda869a30d5b68bae5d6af3979abcccb565ad2d7969cb2e5a14dda6e4aea5772b895ced224112b3959680640d20790f4882447224960cb725852c4961cb765bd5b7adc5f2eb631b58db314b8111efe905e2682d672e08569ba61918aaa7063a8159be10752298f922ea801a661d2eb415bef9f44fbf7d1cbee5f32fc97f4bf65ff3009769f18f8f4310634b9cf7c7bf874c3a30a385384d5f86fc97d2a19837df9530a9864c341b47bd39c9cf400801da11001433a1b042c841103a10103601c105af663c0c15c0b0060a2718b0c566eb92cba89d432583278bb24962e492318be464e5872b8c0545665c2e299e0cf45bf2e248a6d0d6879dbda0c59c2cf91ec8fc7483841198e2473a38a7541b3cd146883671a14bbc5e2304982933827f4ce8a1858e2c8b42da267763a81d3c9724ba71375cba9ebdd5ed4a61428a669596d53741fd70088049614a165af9d344f9e6cf4c88bc4d6288b2357f2b255b912f89fbca9e57730,
  (chunk 7768 0xc4262128b85ab4a287d258991b483252040802309259a5284a0c9023088219818813bb312d9766860aa204ba7e8b8184d13d7757f07149b2ab1ac22b1bc7107dd88facc6e6bc41e08801705c426366c7a36c4a325294ebd348eb3b8fb3d4c2360ef3c28e60bbaf365bfaff83a6bc2e611a428d3768c235c258c13bb312d9214c40aa204b8c206134348d39fa68a093d775bb5e54941ebcac5705c62b90e1cb1e150889e28ca9248871f46f1b6c8252040802309259a52842408c21984115d84c0e56945c044258348d104c04a41c0e4b9079a08852a309825a2ea481e05795e979d061c6b84eecd8a122576a7d0aa204ba68a093d774184d1bb5e54907107af2b1801705c6083664387026278a32a49221e5294ebdb0cfb3d46fae6c4a30eb3b8d83bcf0a3981d315c0211040118492a52142d0d051ca709ba739b646ba8ae1a822bb088ed3bc26072b494a53af60080abf3ecf536484b02c2360e98042008c249529090a1b394e139cdc36e45a1ec11f46d56eb4115d84c0e56923d1b010fa420db60d2323130129070392e5096265d520c2129159a9045771cc081104c0e04a104a529d7b53c011c550119f67a91c6c9d2451b04348874eb3b01c80a0680c840949491a89258997547d20c6d22dfb8320c60621a6ed1846bc96c1b36d25294ebd8263c8f6a1a8a363ecf53aa8e310d23b8e93c0c2360b96ee896b0cbb82f0413060bd704be82f6c140101a3c18c4e90c10d72779076d024771d05216830147c7606d1fc20de38baced4faffc7d1ac611727aeeaf2dcb9e9bb82bfa92d9d6283ae2b95191dc750404c1485a0c205dd79ac1fc7f8821b47d9261809dd90742a0607bb10cd6559c2cbbb72e7b7eb8b66838c785e275eb2ace7f9ca2f1bc7d6e5cfad46b7e9ea92bf8db5836641468ff26ebcd6283c56b82e2b904505c771d41012052168300d03813041014af2c51545d6902108531404b1324a1065595949b017209344dd240cb18320c80310c011d08fe40188600a334177e08d905ea8234c17b20adcba2f4ee36cde20e1c7e76c6d20820110585833d4150e0cf105cd833b4162e0ce905c78316c12d208bf056c8340c16ba0d010524833e4159a0cf705a8833cc14aa0c63051e833bc15820ceb05a28339c14620ce305908334c153a0cd5050c8335c165a0cd905548336c144a0cdd059c8337c156a0ce1040182014102a08842409a170410c44a5818ac2bc942cc96fb99e1c03822489c2a0e2633e4f73f41f85e684bf558ea3c4b8208881708c244b6fb99e61fb7cccf11e5e104440b84013052e4c2258a81a0b4180a02978e569465088a26344d48a0c231ca00904b3822ec117a096505ce820041
  0x3640d7d05dc82d84109a0c6f041a8300410720d7705de82da41b42d7bf41aae937be8718d6cb957e5a16bdb2630355d5977dcfc9ebbb58a923a7f9cad0b5ed94f54906abaac6fb1697261554546485af40301405310c471244d14a0d13bce390e851334d1354dcc431aba880710a018bca0cbe43fbd1f20d4370e212338ca3324db9477362489c2a18d5d0e2f705f7adee66df03d54c661957b0ef705bc51f9318ca7d8cc122f00efc0e32e8f6f70f53005efb088ea55e31f9ab07a06e988d6e830fcc431af2bceba7c633830cc1c47a0f5f2b70ca1dccd33875976101e039968310ccd87f5d41919dca1e8f43bd4d16068188761e4ca3c07835d18d770e23bbcf77dc170dbe1a198f45e37807ef83de8341b5287a188761e4ca68370e24d0773ba9730315dfa310d0ab69b16839886357571bf038dd03dbdcfd198179a1755d776dd8245bb2e4c03c19a3a994fdbf2678f52f1e0fc71310c67c5f27c2337bc753287a1e079334ce83a5a976110f4330e4310d43784e4e93d063c6218c38becf73ee3d05e67dd32f5ba1fbe2f93e0f78ea650f03c99a674b7074b50887a198721886a1bc272749e832513853312ba83a0f1e4ce1d4ca8c85892261895d41d078f2670ea653e62c4611e5d96ccd1e0ca1d5f312fc5743d8e372cc5503dd738a2178897355e2288cfb52e3d13a7df8ae87a1ec717daa07b8421204d0bee41c223f15d0f638cc4f70a217dbb57896fb4c83d0f0fdf11d4781e69e99e0e0eeda0f4310c833a687cc42885d6e8874c061505615c58310c6aea0e8360f7e0793387b1d5f57eccf92ee21e9f97d8ca164cc16a9d392653883198fa1941a2c312ba330717eae0342df15eada6c5a1a2288c241894abee6787310c6ae871b79ee7ea0f0bcd033aae986a9328517c9f90fc7aabdf733e639784bb74d8922707a3898d6e3dcfc05e3ddbb3019a653f23d5b72f3ee6794104447502e081f8e2633e5199943d19a674cd2e8776d062190674c911244e1503d310c67e9ee108483402f97eae0b83f7c8ca334ce976660eeda0c4320ce99381b870f2034b5334e545b62d7310c6ade2f5fc5d97685af175751f2fe38b73692eebcc90ff9a46b984446fb56d0ac12d4cd39516d606ad1b2ebb8ba825c97f5e507266218d15d615b45e0fda35c2ff690b5b9745e9dc1bed4b41b6ac0c606a7f9ca34b4d3d5253741c9d96b72e8bd3b9684fcdb0349ebbb69a9283a69100500c0570fc3b0f1a868984652e4c2558a8280b4180e96a669ca8b685780d57621b96ee3f9a0c4b2c304eecc4b670551025c68baf590309a1a8dc8386159e44c69fe728beb64f5495fc9e28ca924ab1ade2b1bc1f08ab8af107822025)⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1412,0x3a0ee1bdb07425422a0f509c74e3a1ca750c155e12ebc63ff1fd0fe5afa4258bb8ff07f63fd6dcb5c9b66db46dab68db485172552d4dfd28f345c1268a0650445ba28169eb50ac222f88f4feb6bf11f0a7047344e90e56d8b6b20fb67c9aa4d48112fa97d6bec29da49caeedc1708383efd857622b11548a8b7222dbb01ddeef089944a624eee15692b45568ab5559c45dda2aca775bbaa258b27888aac5db2f1c76d44855a8ad656aa9f15beae0763d226935488b98dcaa931730,
  (chunk 4828 0x14a0c9d8320e0c5a8328a0ca9832a20cab832960d1f8301e0be5830c20c7b8304e96c0c82a1017030b2c0e08d2ca5d05609c0c0d5c2a8d6aad35a2c1d82abd57279535a6d34a6a4e80653da7a4edaa5576684cb98b42aac581062726741a91067841b247fd0282e06159ab3c13a5b0460ac0c1903e0d2614e22ac882c05b648ffa0440a0bc170c2c94a2ab58db1d52aa4d89a4c06c1f08ea3947a9f98ab140681ed1ab1f46425843b081385388a09e16047a08a52246c882c05b648ffa0440a0bc172b40506bfc140c81c1a031101801083820b0168243c87d10221ad74d01782c05c26a1d8c2c9636a5549b13614c558a1411c24d8b6714f59bb030e12825d28aad62eba5194d49151151aa815f1819b749acdec4338680cfd282534a2928cd3e828d20a358345a0a234490aa14164cc9c104408a118a0974a421abcc1add04a141a2f04a941a63069941098136b9d1aa7f502c39b7a516219fb37606c99938faef06b6c16090584c161b058541621058941695069bc13186d0126db0c03550010a36181f295ac80f54c51d0a013c270953f054dc153b069455607c0f42198c3686d8db84ea3a2cd7c1aa104fd41a9f054841a9d056dc1a9b0407d2401b0c09c1a99040cc1aed040b41af5069dc137d04dd41379068c41573055f41585055fc158b0563c1af104eb4156f069e4132504c9c132d04ccc1337053741a2b04c6c14e7053bc14e9053d414f9069541a3875eaa83e07a10c2707a710404c1015069d4101906a341afd0400c10170689413bb04ef413c304f2413cd0433410cf0435410db0437c1a8f0401410070430c13b10689c1009068a41a23040041
  0x28204c541a47041454b04009a202382e060b4e82e560d7182d3e0b5482d620b5582d6e0b5d835ee0b71820a41557528261a297482086b9d740480a4138208e08ad3d73ae80901482704120c4022b4c0a2a58260400a41517e2825d4618aa46088a09752fa5f813829040098bb97804a468988f62584a89d6f8356608fc823f609008240e0905823de093d8356a0d61825920d63820ac5488b1ad4cec88ab1a7206dc11bb040d4103706aac1a5629c455a5b496440d81ab1e0b0eb835b2882270908348208928348a088e83586940a77c1692d001bac40690f02c3ae0d50443c9134a6ce43e2755eaa83303829df001ab4163c165903ae0d417544912c0902ae657168ecdd5b06d54ed0c87a5b21a4047a97f30c1d03b5d0b8174d54ad80e41e2a1b3068f41a8306a1c1b240d4ffa080967ec980daae0feaa833ac961c0803d14ef806cd1e0396802781a0596402c58f05c820ebb0240aae2d15923ff82add260660d41b544b420ba44c8790cb9a4059baa74b63d4bf9860e81dae85c0ba6aa56c0b80f0e5570660b97359baa60e1745725c00e574d541a182ce8d579b6784e894a60e7dcc8a0360f81ed93035592c3d8f11c3668e51ea8213853be03ae13c2c08f4110f244d291230faca59c0c16746abcdb3c2744a53073ee6533ce8236a928ab1b834c28ac822f208f38233a0bcc1274bdcfb990ae9a0ba382e820ba8834e60b9a82ef2081b6000695c02cb2166972203b3757ec91ff1ab9e92ae05d21171c185351293d608ed306c03f17e7596633ea7c965ecad9806d04a2ec878756661ac7a90121242c8685e0de2bc5f411820bee82fae0d45835f60c3883)⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C5 := by
  apply Bridge.chamber C5 (fun a _q r => 2*r-a-1) 3 dom extra bodyF singles pairs
    bounds5 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C5 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family5

/- Family 6. a>=6 and 2r>=a+2 and r<=a-2 and q>=1. The membership period is 3q times 2a plus 2r+a-1. -/
namespace Family6

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-6))))
    (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-2))))
    (.conj (.ge (.add (.add (.var 0) (.mul (-1) (.var 2))) (.con (-2))))
    (.ge (.add (.var 1) (.con (-1)))))))

def extra : Term := (.add (.add (.var 0) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [A [G (q-j-1), G j], A [G t, G (a-t-1)],
         O [A [G i, G (-i)], A [G (q-i-j-2), G (j-1)], G (a-t-2)],
         O [G (q-i-j-1), G (r-t)], O [G (q-i-j), G (r-t-1)]],
      A [A [G (-q+j), G (q-j)], G (r-t), O [A [G i, G (-i)], A [G (t-1), G (r-t-1)]]],
      A [A [G (3*q-j-1), G (-q+j-1)], A [G (a-2*r+t+1), G (r-t-1)],
         O [A [G (-r+t+1), G (r-t-1)],
            A [O [G (-3*q+i+j+1), A [G (2*q-j), G (-3*q+i+j+2), G (i-1)],
                  A [A [G (q-j+3), G (-q+j-3)], G (-2*q+i+6), G (q-4)],
                  A [A [G (q-j+2), G (-q+j-2)], G (-q+i+2), G (q-3)],
                  A [G (q-j+1), G (-q+j-1)]], G (-r+t+2)],
            A [G (-2*q+j), G (-3*q+i+j), G (a-2*r+t)], G (-3*q+i+j-1),
            A [G (2*q-j-1), G (-3*q+i+j)],
            A [G (2*q-j-1), G (-3*q+i+j+1), G (-r+t+3), G (a-2*r+t)],
            A [A [G (q-j+1), G (-q+j-1)], G (-q+i), G (-r+t+3), G (a-2*r+t)],
            A [A [G (q-j+1), G (-q+j-1)], G (q-2), G (-q+i-1), A [G (a-r-2), G (-a+r+2)]],
            A [A [G (q-j+1), G (-q+j-1)], G (q-2), G (-2*q+i+2), G (-r+t+4),
               O [G (a-2*r+t), A [G (q-3), G (a-r-3)]]]]],
      A [A [G (-3*q+j), G (3*q-j)], A [G (a-2*r+t+1), G (r-t)], O [G (i-1), G (a-2*r+t)]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (1,-1,0,0,0), (1,-1,0,q,0), (1,-1,0,q,r), (0,0,0,0,a-1),
   (0,1,0,0,a-1), (1,0,0,0,a-1), (0,0,0,2*q,r-1), (0,1,0,2*q,r-1), (1,-1,0,0,a-1),
   (0,0,0,q-1,a-1), (0,1,0,q-1,a-1), (0,1,0,-2*q+i+j,a-r+t+2), (0,1,2*q-j-1,-q+j-1,t+4),
   (0,1,0,-2*q-r+i+j+t+3,a-1), (0,1,-q+i+1,-q+j-1,a-r+t+2),
   (0,1,-q-2*r+i+2*t+7,-q+r+j-t-4,a-1)]

def script0 : Script := ⟨9,6,282,0x8c0b703f87ff2d2172a4a8253bfadfb71295882c3dea5117,
  0x1210263821a8227821b822e180c422163b194cc67080342e180c9aa7980c262078510e65331a0260d0b860326a1e0b820c8208831f902ca1a6dc91e070f462363c9b57ac524f74bb99cee848a3930994d3ac9c020c4e0b85c4e34623521084ab99cee94a23930994d3ac8c260c5e0a220aa20a720c2e09fe0c4a0c463ae70422d188d8e3994ea9553d15aae7b500502c191b888985029330b05a653a9cc722d188d58442231a8c385cf0d4db9a1c9c4fa9546f1503b1de594504140b060be21118c464c06686868ca220d8784a240f9c8e06e35978a4110c1793cc5eb088096182d57181c2a614aa9361a041115c18b4156418ac103c102410041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,6,287,0x5bfced144fb2cb885c48e253651ba8bc05e115189c9cd1293a92ae488004074912271dc9730,
  0xe80511061b0503063505f3057b063d05f7057f05bb06291545a097a748c753c46614f96eafe3bce0c3230bb84c38ea88409d2481208220c1e0c720c060c76080a0b8e0c4a0826099a0ba20c6e0b120c3e0b2a0c420bba0c460b420c4e0806082a0b5a0c2e2d170e0bc4c610c4801c132c184410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,792,0x1802c0060074f1869c345ce37a1a70bcc5fe6e7d7f8b9e628a59f2c995a4aab3c1c3095467869b52c59664b1a59b2d49674ad63d32d8955c88a5b34d78f44af29b72a990e4afa57b21d95fe0e29c32dac1dd6ceb695b5adb63c2f951f1be663cb391a31ad7f0e2f935f38da6467a51c48e2067a73316e2ce874e28d79f1d8c67634739f8cfce4825dd2ea415be49f40fa17b03d85ec542f7c6e2e1eecf583a5bd64e9985284d5f82fc52f09794bc65eb2f4979cbde5ec77a03d01dc0f607903c02f41720760524c16607306b62cc12d8f6c605b01d41b742c0069cf8e90745a211cece7542b0030058005703b80dc0ae01421a10509001d0ccc2161070800110091d04ff87fe039067df107d503981d107483d3ff842907683c0f0878c0e2f6802f430a18753031618ac5bce853759b324b26cb92c4930c9f24b92318bc62c30f9dc5a224a3684ba04900dc85bf2e216f8b8067b33c97acbd45ec91c1944ca024211a9708b725cf2e81990cc463e31e98f06d83871b70e44d9e6883671a164c85de2f11824c149d84eba7e46e232c1968dc065c32b50b0f88760a171f70ec6d0b6899dd8ea2d0525c92e9c4dca450a299b741fbf008803941d724b938074d99be55ce8203034b19588c31e94627ceee894bcd9e90f497a62c3e22f1358a23c99e4eaa35522a9d660ee4788aab9e58f2e797aabd561730,
  (chunk 10500 (chunk 5252 0xecf93a061cd96c4a0e047971f2fc4447491a741f67e537119184e92a601c8888d2308f2769a890200745c42730380ec3f114da101d24693a4652f4dd3a7d9d674122e8bb2f0e48da7da2e3d8fc2d179034210e3dcfd3fcec0601ccae1f088e9bb6eac4b133ecf33bce83acf9bc2202f92c4d309cd129740e0467e03f13c3e5f1d3749d07cc420e84010beb81d71781e27a9d66deaa4a91a027b9e67a721c26f1b6691b07951c6a881bcfb1a0738434721818818231da4dc810a94163a0c0106649966639cde464d4342464a8b22e8c23332c00c764c3a6463abd0f9b78f33cf3cb60f2b6cd23548e182e8bb2f20999ed7b42ca6ddb16ada5471b96edbc6f6e78de399fa250b424178180882389f092f8f8c704bf82e1389926479097b72dc86f232739a0308120a05b96e4920de464e7344d0163a6423ad2147d1c8b9c86e9a028882248a22e8a206ddb66d2b1a67b5ed0b29f96f17b5d56f58db76c5ab69668b7f21639ca471c4b96e43791939cd04a689a9034cca9640e439549dc05dbd63c1103a0f7ca0699b1f8018ec75f31d71e1d267b5ed0b28bb6ddb16ada5a26936f1e9471c2344411445ccd445bb6cda5634cf6bda1654ed00378bdaeab7ac6dbb62d5b4ae231c8e1b228bc1d01c10f949144c0ade3ccf3b84d83cadb354f2238d2100120b0cc46366f232fb1ce681a26a3e525c5514494409165e8ea3a140220ce538c524117a458f03a0857d6b5c5775f583625fc685a76b5b36e5bf7151c209fc1b860a7306dc82e841b6e0b2906d88299c1b560bad06d482cd41b460a5b06ce82ee41b360b4106cb8290c1b160a4f06c982f141b2208050558836b4157a0d9f040982614119a0ad306cc8200c100e081504261841806a1a8b2c4bd2d8321784c3083028c1823241196098105e3820041
    0x235f80c2c0b64c9384594c501583012739c7541b6681ba6fdf670891f07daaa54118501583010fb439360f0410e81a55d2c257d089828192eb4d13a605c17bf518ceb023ef363ec2b1906275181f77da1c9b0782087417a14ab1884afa05e0ce320c4ea2f8c0fbd40fb17535e8a4593ce71a5fd8060661d0348d1829d0b458c4bbd242f0af1909e74060e617aa6a90dd344d038110465d4658617c1b4498746390e60a6a28cc5e0bc2b09c180734308c228b6b5adf47bb2343a50b414fc408e83f4febbd022088e040eb6c06b4d070bbaeeec3661d01054450b7a8fb3f8ba0a745a8f44178e68cc2f0ac270601cd0e2d3a0e94240be63a0ea1248924d1374d00a7ccc20e45c0fce60ee8410043235e381d707b9e27a9d6761db7995228bc205f31d0750c7fa0179032248acfdf38c4dd7c82f344d039a74c6422072eebaf01ad2b6c522d9ccfb3f91142d05400e93e4e841309104505352c622f05e1584e0c03811e7717d795ee7b7a6799f11a579524f91851948535f11904482f6bd6f40733caf2bdcf4a308a2f2bca98c88d2808c22509457b032d704c14222e2322dc393b30c600f83a100435f5ef9d48e4c9364792a4b60c4490246f90794669949a06ee704411445d1133daf68594fcdc6de36ed8b56d2dbee2238e519c973572b37a27362ec3b78f33ced83cadb354f2238d20a7a289c8e082042dbf701045e8f03a06390e7ccb2a205f31d71e99ed7b42ca6ddb16ada5ccc8bc9474470bd72adf30fcdc56fb88e523818e439b1a6e5bb6f1bd7ab2a985e88ea3b205f307c29284a324075c7a250bf31321584f96646446454150946d194347d1e4f881a10871ee53958591364b9de79926761fa7f8bc0c03811e610fbea111d21044d1383a7e14110e5c7c9d0c32f0709f2821fa7299880e93)
  (chunk 5248 0x86e9be3f1c3870ddaf45dc366c6b6cdaa616231c0a7690a8271801820a0a84a1a88a2e312c4bc7103215e333bcbb2e4b53c10db79cc8c1a068c882f0301284f2bcac14cbf3023731a301e09b86e9bf2c1145e1c20cc1fb741c42cc0418523a04e3a831218bc5658db419094181785f90a4d46c54af2b2360f3582f39c95ca45f37a04405a1705fb466ba2cbca63950428bb36d5b4b119ce4a8be6f1b944672905394e0410f03a05d142ed954252366d9f29ce66c620829c0741e07a308ce6b63cd8e52c6410e9938f0c44e034d1ca24b61820581705faa4bc8ce526d28a6a6350cec8354952b56d64741e07fd6211aa6abd683110c46d6f5cd74500fc301061284e14d88d7354d8366aed8c7b1e47c1f6af948350ec330dc399464facd1bc4185861eebc198681ae001f5f1e47b98b61d80360cc390eab2161e87d6103aba0f83b0fae51b0c3e0fb56d881eebc198681ad75578b0e43a834185a1705e6a0f12f43308a8a3f8638d292a54a129ca92c9b3ab8fa6a8826bc2509c1f0a2363cc1c3da012c4d94ec1364d73543c063c0ab0a882180962689d2a5810b0fa3d8f23c4712049ab6aebfaff1f0d81ecd71e4d585871024105c17c33364d30d4bc43a32fb65220bf62209427a8a419b618e3442a955fea77d0a6181e1d4780b82f57d6b5c5775f5837f0d13507e81e11979bf715f28661b9a61aa24315147f104441284fcdd4952aa9d5e531403011446ab2fd360d735579b21685e6acbc6ba8b8d295888a61808a2362a3c5615c581645a352b0c1e0c942bb952538647b2007d964d91d0791fe18d547e86e1a3545b35c5cc5d062d589b28d9af0b9aa1c2c0b82fd3e6c87a5e39c8251474c68781f94952a1d9aa951104a13c417ed160c751d48dc340dbd40791eebfd4c530c05916f08171508a
    0x160417830841a7a082706a1820841a82081b069f82a4c1c6b89987880a62e958d231c3afec0e1b3a463a4e322d8361588c7148602419c82ae1c19ca427060d41826f221605c17d3f18a92c0f0fa531137ce46a6533919c9e7262023950735825ec1e020903060a825d415ee0dbb0575836cc15be0da505638363412f20efd04882288be1addb66d2b1b807e77f0b42e0bd7b5d56f58edf623818c5ca53181d291746635b973771301104491445dbb6cda5634cf6bda165700fceffc12f6baadeb1b6ed8b56d2e356fb11a54c3c29e7291645d184641fb95c4e0c19072945fd1ccddb96edbda0e87a163b8ea25888a72b0b226c9325c90284a308c8de1022b9c9f7b08c2748f892e807420604522c8c44d13cdc8d1404edcc460bc64badf88a22eddb66d2b1b80dfd7b5d56f58d88d291746274607378e27f0905e060da92a64abc084afa0c00c032266b86519ca4d40aa1a8b2c4bd3b83217e32222a9c4d4467290ba2eed016efbeb1017cbd19a8a73231a26f83b7080b77def1a6237c987440a4e4399eaa8a331782b09f790637a070b300f83e2ba3dcf7af4f6adcb16722d174633582f78dc2028b3778ce81b1dcac69887102b58e610a427de77a0701817aa37c1f15d17acdd05b56f6f163aeabdac7b6085b96f7bed2b4df0d081ca8c181785afabfb00c0cc3a40528b22e8c61751c662f05e1584e0c04411c69852345d495334e06c0bfaff3ff00e8ab1adebaaf7b5ee80cee3b9a90a4a94a64aa128302f0be3054f4b1b08b6ea689a9228ea3a1050dc346a8c46bcc4ab6a17860dca6c18882874741e053e92c68b2aa86a4ecdb66d4c2b0cc44813922c410e83a8f1254566e9ce6818dc76b21547521495294c98255094181785f1829645b72344d4916191d4871d08335b569f361ce71904680e))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1702,0x5969ed54ebe306e83761a591783a3f9d174eba6d8e3b41504b87baa6e843af19574625402ba15c8ae2e1370aba65d2ebc4e7473ad8da52dcc8d0c68679e1ce025012549684c76d945e52388ef1fd8ff5b5cdaf8bc1400a5849c6d8137093ad906dd12a91b88f36b9b69d69eb505a94582b088be7f5b5c1ff77926db36def2847f5c8121ecc2b805b5adf9b1135d8b0949203d629b1616589a0595267b7c34c35c9ae514d0a7adb8ae190d8868dad27913f925b0235f9b01d8105ad2d62525be37eb22f11308bee035b3af18b5659f2307421d88ec0777bbc22651295692bc95a2ada5872b6dea4ab588bbb41da2b3b59d2cf1dd712c888c44167ca798a1aaf5db2eda56a2b595aaade584ab615b2f3f763d822919605b995cc6913488a4d5caa931730,
  (chunk 6264 0x11e9a5d2cd199a0c0e0c0d91760ec517afc15e9a0580d3606c38900b819442cf710e22445a9c0bf38dcfc4388b3767ed43a8b51e65cb3a92e9da4a559cb4e60ca1f6b6e6deca236be85ec4d41b0a83508a0ec28641bf70717c1bf90420418c9040d4103706d55a9b460ee45cab920f3a673a6388682d35a5e1e24e0bc8190623c458841f2fe5ecba03420ebbd780b8080e0c0c0735f81ad800ae24e0bc8190623c458855c168340591162444288d11c1989167afb5e83f0a18730f0e21c83745692c8d920598e21c837438ff8236208591c7aac708e20b18743e94c6597f2f04107f953083ee792fedfe8500a23b2fe5ecba03420e54d720b8083ee03806b5d418d4da53193fb07eff4280512da0a0811820520e0d831963362005a0ac2e41d27062330487b07294101f83b5c65f0240340a81603d9000d620d633727e51ca795c0eeb6c1d18d80b281b10f40d645cbf97b5beb18318730f6b01ce400728b335ac96e02d298cb19e4fca395c2160e07e18d80b28d6b97c30adcccf817596b33de88f5a22d458c318530639a320aed82bba0a1442a0b4041442890130dc34c198584c3386d85b0d60c1584c1c5d056eade8587f18e6801f18f22eb08310f729c3e0250fc06e5002b9548eaf01e058068120780f41f44b8942b05e3fc83a4e2644a01ea300900d02b9572864ed5cddda86564c8cad1f6ac6b1ab539e00c02d69ae3553da260e3d820660e888298f2e65bc7f943272896eed411f32bd58d6356a73c01805ad35c6aa513e63fca1939adb776a0cadaab596b49ef010d679059ec1c15071541bff071441bed053a62b4e60d9632d858960e521fe3746c0b30afe20bfa82fda0e58d502270306411c181003f08a0d0c9efcb0850268e8287a0e2c828820e2d828f60a1c827c209f5827da09f9827ee08af1602c41404c21061e483d0b060f41845060fc184905e7c17a705e8417ab060bc1d1f05e54183306fbc1d0f0460c11850725c116906fc41013040541c6b0746c1019071e4101706fa410cb051fc1beb0435410d70437410e307264100305224148b071b410050401c1491052541c29040241bf506fcc1be7040041
  0x3c902fba0e5482fce0e1083aa374846cfa1270c0450972373ee5dd1b9b1805760ee372848096edc2284910e8772bc2c60f01bd06bfd05d7b7a73ee80267f83a120b7b82e020b8182e120b8682f16084cc0b89c2504808a181fc1d290448e04c0db236d84a09989f72048127b8f37ee21282576c51c8d91c2504cc4e0fc2784808a1345092ccd84c4a6e20420a753eaacfa0930c6a904c3856eaadc20fc2285c0f82334edddbe098a8ede30c52b6e6e02044dc9f824d5208cc413931a4e811173390711c12bf04b0412a50493928045d8bb8204b8eb54823085033e149db84dc811272502341c1ced04a41292040f1341cc50481c12110484c12190487c129b0726c104f87f14e31c718e412edb046080142b40520a946ad3a1a5e0e6382a3a0a9382a520a9782a660ad8839920ad5822bf0ae16123813646dac1fb5537e0bc8190536a8c4d68f93412db224b09eaa1281737e03dad9276c094d5424cf41dddae71cf31a01c77b36e49daf80cf39c73cc6804e8b83924ea9a038a7182e8183a1a09eb839d609ae826be09a1822570eeaa1261318e96d2ba4015ec80680b307835cefa6e39d5e8e339ae46ce5189af1de9147db3f096138dbb4369a6d4d09bb356d49c77f71f4e5c8990a824e096d2f25f66b070be3741981066141c950712419b7065bc1077b481a643aa9582aed5a100e81a6d1c1e0d73bd60abdb4aaa55aab75741b8eb3b67ed05a107216d060f0680d6aa560abd56aae55d06c2ebf41b0506c0c1b0906bcc1aab070be13cd9a6248cb08cf1a235469152560c948325e0e34838de0e8a832320e61838260a6cc229a13704b9f887116c8d3c0b6e9dd1c1f9c2e68325139ef3c69dd328fad26cbcdf9bb5282fa559672d60cb5bb32d7ecd0639eb4fdabb5368ef65efcc19e4182b4c7072bc1ce5a73625ec099faa76a0d95b242a6ac269b308a684dc1b1160ca1f4ce88d0bd841e83508a0e0f34666831b1870606c8bb075f82bd340b3638d069b0019ec38900b8194468859ee21c4488b53817e71b9f8871166ecfda87516a3ccb967525d3a67746d252ace5a730650fb5b736f6511b5f42f626a0d8541a8450761)⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C6 := by
  apply Bridge.chamber C6 (fun a _q r => 2*r+a-1) 3 dom extra bodyF singles pairs
    bounds6 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C6 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family6

/- Family 7. a>=3 and a-1<=r<=a and 2r>=a+2 and q>=1. The membership period is 3q times 2a plus 2r+a-1. -/
namespace Family7

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-3))))
    (.conj (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.var 2)) (.con 1)))
      (.ge (.add (.var 0) (.mul (-1) (.var 2)))))
    (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.mul 2 (.var 2))) (.con (-2))))
    (.ge (.add (.var 1) (.con (-1)))))))

def extra : Term := (.add (.add (.var 0) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j), G (a-t-1),
         O [A [G i, G (-i)],
            A [O [G (j-1), G (a-t-2)],
               O [G (q-j-1), A [G (t-1), .neg (A [G (-r+t), G (r-t)])]]]]],
      A [A [G (-q+j-1), G (q-j+1)], A [G (-r+t+2), G (r-t-2)]],
      A [A [G (-q+j-1), G (3*q-j)], A [G (-r+t+1), G (r-t-1)]],
      A [A [G (-3*q+j), G (3*q-j)], A [G (-r+t), G (r-t)]],
      A [A [G (q-1), G (-q+1)], A [G (j-3), G (-j+3)], G (i-1),
         A [G (-a+r+1), G (a-r-1)], A [G (-r+t+2), G (r-t-2)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,1,0,0,a-1), (0,0,0,q,0), (0,1,0,q-1,a-1), (0,0,0,0,0), (0,1,0,q,a-1),
   (0,0,0,0,a-r+1), (1,-1,0,q,0), (1,-1,0,q,a-1), (1,0,0,0,a-1)]

def script0 : Script := ⟨8,6,147,0x3ff9690b95,
  0x64030d061e0c2c1a5831105960b0c1a382cf062a0c5c1aa8213066a929c791d22a0910889165d1d2b0d4c2c343b20863831112cacc110d10841cd520f532121a2108820828a8c444611393d428a8df57d820c4858606cb4d1d0e0ea0094e4f50a27da0707172738e16fd37433ca738a2ac2161656a0424fceb72f3abb3bbd3dc78a9282d0d2d4d71815fa6d55fd4550335be2f2727a83636b7c6ac3ebf4dce2abfa8aa1353587e9b8051570eb6b8bb04102c303658ea5e62646ca4a8acb128748412d2e2f304b0a6466686e7072981c0a0c8c10582110494989ca12429dc9ca4a870a8b0b9f0918191a3f082426287a103c4044f020041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,211,0xee67747b39d6289038e919c93648ae267115c6050069d34f9a8050a5df1419a8452025b941d4611e04074912272264f3279a2aa9557730,
  0x9205620dcc162838f05520e4c19cb396b268908d0d07070169599d2632dae2f5cce59cb59483441c36565dfe10d1214db1a968cd7a483a1a3a4acceb4bc9321292f231ade72ce921a5ac9a242681c1098355073e0d841ce820906320dec10a827705e60df416d837705ce0de410b82fcff71a636aacd6ab368ba92957598464e563260639b58160dc61e2628d931b95170c8a01827506c608041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,585,0x121b8ec486ab611cdadce22241d20dadd56ef1152ad8f547aeddac9cd5c6ba2b53a30674df22b516e9d805a4ed21691c58cccf3d17a3c486c42d476a0b50e6268bf9f0bd5dd874714a4d9441781ca0c407241f41c707a03d51e80f20b9a40d768171480aecd1febb00e6062d208e80018a150080021048eb84124045842411a0bc39c1e640a06d102c81509904b8ffa1b10da84b025e19e0d962e8eea13509b878a0b6107881042021310341707a03a310184dc2540fe049025071a8a95dbaee57761f1959a41e5a4c5862b7430b68dd66ed3664964d97258327c92e48c62f18b495061e3109288c3861a30c30c96fcb8922891496f8cf667933b97a8bd923591c1944ca031c31f1b3cd106ce3429a18bbc2822f11824c143a81d3c9724ba71337b6fc39b050a299a6051d49002511444a1e5169b54f9a7cefdb9ed401d728b92bf84032016b995cc5fcae43722be05c8cb084c96f1381125d5c52c9b7a1daceee89944a9e68f367a43d29e92f4c88b3c21e0ef065473c7de5d730,
  (chunk 9824 (chunk 4912 0x6875b96f7b25a234289525cbc0e17948c15997a5ed7c5f589629c09397f0908b9653f5155155d034241a6445b9765794e584e56189e308e13336cd533c99970fd065b10ac5484c49161834eff405008b0310a82509224270a02a645c974cc24d25a129b796c994e5a77fa0216062150492a7e9fcc8c28d8bf2310a82c8922a0174d394d0993f4fe6c9b07c07a210891e4712048b160c5a5b45619c491284b80539586564ce57739d1740db33cd5264fd3fa117e42b0a8193604c10a56f0642d081204a13374dcb7111456ed3ace43a4fc198691b0acaa6a3a16612687f13260bc831e412da0c6b04b08317412aa0c4b04a4830f4127a0c37054d831a414460c6505178314c14760c41055f830ec10120815046b821dc13ca0c67052e8318c13b20c55052883144139a0c430522830fc13820c390401827c417660817046a821d41314c6320c97024e9364f9501a16e521696d22c5619e53930490a56f7a84b1302d1381964c24095bb6f2156f99a2609121d941e47e1f15805045d599c09481a22e53775de0b429064240961977c5315c651244b13251139933234411ed725cc8625c8a1e43c14b33801241a0d05016032264d9407b5c97325c8a1e4438126bbaef034168520c84812b76de42adf332cd1304890eca0f23f0f85c3882180641986a1b2cd2749b05c2c2d916c58a62bb1a488c2248962609ce68fc3e0f2452e6ee3be7a1083e0e700280b0240c81a0645106433810ac96b9034120a62bb0c2dc9814ade168321806a1b31aef8c2ed892259a779985b44b19c490c01c159a17859c06dc240c81a0a02c064580b04398234c11796c1696d124560c472d0452d43c90c1960820041
    0x986c1333ea66b0997adec6882a0b81b0643a7d3cc021184eb3b10e0430dd05663180660320dbaad12687f13255394ea79806027f82309d88128541882b0641b791e11645d124a2dee43a4f81849a1fd3d4a4632c8b29a4b19986c1329ca7500c04ff3c6f00942a0c42c8ba249e0c0310c8350d83763e0982e376599574a79318c033cd536d344e4992ca3c18ee0aa7062d82acc18920a1705d882d3cba2e032397694e184ab84ae0d975bdcf33d70356228adda75a765655351d0b4149936e2773a2694c8e2f1fbcc474a6126b9a45315d86806059ce6f16d399d062c29f8933826625b2eb7cdae799eb8056171ab11456ed3acf62b2a9a8e8591ab9b42e720a6d93260984d7358e2ce4e3b8ce210242ad62890044ce23cb0180616341c8123021e9ad1f1ab1407e131941389864c5b92fcbd6612dab9c4f1847511c586d9aaa3ab2a9cdc6619edd470124ae5cc6325c093a520685b22e53932577e0240956d6fdbd66ddf13c65954491fc4b670d4cb34c0b00a7e9cac299cd936bf2f82daebbd285a0b31120a96f06426081685cb7bd8b82d0b9bac8593282c7f1f33e25adb250ce48909a8112a4b12f2cca4298aec34d302c02c6becfbbe8b918cb22ca2da7e9cac23084c1544515bb4eb1a4b1998998920cab2a9a8e859b025858f341a829804cb02208c5f97f600921e8841e649f47d9fa7f17e62996689aee6278a129caa4d00f4c84667248965f9f4999d642c4365328f4d8492423b085ccc441183c8c845029942b9882b22c3846138560c8606c1c6c97868da21e8892366307da4214961e47b5ed80f4420f24812a4b320fb840110c98495259f67dc260a819113004c0c8552d3d64)
  (chunk 4912 0x529689e3067e394d0db3550533e87318c985a177783209257294ac947f2f349d22615294b2831f26882d301806afeb2acb46e9c9b66a99e4c995e697a58c29613416e4e5916534963330d8a407c4f1833f4a52c6d9aa82c729a520678c749d3750379b42e0c63192b3381270342d8922b8b50cc2cef048194ae40369e010340dc9545acee03ab49522dd372dc18c9a282661a46c50e8020482b98ceb3e0f0422d038248402db5485394ea04801e27908458892234891e8791a2c0b8c1b08c28c4250a824c986a44053c1fcbcd02612824ca733c84613b100c856396da2e278c24567c5436cd550505616034e561a1d33234551a0daea4a84d3f11b460f3459122abe0f74da1711a281b5d4269f88da328b155fba226d0b86bf33685cf6be44492c3c881656d1245d08bc346d134a4491a2cada3c8ba4a893440aa38621946619d8160a5260dff655965b47a210c659539584db356453313350687a19fb09a7e236880b9789b41b46f8c844492c3c853f979264c208b7b90e93f6612687f13221725ce535ac8ba10365c2787d2529f1c874a853f8c6591653093434963330d82653f506059161a1296d92867c68020482834e6352b3c0e0f40c298af398382d8402484225b3c51699fe8312c300c4320d437a058f8260b7d59665574749419e4c6594c03f8d536c674d13933099929058f514a53e4fe632c8b2896692c666503411b0a084813418e93de602687f132813510440c308a62b8b624a09fa80a06523f979504c659165308d258ccc3627d265614cc9c8b222db250ce1502415e81696d158671264a16de761a5781c1a1ebbc7f2220aa0cf61306f3f4f9291fcbc98cb22ca611a4b19
    0x9802e1417060b8905c682e5c16520b9504be820f41072084105c382604108a0af1041b82e4c130a093304cc82dd4159e0cd304300c58f860d41a52758e4310dccf5c5c87d8c225a60986dc189e09ab06308282c167e0adb05a57e01b0de758b5441318c9aa5c09302406a57a50300d59c66ddf149dc20aaa9544f1418eac29c115e08b70586823f900c603318c9701bd6fc1aa519c66c7f13e55187f2f35354e6152913c60cfc726d9aa8299e4c8f3f979a98c2a522f89a3f8d8d536d0533c991c0d2cedd372dc198691b143a0682d0adb368cfb42d03ca45cb2c90a445104430f2400f43e36ad98fc28328261302732699778225c14e60a7f06058299c15860c03044a8351c11806519e73a95fd655965b4fe5e539584db3564567cc24cd414169a06967701ba318cc266e8c0310ca330cf39bfafd3f6ba34cb6a72b084c1bb301548acfa6664a8282d132cd480c8340dc30bc180114ee7d3980f0381003ec82a0ac2d0b9ff65596921f162197752427b13936cd53088933d342148d9b0793f47a850dd374e5295119f5098c64d2ab30a62b4330b2da12064ef4ae4e3965d6d7e425374e4955052d48d169a282fcbf01504c1b8333f4ea1585c46cbefe48ef92c89c984429a4b1d186c0f5364267ea414c541545612a035b69c4e56189e309159f4ccdb355414169ea74fd264c27269f9b42e392448208300d4377f595659d27e93936cd54d2871b4dd3932b623d51c4210b093e615cda301a06e9b92967701d5696916e9b96e0c64d16da2d41330d23619f14c54155058620390da63013921499a28fa3f47a731b10781f0715533250a62a0ad48c06b6a829cd340d2cee0374631994792a))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,547,0x54046416804e48afd39750a14af5e1c6dd8014971c250d287e400ff571c8dc7ec2d3d6a08be452a29dfb76629eda33d1a047f2402e0170ab7e5c314fe02e53c29ad731b6242921413fd25892e600a4e1272d7cbf491308b8444222c4ca22eed1896449222311088a3b26284edd56a3b1ee63488a44d262e55730,
  0xb40c0f05f98264c13220c5d0519828e4182a0c11051b828d414760a31062682f2c18b6093d05fa8314c18260863061b8263c511741f1b06a110681085d28fa542108be313c9488d2337f945559438d6218c8f177c263bcd53b4b05d082f01a2561b0721d695ad6a061b87108c3ad1b02ca32a218782c44185e0c2705a882c1418bc217f8238c02850f93eb17842ff045180461304ee0c3ce7b583c24096115dd565a56a0ef6c185a0c25057d82ae415760aaf05ea7c5f47d8280842508823098277061e73dac1f11418360b6505b382d6c174e0c1d062c8a5e7315fa400c427a2d309182a91933c7037041c078120740e0463056f4aa51644e4d3cf1192e4c9384e858360b1c5e67a4f0548fc2722a8a2270722906c9b8ac990ac97356233b4f23bcc3e3128dc360a83d8fc1508831e9548122703089c0e8a41126e260749906c9788c2b895181b9191b079150cbc506210b9e95483e89c305e18028560c3f10256a4a9aa2a861d4782ef4152a0be10603829f27f0a14824dbbe80419058e2f342009138071320892e0ec460d857128dc360a83d8fc151905608de380540d288233c18920c09041381a05791e346de7040d10381605dff47dfc479f1468aa460cc401fb4aac3f10513825e97d0a1a8300c000b026f23c60801d21eb82f0c17be0a63053282fec14b209d074828620c04490fe539500f0580d887ba0835061982834141e0a0305ec830e4176a090b0486826dc1372090105db826b4100a0815040b8206c12c2096305e08200c17ce080905f78201c103208b5045b82f4412ae0bb9045582ecc10160bbb05d8820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C7 := by
  apply Bridge.chamber C7 (fun a _q r => 2*r+a-1) 3 dom extra bodyF singles pairs
    bounds7 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C7 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family7

/- Family 8. a>=3 and r=a+1 and q>=1. The membership period is 3q times 2a plus 2r+a-1. -/
namespace Family8

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-3))))
    (.conj (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.var 2)) (.con (-1))))
      (.ge (.add (.add (.var 0) (.mul (-1) (.var 2))) (.con 1))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.var 0) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j), G (a-t-1),
         O [A [G i, G (-i)],
            A [O [G (j-1), G (a-t-2)],
               O [A [G j, G (-j)], G (t-1), A [A [G (j-1), G (-j+1)], G (q-2)],
                  A [A [G (j-2), G (-j+2)], G (q-3), A [G (i-1), G (-i+1)]]]]]],
      A [A [G (-q+j-1), G (q-j+1)], A [G (-r+t+2), G (r-t-2)]],
      A [A [G (-q+j-1), G (2*q-j+1)], A [G (-r+t+1), G (r-t-1)]],
      A [A [G (-r+t), G (r-t)],
         O [A [G (-3*q+j), G (3*q-j)], A [G (i-1), A [G (-2*q+j-3), G (3*q-j-1)]],
            A [G (i-2), A [G (-2*q+j-2), G (2*q-j+2)], G (q-2)]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (0,1,0,q,0), (1,-1,0,q,0), (0,1,0,0,a-1), (0,1,0,q+1,a),
   (1,0,0,0,a-1), (1,0,0,q+1,a), (1,-1,0,0,a-1), (1,-1,0,3*q,a+1)]

def script0 : Script := ⟨8,6,169,0x71bc015ffcb485ca948e265111,
  0x47815e82bf05660c6c15b82c0c2c52112f20c641c08081a39d62c1c29f8682898ba09d42b73cb2bc160e12781df5fda0369b8b6b7940b777b72d36d6f281d9ee999f5fa7035ab030b14805bab866b97d7e9c0ef0f2f4f73615e1f1981b3b4490358832f30dedae2e5321e5659b01c6c72eae2c856582ff44ccf611ae0bbc1568211042832c45ac102baacce88bc68d546cc3e8548344aa1ba9d91b1e9faa073a3b53074b068c2832b902c05055104d24141af0f0d1213430e2283521a2014660d441018207042ab4d2acb0c06838d9a5617a80d188732a2341a2d2e4f0e36383a8d5490969846424a4c9a347e0d3412b834f0412083c1494a20068284082d5c2218041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,236,0x2ca1778b2a192cc9a6493169928c5ce8792708c5c4ce227269bb0d3a69f1421be4de8e95148096e50751847824591ca8aa804101c80240520510208044062cea489138f0e7993cce25f730,
  0x180233073e095c1d082ca9ed6e5cbcc32563125920ecc16c82df078f9064ac622dff1708c958c46908265075e09841d8832705d60c6626e6d6d8d1698998c4a8ac275908941069a0c4c7f651e363e464a223a5214c63c0c169674f8ca0a39bbd878d532746eb17199da3cfd1886a545c707634683165d6a72b2f337b7f81111d418999093d2da7149024108836f07ae0dec1ea83630776081419983a904260a0c19e83d305ea0e9418083a7061a0eac10a829d075a080c103828106fa08041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,636,0x8e547223931a98d5471239ed14b21d682386d136084732835891bd056b9993679b2246a2ab1a98bd45a6263581bc585b82b3faa0c605aa28b3823cc465075518d0bb2e5c4fd108d073c3be1e108384203481a2779dbc594c0f807a03c870c27e0e105cc3ba8650ed83d82dc2720e0062e6033034823a000280400100a083a219a1cf09b04b825812f0d984c01f90d40411de0eee0a309a04d426e13809981b4389104085c3fc3a01d2844016e0cc05fcac65a2c399a8d686c836609b94dc18b068e3401a0ba4c674e923159bacd99259365c960c5e31692a0c3e4a325e3584988d5e6a83381860d706b73631b0c75473235619ccc3663835699d0c3863935219b8c2c6311c08b545ce5be33d99e4c8e2f135e9af0e3b23591c09344822342e71b3cd106ce3429a18c00e972ef1824c143a81d3c9724ba713d203a65d2ae37b89f1e3911c90ec81428a669804bda3a91ea8da46ea3e91f08f947fa29dfb68cf7fd402200f00d2acb625732b989f516b8b3a5234c324bdbc6bb0abfe187255a5089944a5e68f487a53d31e0ef1f898448d5d0f267942a8d54aaa6888c44225eee489fbc45e5cf2d797aabd561730,
  (chunk 10412 (chunk 5204 0x5dc187e822217d2b4b02a507293a36930a928ca62884c691e47651952531441c6c1ac6f9364b8d4a9298a328850c232b42d4352278d8378e4358a7cde18fa4f184651bc6c1c84f1ac58a028b5cd1b5ae2ce3354d1314c12d4b1480e94e8f43106509004f0fa4d8f44668e7c63a775da7d5f67e1f72609c7617b2a4a6444a3288862221038cad375bf701bd6f855230522245422db16c8ac610d386e1111411421a719aa6898a6096a5894d0c419424013c3e9363d27e9f1c771911278a0759d826487218e165043163c180b4241329066c7034cb06216831242a0b9a56adac060350e03b0d050320d3f33a4db32cbb2b4a512ce3354d1314c12d4b1299a0651885f170591ac8620ca12009e1f49b1e93e21c88bfeeb03a0f036a4982708606082fc06afe0585188645e9aa8c5957394d5dd79855535057651cdd4ecad241f411d608d4c550d0ec3e39060160d60c0de0cbc034666a5aa629e4140620644f1aa1d87c300b0181ee5c62330c427854d5365d6575d8695ddcb8c4661884f183431accc232fcaf33b4e32096a42789b284278d53c2ab3f29ae639b1908823884684e82dcc127d8b2189b094031c18b1e168300d392e38cec693c3490c2793431cec4a1383e0e8360b8267d9fcd0328c42f8b82c86919c4f188639ee238a4d68849e464862649a8ae760b41a0602e929116110b60d05608ff601813ccf92b58081062a8a09a278860a89320c8b24c9b28d9b68dab6cdbb76e21b4c49e87d20083218591705f188651a06b15a701d636288a89e268860c05410fe09b4c495a70040120811047682adc19ca0ac3066b8292c19a60acf06638295c19860adb065b8298c19660ae70654828fc184a082f05b88274c199a09df065e8204c11e20883040182014100e08ef0574820041
    0x1d12f73cb1d514eaaf644222c2216c1a0ac11fec0302799f34415a279ba34428c11445919a4ea37fe9a8858a074646c21913c321a222871976bc3022018a281b7c1ef08c2107c260a5f27d200808ac4b53d3b519b4c483542d08c51c14655abbaf352c2707c1d06c16a0aeca3aaa681946217c5c2773f55555d50339ac27d5831a70cd8ea341c4aff4f60d51a198689255972739b264358b82f8d0328c4aa06d52d710eebbaa310cc2788a76a3a1684629775e6a55057651d554ee810ce7f19c4f1886392a292649e218c9b4c4a22c21c085b0682b047fb00c09e67c95a3e749b66597656896719aa6898a6096a5894e9da9885466d312681946217c5c1ac8620ca12009e1f49b1e942b14702f352a8eaa95b3f21c88b92e3bfe3393c0e89e310c6d54ece51344310eeabaf4603c0db00a82b0b02d68dad63d960c9fea86a29d26d9965d958d6a76a3340ca310be2e2a462a92a9555a629ca15475e71cef3c0d0c68d43209e1c508cd535e29151c3504c5910cb84280a166a7020948a7e9c54d558ce779e0501a18d1a84f1909a9aa75400e9e2819a858821a69fa163014050fcbd0f6bd8f2148582dd41a759666e3172e3045862199e51404f1a6178b21862a83278996208621cbb38ceb3c439324e90c1d8e7f9a3a6c235ae2ce936ccb2ecad38cd5344c5304b52c4a66b1a0651885f1708620ca12009e1f49b1e948d246d3134c532705348c95b3f222e4d003390e27c923130a3d951904f1a22088a8265c881450142e2ce936ccb2ecad12ce3354d1314c12d4b129b8c681946217c5c1ac8620ca12009e1f49b1e8894f88cb850f32a340c827a91a46a639fe8b1c53698982a0c8465f95e6784e0f83a0d82cd64499264d94380f43e9484f136508d0328c42f8b840106430ad45919a)
  (chunk 5204 0x2fcaf33d94a42789b2853f29d0bc2c0d51a5d9b142cb535775e6bcb31415d9471a46a2853b5d58d9e135556ab4661d0c018065d98dddc298a32a4a24351d6f61526c50d365d9561b11455064422d648f7cdf90bc190602c58c6d1ae483415116119b1a46a9e10b60d4d5dd796360ab2074192fcaeaaa0ac1282a3c492acb939cd9321e87d2789b1fe6b1705f1a0651893e2288cbff0eb820e8600c037628d963047638d6388e501bcc148420fb01b86f811e20a42107c3bc6f38de390d616c49002107c23092410e1304f210321e93ade9da8ebe369891a46ab0a84628e06661197e67a944b5213c50955af54da067e45919a1e1d1b0308f4180652864198d2355475f31ecc31accc232fcaf33b150e82825a909e26ca14f08cd136057aaad82a6d573f57f3e90e8de58fde11c86c1bc6b0e23af8222fa210574dd19103b0e0350d0393ad3932c410c4386735cc11c445f4420d5bd7608a028693ae58b66aa5066ba120d104aabf33a4db32cbb2b44b38cd5344c5304b52c4a73838f4f9a0651885f1706b21883284802787d26c7a2908950aa6cf88b3b2ee46e5315251944c2adada93aceb784e0f83ab81306c162794050d64681946217c5c0cec5b353cd4b141046b2aa89320c8b24c9b294f9e87d200832194250aa6aeebca82bb28e9dcf88cc390d86019030c29dac68553420c2318c82831a34d6b4ed6342a9a2ca028693ad020d33bd5b3dc46cd564aac2707c1d06c166b224c8322c9326ca104681946217c5c1e87d200832194fd0942a9abbaf2a0aeca3a773e2330e436180640c301a18d13c6408f985e0c064cc02944c74ed3babd94c54946510fa76a3a4eafa168462aae5dd79a94d57cdf9506b020bb28eaa85e0ca775683109c1f0741b05864681946217c5c331370287
    0x51a05fe820d4189609ad06da836fa288b232ffb874783b519433a8600c037703beef0461083e1304e14bb6cfc02531465414578a9614a6288a38e19f0842707c23092391b6ecfc505bc122771a8d06825b95f51946ba8ff5506b083420c2704ca8307c13120c1d04be8306c106a7e71c9e2189926a8b7204b1d56db60d2333a4db32cbb12cfc681946217c6b38ee35b44f140431324d516e45a70e19a8ca10843910ec4355423218b88305cad5683510d5b6613f20cd5a0c42707c1d06c1617860681946217c5c348f8c74eebb4ec2f65494c88b085194485b0751d1482b04e1cde441fec03028c9c6de1e67c95a6eb00c833b42d86621383e0e8360b4458435414340ca310be2e10b60e89415828e9dd768ff601815eca9298f33e4a328aa38566f70cdd38d192b7686419da168c2707c1d06c16503876b8c340ca310be2e119aa0d3359fd7f27a7edfa2698c2788621ed27a9eb7b5ecb50581689123c35b5854148561745e182507a2510e0940d08d0e8898208b616a9164491a4a12ef4c0e1c0741a0b816060e8370d02ba043bd4f5bdaf639e2c0b44891f69ca1240ba4a0ac468a4448a845b62d9158645e2548d158891488b151b26c4ac161db0c43870d00681ab4ce848e2d924c3c8b230bc4a91e2c11a2b112291162a364d895871a28351cf2c7c2707c1d06c16509ac681946217c5c4eb54232485182a6c154e0c67054182a3c15e60a77053582bac15da0aef05cb82d4c174a430ed860d4380d038a1069da7ca02099a8b49d79660d23514050b1accc15064232fcaf33b353c4492ad9f525c9ce6c9904b3d0fa5213c4d94220955358b82f8d0328c4b029fb38320cd9886626051194499264d94a25004190cb067c5362e8b4380d4340ec3d8bd80a165d9b5e5988b0d250423))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,659,0x9784ba33119854d6a6c26112f8d54527708ba438ddcbc29614bca16bce8f447512d52008ef1fe0fec7fa8dc7fbbfd6f228a07fea27d192b505a922f9fd68a54532e1119f66a44e91fd712b80b3359a16ff6692919500a3242a21591b578e94b49d2dcc9bc4355cf94789ef621b11106915645d5d711848c4463222445dda0ed7768bc0a259124892c48e223110764bb2e244ee3a4a581a925489b97dcaa931730,
  0x20041c8206c10460837041a821554e9a052a1a668aa6297c94c940a51154d52f4c43c7d0658166a6a58889d0a9288a4922fc118208b506468242411ba0ccf0641a627c9a2521ce15964741d600398791ea1a9461b42d0c434a42306128324c1a0e0c9f04778317419220c670603831bc195e0c8b04b4834ac18fea1a96a2220a2290a8a8c2ba901a06c0d07010a01647f38d425a4e4441445194816954170d2760cc9040f8f40d06088274a8580ed421583420b42d40f8f42c0342b04c1a0745029065da7a9f9c5445015e4555f4e653978445896058d645945515ca255066682acc1986082534c782b5414fcc007c7aac81aa202d2fabcb02c9480aa22545c20ac2b102534c79352852f4ca07c7a9581a8a82c9c908ea082b1d8251e01f1e81b1e6295640350cc34cb7344448139cee0a8251e01f1e81a267f833c4db4c538184a41dcab4ecb41a84c17d2610844730461221350360dc380e680a29f5745e67a1e71742c1a060d09067a8337c175e0bb105d282fe416de3f9ba98a6a3e0c29ba4c2f42835398361c10c6a7334685532118881104c13cb546d1c2a488e3344e5b9a144fcc5332b9b306a92833dc16ca0d314b842732154c8473e844c5332133312d2e74710a460ce1057982bd415d20b41065b8212a121104810fb3f4fc07374f81852617a141a86c731f67e9f832828325414460cf3065c8273c13b209db0647833214e4e94844144180f9b26b8f41498e660b2779da758f80d2752a4c940a501345535075310692f0a82b2d4a8220a4289051304a68244c123a091f068f150440727419320c9b06878328419520d17051b828e415520c850643825c4145a0c6504e4826bc1a320c6304bd825f418e20c73054551a146906368325c11140f11a3d0484703415912b41a2208050419834341006080704209b41a06c2009040982054102e08190630820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C8 := by
  apply Bridge.chamber C8 (fun a _q r => 2*r+a-1) 3 dom extra bodyF singles pairs
    bounds8 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C8 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family8

/- Family 9. a>=3 and r=a+2 and q>=1. The membership period is 3q times 2a plus 2r+a-1. -/
namespace Family9

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-3))))
    (.conj (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.var 2)) (.con (-2))))
      (.ge (.add (.add (.var 0) (.mul (-1) (.var 2))) (.con 2))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.var 0) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j), G (a-t-1),
         O [A [G i, G (-i)],
            A [O [G (j-1), G (a-t-2)],
               O [A [G j, G (-j)], A [A [G (j-1), G (-j+1)], O [G (t-1), G (q-2)]],
                  A [A [G (j-2), G (-j+2)], G (t-1), O [A [G (i-1), G (-i+1)], G (t-2)]],
                  A [G (j-3), G (t-2)]]]]],
      A [A [G (-q+j-1), G (q-j+1)], A [G (-r+t+2), G (r-t-2)]],
      A [A [G (-q+j-1), G (2*q-j+1)], A [G (-r+t+1), G (r-t-1)]],
      A [A [G (q-1), G (-q+1)], A [G (j-3), G (-j+3)], A [G (-r+t), G (r-t)]],
      A [A [G (-r+t-1), G (r-t+1)],
         O [A [G (i-1), A [G (-2*q+j-3), G (3*q-j)]],
            A [G (i-2), A [G (-2*q+j-2), G (2*q-j+2)], G (q-2)]]],
      A [A [G (2*a-r+t-1), G (-2*a+r-t+1)],
         O [A [G (i-1), A [G (-2*q+j-4), G (3*q-j+1)]],
            A [G (i-2), A [G (-2*q+j-3), G (2*q-j+3)], G (q-2)]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,1,0,0,a-1), (0,1,0,q+1,a+1), (0,0,0,q,0), (0,1,1,0,1), (0,0,1,1,0), (0,0,0,0,0),
   (0,1,0,q,1), (0,1,0,q,0), (1,0,0,q+1,a+1), (0,1,0,0,0), (1,-1,0,q,0), (1,0,0,q+1,a),
   (1,-1,0,q,1), (1,-1,0,1,a-1), (1,0,0,0,a-1), (1,-2,0,q,0)]

def script0 : Script := ⟨8,7,218,0x262802bff9690b9576f3b56246a87,
  0x2280e141c3838306260fbc8c2c5c6c76263488cc78592090f06f60df41f4830306ee0dac1e582ff06020f9410883bddaa236383aafec40b8b6b3308d6bcd64b7d49d7485797c986129690949530310784c0bfbd0851a84ba646b442b25cc62b97c6d696cb46beb7a2868a8f2ea2ab34872daf8745677e77708a1a2a9cba3cca60f59679d5b9f601abf42b6d026f28f5f0a4357624a727a8360c4b4c6b067a7ccfd48ad07e842107a5a4fd182a2691fa084e5e7b593949596c811cbcd6b3efd2f313392266b95fad672767a83284db7171f238babb3bdc0978797ab908e6e9b40dedf1f6e826f28eff00d199a1a9b328a38393a3b3c660c5e606264c8154b6f7374345c60655848a0a8b2a8411121354081c1e20a6124209641d8836d6e0a0e0ecc1018207047e0ebc1d683ab0412083c10c70088616de110c29b82218041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,282,0x1ec7096b28dde6caae9e1890b9871c64b17b993535862d17b18b9356231713388ae30e4e2fa97dcbfa2b137b9be8dea6cd4e127053809c71a78d513903521313a5852025b941d4611e08e5203900480a40a204100880cdf34912271e1d730,
  0x47814a4185c148c184c117410c411dc17cc11cc17d4119c17dc157c147418d4130c176c421c2d189087e3d0c0d86f1198ad821a82e3824682f482f78283830082ae829782b259ad16ae27c3f1fafe7f9891c3b1c8cc5f1b0c06614ec8621cea79451810b708cf57b20cf6603b4361e492611c62b1c297594465b35d2ea75c1a0f088c954b0613b1e91c533017106e4a8f3827e3fa01030580b2d5c97592d16b148944e30fc7e8c8322e230ec7218b20482d9831782df831682d3830482bb82f0820982c08315829c82ee82a282ef82a882f182c582e57339dd0552c16ca7201104bf05e50403040704a304a506030281a04f67730070141054170410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,764,0x11c58e7664656d641dc8534241f1d08e5dbae3e55a164db1a5a75640b71de859d4ccaafae1c2f5333498dde92dc3878c60d1837117acc40634694b7687b9e0c9edef6e07b41f60f8821b5b5ad212f90284c420a103072839c1d21556b57b82089ee20d383d4ba25d20133dcc14c03401407141283ce82441804c826212d409df601fb0d586c433a1eb0cf868418a8ed05986241761940833cb9e842570dc09a43f43cb1050e407a438a8004023dde9ecf78a743e625c4f79971d3a8eb3054b6006803427e13f11f8cfc881203e8171102885beca6e537062c1a38d05d2633a74918acdd66ed3661cce4b26cb3841bc24b062f18b495061f251171c978d612623579aa0c302d935c1adcd8c6c31d51c5ce2c732398a8487c83dc35619ccc3667d31c1c98d5c6753149870cfe63a1de9a90cdc6263189ac470235b16c0c4c5d03821ef9c78b7c67b33c991c5e26be35e1ae4d7671f38c0eb84825ce185090c48c63f3679a20d126ce3429a1864269174c1778bc46093050cdc6709b514e0d4d36c29b4f98d3c7503a792e4974e2670674d9cd0e126f113a0a1c4c4e9a74b38e065353737b690471a50a299928a6d251347aa36919448a47c23e528851047fa3f573651428acf9e7d13649b592b5728b92bf82e66e477c1be13849be69784c4a6297630185d82ea5e7cefe76f3b5627ceee8993b9a25312a7993cd1e66f367a43d29e98af17a5bc1de3f123543bb7e28ab005742c99e4af26888c441d9312f7723bca27ef117903cb9e61730,
  (chunk 12160 (chunk 6080 0x29fe5945c217c0661605e0c03333e02a0a8738c912383a118420d83e130512105448cea47926c04f824bc151a06441d1381160c1a392e53a6fd41f7bd1144d181808c8b076c4298c128d03031952200d27f561c0849b7f27f06834728180c03c1f4406c9f27e1da98f14ff92b942c5b6b4586b8556bc538f7bdd744512c422ca6304700911b0f80681a00c632cbf30ca8144a36e479221030435bda2ef7a251351988608e04fdfc9fc1a0d018224b3d64792212aa9fa0fa25094fd82c070e51ab0ad28a1a41908ec405508b823311908b0d70aad78a63a2820f20601c30db0e882b2acc1a0c0340607118f610a4384229b82148709254960c85c0c05329c0c141a92f24658717d8c6361f19c6b0f8c02d0c5f50dc1806a1e874c3324a81e613d0f4bd4641525f1502036318a8308c38c21ea002d0c41a118181a6599b00d5d0e1a823068e50341b0600c0d8b62e8b09d2809b0c53c17fe0bbf898c20c44c203d0749b8e6637d4b1958287161aec00556bc8314dd817048bf05fe838598c63be611b48be351083f0f434b82007a21889678613b0211c1a8ae93f2fdc3486b7a9faeabda12899c034751e5ee7b4602288721446153205c0cbd305e92a0d26d8cd33c45a12f4ce1c0640c8301e83a7eab11308118c34243d2a0bd2f8bf777060dc38af2c0b413e513012e1f880f8031ddc47188170c7b20c60117dd620d068e50301807311c1751d5300d62a8a810a4a98276054ad1a23866e3b946b0761ce06623826015063d9b670321703060c970296a504ec0a9a32c3371c3911c2f0ec18066c52f4c12a0a092253de0c50824c41435bd3811308ef5fa4003a82986214c38028f8e28c03c040220c23060d82f03c23b0f430050120ae2bbafac19c0150383784163a0ddf0552833ec13f60dd505948374c15620dcf04f78372c166a0dc9055e8371413960daf04f1836fc16820dbd05a6836cc13ae0db505228370414e60dd105338371c15be0dc3052d836ec15a60db70527836c4102a0a3905f882b241b720805049a822941802080304038204c126608a305a7820041
    0xfa05a18be31f47089e0e1b084dcb76a4a87558921f899872122387b11031950349fc43105f83db86e6107388c00e8ec0dd6c0f3028daa281ab275ac26e3e2d048e830741fa31961de8aba2ead44f5734481a394e98358d060230301b06e6f648fa9af8b4466d5d5e97c83a24bd4cbc68d611075ef75d1144e7465b108b298c108da25d99927f9650c6b64f9da8a61e50e121f791b2a4aa11b0fd0eb8a9202bd2ec1f9445e9a8620834253f5d342c04e0a0a83d050c4390f1ec77c9b401810c53158922608e1545749f97ee1ac38464fd755ed09d04e0c990c4390fbcf40c1ca48d228260836206b64058805e0bfb0446cfe03814472f07412049cf450962615301c0a30ca9294aa5e0e8588d6e796634e7c569565796e5c4085d0df3c0ce328c674749da791947218c7019c4374548c32a4a52ac9f284a2588d6598d23716c578ce558c6568cb3b96099ce07c23098e88d87e4f515e97618ca2b1084a7e541c05fa1f791183b390507def4451398e659a1961db10a63059527f9666b7b193459ad858679be1d80a82a1a8938e700e987461501797c5f8318343e0c8372183d93465838c2c1d6878aa06b12cd818c982e91054bd853e41704525e4c74c0a8988c3a9fc6f071845b82ea3ab5360b8e9806b1548498c63d4589648e83118661d80d3ea260f8d8c264360dc380e43a83af7a2289ccb15c91ca32d8853182ccdc175305302ee358c74fed3c070e512afc6f071851192e041f7bd1144e646f64945996c4298c162d963e89f27ed9d7977580503566197c4eb58541366b9466cbcc8d0641d09839ccaa670a9ea632d715dcbfcacc3324360e0a837ac335db5364c15398022aa0fae1d57597a6a174cb72f41d08426ab9a26b9c26e9b3072df2b1bc610d8370e1f32d06cb2acbb32d5b58bb1a4b11ccaf19cab18cad195f77d8df6107e5d8b0769f27f94b67953e8da06f610d83ef7a22897a43b6214c60b2ca2e8c0cdca0bc390601906a67c3b01c8f2288541510811ee718d01d1841bc1c608887607a33504764d923aaeb54943c1f4486d95b10a6076c14e13fa1)
  (chunk 6080 0xdbc8ee3cb1d6bdb0a7cc0288c3295a608d8798d82cf88b688706768798779384750878ddbd8023c8ee3cb33c75af0c49f300a230ca5033a66bf9ae6e64cf985a2c551c08840f04072198301705f334c931ccb05c15064123315c319563295afb3ee6fb00ef15d771d7231431aa274dfa533056204645b4d38062442852809b600836206b6405c78fe3a348cf3342a0dae02421090ec3cc575aaae699b6a9a9ea5848c6c1cbc1d0bf30ccb358612a25a964a92ccb195e581a46bd6c410f43e0fe5694cb61b8af19cab18cad196776134cdb9f1783a15a5595e5b9713517437cf0338ca3191109bb0f43f081b288d9eb09f1ada65f346b6cc4298f4eaf9be0284cdf380601a030583631b53d59446cc620c2974f9d7532a062357060349c109c0737c2caa9ee0845910380e0320d4c533d58fe22686a129f9c02c3371e6f0d8c6d4d446cc3b424624f9d7d5667cdc19c2c182a82e0be7b996639926645aff4420b8260c828662b8632ac652b5f67dcdf5686b7b953aea22269fd417fb1017e020c28ea64e30c83b828366642a166a86699edb47920678109f344d20b273902410a82108c2807c5e0e1b0fc63557a769f86a12c469aa3a92a5a99a910431129c5446cf14a37510743b35afe70eff862950bcaa0cc18c481906e5d8fa3808dcd348cf084cdc169c0b33c07e6197c270a29da6c2aaa2729d0df60419098fe4138c9d26e2946c041b18c0e846108766b08da80678f616554294c858178300d83f9e0512485443cea4291299cba5b14a3699c143b358aac4b1e0ca3d349b6334cf23505437f108113e4fdb374b2ad2436901b0fd83a82a1a88a2a8d86ce31153d4fe938303a659865fe966b6991cc70170320c0661a51f59dfc41a2371b535cd9081b0fc633c9a49518d64454e94168620c0340dc420f0f7198c03b151fabf8c4761e8600c1de2b83e234f53f0918c5f378659866b152540fc1c361faabc3509c0667982d2064320b8180ef10722127e8d645b12380aa44284bfb1f932c4100430f50af5057482d4415fda976a24896b7d1e3d6b11b0a86b7a30900
    0x36403a74118462de5d789bc655b6a7e6f3cc6c9afb5289abe0284cdf380601a030483bd6b5d71e127c5cb35b1a8c1446ceff4f8708d7a5d941a129fe0f808c2a245426374238933f0e82a3a92a5299bb6a346e1e6b18d8d60b0c8c5bb898dd08e24d3b06361f8761e8600ca3a92a5a99b9ce3a8e29ba8560e8763e38aebeda3c0c4300fe416e364d2a5504219c2d7d04e1205e0f8300da320618dca71c528d0acaa0641d0ecd6c4b7406f6d97c62c3661b1a5d31c23737050869c07c270a29da6c2aaa2729d0df4cebc2f0cee413e0a0d98c638496403e108d51d495294cd47140ef6d7d1f5b08192a772dc5d7bf86224e1e294c52a1d85e19830207f20b04061b06e1c0721d61f8ae40e4b95b82994bd2b4c0c4415fd4b6ddbcc8326bdcd53e0e6f3cdb71b2a23666ba7db260230a0e84d996ada96b4d7375533654f341625d8e65b968378d85f986579505495765d94568d2fb8ce6f8c6fb0cab9b437b157d1e6b0ac0364a92f8d7cd8a830c706dacea795292308c49fed46b6d7b665884cdf380601a0304dd7a3e130ce1b0602f0fab9ada6282a1a8d09ce31d8580e846e683610e780fc6e141b2151af399b6631a526346da30c38a933c2d0c71bc70182ff5787d4107a7106c1d2ac441a8a0e3b04cb333656fdc076601a8c36750a41198835b531846275f69d6149c3a1eab81a0d1ca06030ba1deb5aed418a5db8bb10a627ea21c03180605828a2bba386135b07c68cbd9601a483611b66d9f68ae82d0c5f10635ab269eca668fc6844f5c8f43b0c02883213208071da4036118cc0d1caab4300ec181e0d2fac0302c13991451d389ac0ee340d997b283d488fd131066999a6844f5c8f43b0c070d4334cf341e70b83e1d55c454fd3d41a12e0996231c064e9aa0a886f62b903e8f34e2da1b20e9af849536157c1b85a188300d03710c400f0f640c66300ecb10d8289c16f60bc6edbc8ee3cb33c75af6c49f300a230ca5033a66bfb1e9b638ff86da330070193e40c05d7446c3f0780af4bc6ec1f8c6bcc83425884ff0d43efe3811345a5b9ef0b2a8c0c4843c6e))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1207,0x13289904c62c01608cd04c426014a5d25c709ca1ab3a45cbfa1014c4a22512e60af45469200bb3250aed17648ef48d8ff07fa3fe251a3711ec8db80323251aab8f5a8ad3d6a08be7f5bfb114e8cf4683fe9ff0b905c8922c90eb855c313f0a4c4f321910b49b2525491b819c0a4db26e9360b1e4fab10d8888368ac232119575ee112704064b3c5a06c9b7dc8ce4448893b55d8112988bbb3dda2ed2896449224b1118883b25d96eca55daaf1db5122771bc8d53372ba4cd262c13489a495cc6e55730,
  (chunk 5232 0x6376d189c38494d05c6c171d064cc191905c44188f05e04191d05d1ba57480e5441945057f44c5a12ac249882c260c7982b460ad682b5e0aec5da0a52c104609811038ba0ae2f0230440a4160790721e2688a990068174ca1280b4550930dc244478f9963422da19998772634919903500d4c5978338688d22120e43a028b7252499418a3320ee1492bc068174ca3fa7f8ff92540251a331482a3124a914d29e530ec5b433252499dc98c524af4c999120d0101a2820ba651fd3fc7fc1a1254020cca346629a520a894c29e548fc78135134490a79071cc450960dc23c4889513026c7c551a116e634949273224895e0352066294155f31d49900360525b80f03a03409879787f6280cd19d19c92ac28e85523a8d71b035474879092165d8d08b65780a8168a00780d4c59787f4668ce8ce346480d4902348a0aaf24aa4d614742a91d46b8d81aa8895c125b04984125f054cc15350493415290567413f104ff20047a7fe614c39211991d23c9880cc1a03548691082454869181a0889282503044808f501a3c4088ea24c66109060a1342a8590ba3b90d196332194752a57c1435052a4143f05104146b04560ad851fc0ac519771082105040f24483606e10ec45a33e0b84786e14e2a8168924676a2dc761d115a459c006e67c1b45a078362fc18a92f091c5b1d0165cc559767725d0502514807c5301a1628c4f1987f63f0e515631c401402a05a43c868fd1423fc7d18e394fc1dc1987f455908d3062bc18db0658413c504f1c188906344117f04eec188d0653c193a0b87402f2461474c18870477411df0404c10150635418d7065741005063741019043a410eb04d2c134d062c410df04d04188104024188b062541897040d81101a07008050330656410030401c10170620c187f040041
  0x458195b0640411150437419090453c190b06394113b0643c102d0628418f90673c102b065dc18a313e644e70351ca3e4e19d02948fcf09dd244744812122288586e13b1ee788300620c889113b84508a9120721c8fc519cf3b6771101d13bc8490f21632434ea051522b4dd9371dcec45a9073b5a5170316720bf4e633a5b8cf96a3805a0e116238c60cc21859d8626381cc3e61e0c6f8ee7622d11f90721e7497e9cd3aa7219f936d28e0170390708b71c62d53b0b419a308588c19c2d704e2412c7066aceb604df21b37b6030d5684011528e0c978300a0c3a831720c07830220c1d84107e0f0494304870e821642424928ad21c744c82120688590f2220be4e8c21b04ff1c12143341ece73b116a5ccbb9904240d4bd90739a5f19f381252494563b83a0fe9229952225c1d9830666c5b9051564308a55f39a6dcc80353854982e9caad4e0890568702274bf2c6ecde0214b3924145590d389a5141990524af2b7934068a74e124a518a3948298dfdbf4649c6ad95a4662a2548a79f8d9066eb6904b015fabd0725242c828ab3204501a9c20b55c8941262444786e5711395b2b4273724acda9ab37638ca95a0d2a31b79080bfe6b02004723c114e09ae09c144b3941271f13f4788725a4179505e5c178b05fec191b064ac5993d2c53932988495d874df50b3792b28f1d2c99e30d06c820cb582d220cb150a0a52b02a51a1a5b414d5066c36805122083d0432281e02006e0d83c7899d21e454c806e06a6d03d0420f0100361b17a4a8279ab35e2ec9f99e0fe4b0209b1301a503e9b32a97fad0271820b83831ea0b5082d460b4b82de42384808a11b3367052920c9591534e6a8379a810230cd65a1340102ff06c10c1e04207c482082592b2281f4d506e0f01b4d2040090110d9a2bb814)⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C9 := by
  apply Bridge.chamber C9 (fun a _q r => 2*r+a-1) 3 dom extra bodyF singles pairs
    bounds9 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C9 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family9

/- Family 10. a>=4 and a+3<=r<2a and q>=1. The membership period is 3q times 2a plus 2r+a-1. -/
namespace Family10

def dom : Form :=
  (.conj (.ge (.add (.var 0) (.con (-4))))
    (.conj (.conj (.ge (.add (.add (.mul (-1) (.var 0)) (.var 2)) (.con (-3))))
      (.ge (.add (.add (.mul 2 (.var 0)) (.mul (-1) (.var 2))) (.con (-1)))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.add (.add (.var 0) (.mul 2 (.var 2))) (.con (-1)))

def bodyF : Form :=
  O [A [G (q-j), G (a-t-1),
         O [A [G i, G (-i)],
            A [O [G (j-1), G (a-t-2)],
               O [.neg (A [G (j-1), G (-j+1)]), G (q-2), G (t-1)],
               O [G (-j+1), .neg (A [G (a-r+t+2), G (-a+r-t-2)])],
               O [G (-j+2), .neg (A [G (a-r+t+1), G (-a+r-t-1)])],
               O [.neg (A [G (j-2), G (-j+2)]), A [G (i-1), G (-i+1)],
                  A [.neg (A [G (a-r+t+3), G (-a+r-t-3)]),
                     .neg (A [G (a-r+t+1), G (-a+r-t-1)])]]]]],
      A [A [G (-q+j-1), G (q-j+1)], A [G (-r+t+2), G (r-t-2)]],
      A [A [G (-q+j-1), G (2*q-j+1)], A [G (-r+t+1), G (r-t-1)]],
      A [A [G (q-1), G (-q+1)], A [G (j-3), G (-j+3)], A [G (-r+t), G (r-t)]],
      A [A [G (q-2), G (-q+2)], A [G (-a+r-3), G (a-r+3)], G (i-3),
         O [A [A [G (j-6), G (-j+6)], A [G (-r+t-2), G (r-t+2)]],
            A [A [G (j-7), G (-j+7)], A [G (2*a-r+t-2), G (-2*a+r-t+2)]]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,1,0,0,a-1), (0,1,1,q,a-1), (0,1,0,q,-a+r-1), (0,1,1,1,-a+r-1), (0,1,0,q,-a+r-2),
   (0,1,0,1,-a+r-2), (0,1,1,2,2), (0,1,0,q+1,r-2), (0,1,0,0,0), (0,1,0,q,0),
   (0,1,1,2,-a+r-3), (0,0,0,q,0), (0,0,0,3,0), (0,0,0,0,0), (0,0,1,2,-a+r-3),
   (0,0,1,0,1), (0,0,0,2,2), (1,0,0,q+1,r-1), (1,0,0,q+1,r-2), (0,0,0,q,-a+r-1),
   (1,-1,0,q,-a+r-2), (1,-1,0,q,-a+r-1), (0,2,0,0,a-1), (0,2,0,2*q,r-1), (1,-1,0,q,0),
   (1,-1,0,q,-a+r-3), (1,-1,0,0,a-1), (1,0,0,0,a-1)]

def script0 : Script := ⟨8,7,204,0xb96802bff9690b95,
  0x4381bf838106f20dedf434383837306ea0f5c17c83b5079e0d241d7821107439115696f734c7493b0a18575797c9e8302d2dae92112f1388d7e0a4e7da7ce8e9eaacafb0b1e61d67696b0212b6b9fc1db5bdc4104969799c4dea09b9c9e9fc5172dc1b4f9cb6d6f710426b6ce02b2c82e86ea2ee698ef0f171a6a828a929908f5455562208aeb0b24611393c801ebd26fed4b4bcce26f504dce4f4fe28f7a7baa073b374345478c1b4117734c6c712c39b9c1d32ed9e20a121a2338b3d3e3f40660bafb3491113151782235f629251e632363b084c7ebbcd248c949cae189a5d4d5d66c707172a712e6e8eb5011b9bf301bb3bbc5484d045d1d21a2d2e2f3063146466686a6cc818a4a8acb1882a366e767868b8c0ca50914151649082224269010383c411c242c126839706969813f41028395047e0e4c1c8838f0412083c10c6b088616d4110c29a42218041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,6,252,0x7b2c24aca577a174d4e535e2ea50c0ea5d3c31217308c5c4ce22b8cdc60464e27711dc69c9e5f62fc17f856c7043828e54e543c637c1bec792a1e14f89ba51d5206f3d7211e08e5251248913912a8942aa9557730,
  0x81811e41694114417ac116417b414a413dc13b413cc170c14b4182bacf0763e1f9ccfb56b256a7f53cd59b295ac93fa9c3269389d82369b62d660a5963d1d06032f77a1dcf676a6402134db07b3c9d83b39f41a210607418e9046104e304e5060304aa5673bb19aad64acd3aa73fa552cd16709c57020d0606c38793e876421d5b180c59e0df9004b191dae859ab592a73fa69369d7f8f7ebf0d4962a3f8318cc8666d36da0dc6f0b452191e8cc30361d3cc7e48d86d371c06aea59b295ac9539fd349d77bc5e0e00c8b050330c1737951f867341a52cee74acd5ac9539fd349c4eb41b2da6db75be19210b4523d19860747c090411058305f3058f05f1057705cb054705ad0413048d052105af050905a9051505ab0403048b05c4e3721bcd2652a070141054164410041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,8,739,0x968d90a5592d2a68c78e3c91d98ed47eab4b80ac44b3d35816efb72de8a3f6ce0a6ce1caf555ad995eb230f58c2b4bd172cef882c695a9eedaf73c18be71f36f727b703da0fb4f5a77d3ba9da0f483e53d29e74f2a2b5adef757b984ec272144facbed422e1190898451f960e106b82fc1a69d907183641820d5076842c1de10d08783c640612f0988414206baf07383a20fdf56f9a7ccbe741a107941f53de14309e84a42650410fe825eee0e930b285851128876b03a542ce163446ae8d116ba75d0b58dee0e8601b00b800c013447ae95ef3a01bc07cfbe95f297dc7cbbf1c1fd0d686bc1961a30d2869c18e8ef47982d43161930cb042021c1120850440218f307997b4bf15f9c06e0e387903d41d34424b872239127d34bbe9d27657d3cc3ceda8807e1a20e1f820e42821450a481e4413e4df3cfa4080020010207e02ebf11f97058832577a8a13ba51d8d09d2633b74918acc546eb3769b324b26cb92c18bc62c31a92a0c3e4a230e92f1ac24c46af1b31aa0bc83be2df19eccf264717888f4d9e6883449b38d0a6861913ad87e83f21f98fd54d2a679e917785045e2304982856e9f8152a7d07503a792e4974e2670639a89d451050a29996253005864bda56d2ee4a52a14db0a8736d2a21538a9f17a2a812857684c5287143ca248fa47c2e6928ab9b7f5a29dfc0fdc46894617893669f54fad2f298b6f23695af0be15f12f8d7bcbdf9cf4e7ee4eb2e7762c09de6ede76abbba2651317993cd1e66f3679abce5e90f4a7a4bd31e96f07782bc11e3ef267963cb9e5b730,
  (chunk 15688 (chunk 7844 0x6d8584c2091c1c3a1b2b1bbef1290a52983b0f4ef6258a395c36424d671de3ecf587e1a591cb1f91b54709c285557185558bc4864891a4a6446919479150766139cf03c5e63b056ea6e7da7855920570bc10749d67606a1c60e3614a535b4210741e07b57578ef45e3b8fc2b0ed80170d4360e0912a2efbc4e5bec3a0fc4010442753052d4e93af06b6cb7284b2240cd314cd354dd38068200982c058a2a091676afac1d475619b519c3ecf52d4795451b72f021d87b1f07d1f9c6ab4efc111f486a68a0b7284b22411b4d81c96592c85d4696f2bcac1782ca869ae42424bb80a05915e9e4bc611561b72de63615048d5f583a90cdfd6a4987d9ea5aaa28dac97fe038016556920779413bce2ae2ac5e1f2e0ba9be1bb86338d1563c9a3685644a15e3e0fe2f088c6338a80c55158a8bf24f6b5ae59156570bc3ca1b874bab90b2229024236150ea16b7e0ab7e9725912050c95248ca348a84a298a869194540a54509439405c12059070ec3cbe8187a3615048d62ce3c0ef1dec4b14cd9743f1f67ab357b965721212694050944b243f0d5f08daa23b5e77cce33baacae17890242fc495248aa328d22a303a4ec1b22eab85618c6715048ee3c0f32a43f0d33ec8b2472a36a8c9172a4238d793c9d2c230cab2b85e182ccb42d4b677ad5632519387e46d8db8ce55918e2b4ae86af5bd151bd8761e07a9a65b5595e2f0fdcb79de5264eaab2c8ae17825204846ca1a4490e42154651a479150761a749d76bd3b4f53f5002e068200981630686e5bb6e86e1905515040d935cd9368aa320d02a089465294e548b0b52aca5284422403a2c83d2e9e0205214a534af10cf13932123c9a72a36ae2ad0d242b2178a893499274a0350daee8ce301b0a82e87e1dae58ed970f43a0fc42675d4670b52cae479456b9aed1a454191fba20a0290904c3c8f4eac742107a1d071bd9164c350da338c23b198792a0ba1f9971d83d1503a1a03f10a897522b280b5294902c8edd67ab155adce19066ee779c6ea571560c4327eeb4ae2b6498fb3a4ef2f08b773bce373ab8ab1dec4dd27d833049d25e24692a4c94422febf6f303a12836111a0220887047f82c9dcf741dec49d27d9789447b1e052168303ab87f2010b0180a1bf6d04009058b7fa038242c0a01906040890480826fc1b660ad506d882974187a09b306d282b841b460a6906cf8269c1b360aed06cc829d41b2a099b06c882be41b1e0a8106c58263c1b0e0b0506c28204c120a088d04c18360414560da1050f8365c14260d8d054583624140e0d83040182a5c18620807040a8240c111608d4ca8a833041c1931a9956b06615854105331e4814410ac634a663dab2889224040050583820041
    0xc0b21d2c59ca8dabc779788ea3e914230ad491883a120361104a13040866899e669945213c4c1244712388e43a0ea3b060543503b8f03c8f4e4b9197bbf9865b99174591de74e63962c926ca1721247a0981c190a0180a91a4a940605439371c230ad4b1f03a120520c0320db96114f61293e518404804c4948070b32d4b61ed9293ae5590711c8740c1c8725c4bd32fcb4efcb125a5e9406428060d05816860e4392efb6500b339697474e5c77ac99624a945591f167719645ded93a3e2dae32c8331795c0216040c32667ddf95728485a52e8e5cad1b6258a3ecf5c8c91ca956c9e6a290bb1701c12140320c06645df954302a2202e8e5c991bc912186951c94bcca4a4574902c8b58e6370682a060d8604f94173cf2c4b14c31f67aab85e0c0b02e0c0a867d9177e55c9a01880ba3952162d1b6258a3ecf5c8c91c921a5472529327558bc5715d61a389e4b5280b22413b0934950cfcf25a14059120259197a5d7c82e0a81a0604615352b8ab17814a1639902ad8d2958c240b52c85371854d4ae2ac5e2a1344cf334ca2909e2609223900d71fc871d3a7220e83c0f6bc778771f8769c200855ebaa3d8f23b070d4360e30fc7f201b0a827ca37131eb98b33a4eb3b3062dcb2240928b43d0e842b76dc19469150f8aa2b06a1b0701ce1f8fb9454354d493e51b8ae263c599d0749d4759d98316e59120493ac1e8741f88554d5113c4d888c0cf0b22b8bc308c42e2e4a2ef0d630bb8921b07e78e3f1d856b98686b89e378e8d82adcb73499882c8d1b427c1fd8d101c718c4daf58b1c62eb70f03a10042af5d51ec791d889dec4b147d9eb8d063bcf20d455adf101b03c69ae60e87e1087675479201a86d87e2d8c3849030ed6b5c8d2acae6321d0850cc58a89ca5e150c0720ec3d67197779cb0b9981f8190a876060781e71867e55980e554315301a86d87e2e1f8741d87b42bbc3c0fc3b0d9f680a067e9fc4f1484913047141a86d87e27798d8d8ce13b0ab332acae628a81cb8ad053f8761f874592061cbc46824ad2b8d2328a8146319dba0d4360e039c3db19c2761b1c6729c86ab1222d4b10e2beafd4ccab2b83d8ef3d234902a03b2c42a0acd662079346d09f07f178711c872c59788841d0761f54f554b32d6223033c2c8ae2f0c2310b8c2178589c254932689d2789812d24361a86c1c61e5d1504f946e2166591204945b0e07a2087450910d4360e308c3307bbef11b03c674a4294a63943a671c36424d10041109cb87e1a592afac1d5c351b544fb3d4791db0ec27003c85687560ab568d957d61799de7d9eb780cacb0a8348e1ec7c1f47e6424dabeb0af6199aa288c2e087d643ecf562d51559214a15e46cef2f0d87e1a8)
  (chunk 7844 0x5280c0ae8cf422e8192ca972cc5eb97269091a4a93a50f2bd308e842b03a0de01a06ba4814652bfae73d61004cf3842e804501400124250a1768c9f280a128b483892061de8c03408691a7f5cd7a9d1544207b06973c54191ccbb02484a142ecf693ad9ca4814050e9f3bce30fc35a02b8ab236a88ab8a979a6bf08ea421385708be20c03a0f0367ca4296f0d26729e190d00e55595c87e1a1551b547152f1f6484270adf00601a3275316180d8543627241373e57968324f947333eba12a08d251ab921a095c632495e212ca1a928e546cb454521bd86174180d9a4e9072c6d80a44249124b480af54d55f799950d5b4662d89628fb3d73f2276340d2344d6b5c7f1e47c2acae62a30ef3c98b693460a749d9a3030c06c2a3420632b4a0270a0290a8ef6258a660fb3d7523a4ecd1eb3ae60582204818ae27ca3c009015892769dc765db2585a24c572545974dd22ed78d85436307e9da41cb806819fc437869e8d920576a1a897180cc6a816c90b29521a2d0e5546f6108fa434b4945be4818a0286578864a9de71868e546d2157156544bc1e2a8ac5436307b59a61cb9f95da6b5ad72acae62aa82a3314345c6485a847d8a0290900ae3150d8c1fa5b58cf9ca5c1725d67f37c697166eab2bc9162a5e508fb2365014912920581d1b1b183dc6d20e567f3fd2b37c90a487dc346f092107b603615072e919fe6f9243e8de86902434214048160594b85a9583a0f9602a0b81a0603b59730ac0ce93b0301b2090674524b46060280a6058220481ab976dd9c005a15857771da16496748932ec9574d005816bb1008ad80060c0a8d13060a0b70602c6c9ffa7c9f28cb3240b220da1514cd674f16e4f94659964480bc04a8bd8b42c890283299c556151ec781485a0c0527ca32a1f771090480b32cb011432b2c2a0d2109124a667dde39c276541285595cc5465e70564832641b9608e23967d0c741d7330c07b1f07d1f9c771b3c69a30cb42b0b02d0ba4b4a0ef6258aa85b56660f891643ecf53a4e546f3d24492cd1b86aedf5426ab81225595e2f180605438ceee6f9696a77b12c51f67ae708fa4555c645bdc859140c1c6cece9826b90642806048605438ceee6d9ce5a0c16a77b12c50320d1f67ab672c4459d1ca8da3f9c29aa82a3084340ee480d9705ccc36703c96aba48b727ca32c8900e13850151519bbbada407075ac5a9dec4b1472a367d9eb9c23f49d564f9465b920591b699dd8c24b2d52859304290a69aae05595e2f07aa0a8cbf0d1719206244920c06c6a078719c769e30cd1b86ae50cb455195964a1509aae0590ef6258a1a556578fb3d454cd4760607d0a42ab7e0e88d223951b2f168320d460d5ca104b972c444945
    0x3540236c1aee0925077982e0410b20f035def35c0da490c6338a82b3ae198301405302c110240cecbb6ee3b44b0b4498ae4a8b2e9ba45de03b20864df83014040660c1304e983b770094477a10671b7bdbb7fd276fcace53bd89628fb3d77e247722a8ab6de746398f9c95c8695654771c5521a0e45920551bf4046158581685ce047907ef8941cbbe9dec51ebbf123b915455b6f3a31cc7ce4ae434ab2a3b8e2a90d0722c902a8dfa0259da70da76eded5c55950dbf497dce5c546b16159c95dd65bc8dbb4bee492a1ab68c34fb3f989ad1a062dbdde46d24b46161886419868cc6ebbd07de37962cef627743ec3d75591524f9464806247779da70da67c1b55c5595048187afdbd468e3ad2b63ecef2f0a925bb6e87d9fd5a593800ac24ef3cad3ad856c0031ea7c330c556ad1b16ded655d0da4f94654e00480ac495a64f6edcf6fdc8aa2adb79d18e63e529c95c868e555951dc71548683916481546fd00d1233e4ed38379b4a40c3ab8ab2a08d178719c872d7f47caf0541706c1836d7da00aadf521488b64b8ae498b24aba4e99769f70db994dbc6fd0055d352061dad6b91a5595cdc4a5240a19521a395512f0c32129c3f0d1ca8daa25e08bc34f240184e15b820c33618860641adb36a825c162d9b3bd89628313ecf5db75c1bd94bc34f240a95455cb11136f3a31cf79ca8dce4ae43490aaca8978452349528064e83b8f43ea118edb67076a07433dac1b1b75e2a68da301fc01e2158d5c7068a6f49f28e8b240a90e56c1244920676970550da12349528845e37841dd201b1b41fa389cc99a020641a9da70826588895c5598b3951b3bd89628fb3d4bcc551d485fa845f27cc550746f1a74006c547d064079f949b3c10c06c6c75ad9b49d20ef6258a24492394fb3d6769c26678d5c559504a357d4c1906a09888e946f152f1fa47521156117cf40074697d01b1501e191f960546ca74e8f0495c0cea6163fe4f946480d0c06c2a35ad8b643bd8962b402e4fb3d456d78ae2c0b16a36146e228941a0bb5334180d8546b5b11dec4b15a01f67a8aa2b6bc5716058964e3350599685a96ccfb19b1b1ba16a6532501585da5230641ad6b47710b7631cb889ee3bd8962891b8d1b484fb3d75148d254a21184ea39041d0901b08825098204510ec0180d8546b48de0077b12c50ac7d9ebaf15c58162d46c2596b25996c91a4a93a5151c8308c27a13c80e8480c836f5b9610044132b2dcb82e830d6a639be338d3493bd896295055928578e53ecf52f3584751f4882d84613a8a35d4c1d0901906dcb088250982050180d8546b52bc4277b12c51ca8d9f67aebc576bfac96e5c17531cdf1a2a0ab2bc5e6b08fea016d2a140300ca349))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨12,9,2460,0x13d4a51cd8e6b7348aaae9427973758d6c69633d08ca56bd335f48e2db79f15835aaa4026b735c9af3fa11de91b5c0938970e3fc1fd8ff4946b8e7f4a3d91404ac5c112bc95d66746adb4db156d26c32e3d69eb505a923116fafeb453bf7e6b53db468234490cb83ecc35fc91f7955c8922efe24872445b52daab88abc698170bda8baa15349f64f42909488a3442e49215a12ca93b5bbade16ecb7570a384eb9a53e6ffb801bfcdfd6d124fcb0459c211109115a46823491a8a6c54123790cc8589546fc254dc13753baab859c2b5cf6e1370db8adc42cb9344ace4529d04e85c18e08703b82dc156d870738356d2b682333b09d82ede77744ca25512888bc45a236ed7767aa41db0ac0548abf5da2ed2896449224b123895aa1ddbeab68884451d92ecb53c3b31572a9b56729e54f6aef53d450a296ac455daaf623eb2d566ac21e7eae15712a81532aec5962cad4fab2a53f2bdd5f0ad75835266e5b498a495246e5948fb95d26a913733b995cc6e55730,
  (chunk 12528 (chunk 6264 0x1e58c89181f81e28cb8cd9aa1d96599ac0c31fa9a99af3719212c38cf23a2cc2c62ce2ca2ba606f304e2209c1c1381826fb04dea0c64c18d382729048760caa419ad2bb2be9ae8cf2c52cd2ba2c82ca3b02cb1859876257657c47535a58c59c57459428b08b0cec41c72c10163ef9459486149ab4053ec63c3bc3e43e63f293b93a64664963e2532f064f209f44164082c350586e0b0ac10128eb8ea00d00f0a7ca5723b11e735328d29218680a02c7787c80251d71d401a01e464b20ccb413c28278704ef6080bc19a72b891a2908cd1d71af0e3a504b620959c18e4822c721f22134e2071af2512522012352022301f52901f02321ec28219c2845033e086a410d6821cb0438a086bc10dc821bf043c609a946dc9a49ac9c4bb46e0a2c80c8137ac804a44d09a7cd20af1ac88c8a0cd31a81ad1ae4b58a8c8ec8f0a40a70a58a1a08de8223f04482088d418e882279065360cd14135d35e9a5066bf29519b2e52e31e028f2e12de29a6c44e02891824e86c048c6c84ef19d23b23c4f42ac2972182862a62a923924123e4ac51e49a49648a4da4de4fa4fd2e72bb2b603c078034074c0972092bc12518249d063660c6041932824d10654e09ad9b1c8d1a94d19ac1a81ae9af1b039a1b08c36273535b3633603573500e6ad0639a080acad4acc74cbb009475c7500780680c00cc73ca64a8ca948c48d48dbb8bbbc72bb1cd13c537abba3a039abb43b63b56094082ebd064220cca416fb82df9062fa0b7b417708321305cfa0c69417187190533505d05d0a1489c134e94d3263490928d1d53043ef1d32ad18729b1d014c5fc5226925705b733a19533f1b669c60664d1e45cb860971412dc826490646a51a5363a020e33474a390b62678ace3c8a406bc75c7956c193d83283063d208d8411b58236d042ac0e014bb4abc7905318181c46d85581b8418668b92d8326104226084541084831730659010c06c0f80680f408038054191482019040260c6ec18f58324b0632a0c8ac10018318904cb20996c193182005047ee0c5fc13278317b04dbe0c934100b82401040120900c18d4831ab0400e0c5e418bb83175062e2080041
    0x5786593f33f43f563740849e5349b29c02a184c90875294c287f0a66c787ecab67f4acb1c7277274ad0c8cca2abac7cad4ad6c9c87c9a31ecc9e8769a11b12732968629cc85e93a80e98a81a98f3193149ac03b2c2034076074c0ae66c500513125d5e1965920fc0af4ae8af251e6ec058fbd0e921638652252a6ad334fe0fb10dd20a6f23f66f65fe55a54231630528d4e590d58a6d8f7d8dd0212794d14ce6ff7a292adcdf1de30a1f231e1f31fa9fb1fd2b2c71c9dc9d2b4323328aaeb1f2b52b5b2721f268c7b327a1da6846c49cca5a18a73217a4ea03a62a06a63cc64c526b00ecb080d01d81d3053a83255063420aab418f398b48a47a40d47c40748842f5658e356855d56b43e8f643143b2481d0557e0a19c142a8329f2b92e92e280328f1fc7be7da7e67e07cc7c877930318294693d3724e5d94663f125e51e6e255cfa63be3ca57d21947014416640a50d1ea6d8fc0fb4fcc13a40d148f9815e3fcf901565926e80fa6180f41226dd29f8a43a8d471200a4bca3a8ecda82882cc814a1cab9f4c794af827481cdb1f69f982b9f302a9f24dd4bf4c04a79ef9de4c0cb223f81f4dc01ea3d2294dbcc30242b9569508c14a304a4815174014979479b63df49e0510599029433bc04e90396605703e05503d9b745247a9b88fe9b995852f48a52050b47c5124845109494e855257052960a5a414af8295b052a60a53415148318d063460a2c41459828a7053a60a77414f0829ff053da0a7bc14fa829e50532a3de3ea5c534539533935131d2753145cccc193e82993064fe0a60414834898fc47c4860a8fd063fc10c11411811e18648e08611211a1145ca1419938331b0641e0cbdc19678304f060a20c1141868832d1051d51d814c7c18f39769a73f09478fe0ca0839b23ed3f39b39b49503eb3df3e63bc3e4272df2eb2fd1e67da7e73667e12c003b29f3060347be0727787d87c87cc4e57a5725f81861061820a60a78532b04aee5bcae8afc2160c12c782589063b20cb74b6cb64b58830f395f476c774a71dc120c7ccd84e8fb9568c38c13776430fd1de8f28f11da64c3f42bb3df6370ca0a62913729a89a7083)
  (chunk 6264 0xa03b3072c003407136807280a263ee72c32a76651651a30a5be5fa600ae0a4878079876a69ca4246820e35c77e75c7647d26a4cc618ef4eb47f0654e5948c790ed4a2ca34a3cd395c04194846bc94494ceb88c0fa0674d487b07bcec0f6c640f14638ec8f58f4a21e38321f2211826ee1fa74134e2166e535123420a20e2111972e476c2127386e321521721c73275a74874e75e7567367876050830e3c85066a669c7e246a32046458c64d9c7f0654e5cab461c609bb8c99149d04b18fbca317f1489b915c16dcea80e00d4ea1820ec056181ccfc6d9d990820371fd3960353a869e6083b0159340283208fe74c1c7f1830588c7912ce5c7801c4e64a2ca34a3c6bce7855841c6dc9b49b9819cece8987465c668fd1114e68d70cc8b20c64e9189982988c8f0cb0c70ce1dc9d11d447b1b89d29cc9cdb019519b8f818e1980a62063123123323460c44b39647f21f22045874d18f21734f28d28f3a045e73b1de4484443f461a60a62662b1f062c7727447506e2736732948c48c8c4ce723e63ea5f4ee4e88ea23d8c18e80e94c14e6cc34e66330dc4a185c10ac0ae9ce0b80c091891991090b0b50be0ad0bd1a45519a15c47e1711ae3f444539a35c3332202c816a31815a17632a33631c508c08e23208b631c8908d88d0405b46b486c87c88c9ac7f0650574a2c7805f8d048f0cbc8c0d68cd0d10418b20cf0ca0c74cf0c605c86085685e9e165822d5045b208b6c1175822f3045da08b941187833931fd1fa9009151e31e72b13029331e08eb18b182a7286cac48a4810a688f48f7394898af137687490b29537ca66ab68237e38121d2111f02ce3c811fbc6fc704941f89fc9f715c1fb4e44614bf14914810912832a11867d72047cc7be5232505213672c67c88087783a51e3fa3f432a4092664a24e243420c7e271a71655a54230d1ecf966d8f7ca451491ea6aa6ce58cf91010ef0ecb7cbf4bfcd94d580b069c496f97f9bb9ab0160d18720538652325135736602c5201865702e70500596640a54230d90cfae4a0f7d8dca44ef0f9270a3c1930a426b0ae030ca9f84dd9f31f7849508c58c14a35396434364cc56244c
    0x1208040b20cf6c102282057067b208118123e54378b82f5d0645a08160172e2adf2bf059eb83339040f60821c10458209b04156082b4181682d3f0597e0b41419e565f69f04d81605605504599c0439eb03d02b9ec9e602202c02e5c59045be57eacd4d0641a0b304166582ccd04142082c410478324505f5a0c0ec190582faf05f720beec192482dd505aaa0817818c6d2e181a2bf0192df01b0992f82b39056860abfc102d0359330249ea02202f03003103260e0330345c96081f3cf040a40a80ad84982572432f34197c8325d057b20ae5418c382ff2ff50a64a0b66b674297982095067a60822010cce439e79e898798598404897802902f04c05202c04f6ce6aa6ea92204704599c04302203d9e630de305ac20b58c16ab8204608d2d530b3093cf31005205e0980a405809e044f6133804008a09722ef96f165809409c0a25aa61a62649e2b62461b054cdc1872830e7061b60c59c19698204604922d2f0f94f5ef161da0da1014cc41991832ef0663a0cbd417d28328905e460bc94178c820a20b320528609d20607a0ae0860aa08892f3c88a5380fa0cb24147a828f90520e0a44c1486828ff066dc12012a618247fa4ccf1a291de23d4c0cdc240c94048336d04f7e0ca7c13e4832bf04f9a09f4c13f0831df04fb609f9c12db0389e20cd0af0ad0ab99d08330530716161042de0987c18f982169042ea098641312831f904bfa0cabc101a820360390a58a081b81c028f2832ed063f83282b8c1a76a77a7842d02e8c30c4a3ea5565725d100660276c2dcc3cbfa69e6d0c1420cb6c2acc0c2b42cef4ab4a8460a518591f5a40ceccf0098fe8fd0ca0ae3069de2fe9b63df49e9b90b40ba30c3124868fa95c97497196549948d8df8e00b730f3ed3f33f001b48f4840ad3053e601a48c3e49df47c47a4522db99e3030838db611e72ed34f1fc1953b53bc1072e880333c778311ecf94d3c7602b23f832a76a77653e5725d23ce69cf7cf9020c2ae77276cae258e519010ef0ccabcc023d47f47e9834ed4db4b2a4c98618947d00da2918780d182cd0138f39768fe9da95c9749713ed3f39db3f09c896503801b01a212e))⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C10 := by
  apply Bridge.chamber C10 (fun a _q r => 2*r+a-1) 3 dom extra bodyF singles pairs
    bounds10 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C10 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]
    omega

end Family10

/- Family 11. a=3 and r=2 and q>=1. The membership period is 3q times 2a plus 0. -/
namespace Family11

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-3)))) (.ge (.add (.mul (-1) (.var 0)) (.con 3))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-2)))) (.ge (.add (.mul (-1) (.var 2)) (.con 2))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.con 0)

def bodyF : Form :=
  O [A [G (t-1), G (-t+1)],
      A [A [G (t-2), G (-t+2)], G (q-i-1), G (-2*i+j), O [G (q-j), G (q+i-j-1)]],
      A [A [G t, G (-t)],
         O [A [G (q-i-1), G (-i+j), O [G (q-j+1), G (q+2*i-j)]],
            A [A [G (-q+i), G (q-i)], G (-q+j)],
            A [G (-q+i-1), O [G (-2*q+i+1), G (-2*q+2*i-j-2), G (-i+j+1)]]]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,0,2), (0,1,0,0,2), (0,1,0,q,2), (1,0,0,0,0), (1,0,0,0,2),
   (0,0,0,q+1,0), (1,0,0,q+1,0), (1,1,-q+i,j+1,2), (0,1,0,-2*q-i+j,2), (1,1,0,q-i+j+1,2)]

def script0 : Script := ⟨8,6,127,0x12c11f64b15a42e5558af10,
  0xe009ec13e82f3060e0c1410b821b04260a12242c36566846747454f50516a14f7052e0a626a734840b0d24821b341d0e5c5f026030201c2a2e6429ea08b17869808070c8d198914821886130e01fc91ac75506d4826490417d82a6defea41812195e0be415a5b6f06e905fa082c17582f1042208041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,5,164,0x1a78d205ff2eb1754ba8290941d4622cf730,
  0x28016e832505d20cc419a82cf062e0d0d151910d8e8cc79e9fa0463f413d8eab05e60cdc15b82ff06720b0c185833b0406085c12e8215066608041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,7,411,0x6a23271939cd870a3751af8bac5d67561b60cbc65e71f18f9c4cebc38d12c096dd37b017be0b23592abe1898e5c5ba18e6c85612b08d844c1d60e306d84cc2460f312281d54cac9d2e43b02030db043821e08b04662e6603b08d6c53e2fb77e37e4cc1e9f2f5aa381e0248c3ea1f40f987d63e91f38df86f837dd0428534538ea4a0a5e9298d8e5d1ad827173805d5ce3e28113e79bac4a223730,
  0x74034f8390838e838f824a8382826e826b826f83518272835083aa82df8247824e8354824b835782dc827582a582e78329829a4da72a558aa9be7c4b271c88e6b249b6ca20ace5acd973a5616c1a5c1a4c18f4868153ab5fea3502712cde72239af546ecc6646032a836823c834582398347839b839c821e823d8240836c823e836d821d835dc1928187e0866088a0da2086e0daa0a79c122cf44d4deaf26531d04c26a903fd09187a4121e82f72731d06946ace1853ce091194cc67bf676fa1c0d067487571b91cba6b08974423156a34668c2e30574db0624e8c0882a3319c874ed39a32986158b1566b1b8c159d29a1dc4e5d29129d88c99a323923a0b713970f5e340550a8ac58a13cfc54231358f1764ca9d0702208b209460942083a7a0c8612821883448215834682e271b91cb61afd784ba2118ae9b60c2624e8405029a403bc5deec65319a8c21c8243bd98e826a3099b3e44a6602b8681c66ade04d0100b0413054ae7949d422ae0bb60cbe0ade0be60cee0d0a0ac60bce0cd60d0e0dcee975230fc823d8f7cbc1048c3d0a04820a8253829282d483168372829882da831c835a827a82bc82fe836e828082c28304836f828682c8830a8370828c82ce831083718201820b82528367b4dac441b0e864380e08ba098a826132049e410041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,7,629,0x2a009ad4d40b853526121710d4138a9c673d1c84d0ee6a71ec8b2e3ab548b12d39ae893049aa4f5b18493b143805aec4126ba904492cd8f1fe0fec93cd715c6363571ad77479b6a1772b8b24c227969eb506c1a2f9fd6ff123e10e08e289d45b10e56d4b7a4932d822d116a9c03b01e6f11788b446dda2ed256ec4916531118883b15d97122771d24a91f489b995caa931730,
  0xa380d1b0556831c41a3e0cbd04218212c106e083b04290aa105616c930c411645d062a418ee0821040e8230cb2310ca1241820e4751bcfa0d8a8ab51410cbc20d1a2c8bb2d0c32c8c432d35998d9dc41a3059176581858b606781820ac82c8baaf8c4a18c744ca739cf0c9516386682b44196e0a88a2c26398f053504ad9052150561605adf454d1332d00d8c25595e87636619de4862e509326fa26020727806e5e9e421a21f79c9f69c1ef7c1f1b8c0b040a6aa1e61920bc8a66f2c41c89c1b8e4252a82609c288b8b025ca4c14281d2047c080d11dc731c03a2a2ac0dd0cf4c9d1ed03373aee64bce2b9610b89353ba765b896268ee398e0dc3a8542a8d555a830865ea1041220e44f1d46f414c00dc4b134722a1aaab1b875155418432f508208d0350472e8446859952251756b8905e5845f8a646915608855f51143233504a1304e1417d1712e5816323c526d98438c982654130e0978f4c792703913c751bcc0e63ae0dc722a2ad40955374bce28433504aee84c138511712e5816514396e22277e0c9f065f1996889441890595865d174220905e17c608a64590a215814457d432ea6c153a0a9f04428225c1132089d062d8be3fa027f09c3a08c1c9801b0e4260942108a360e02ea736c1636619de2d8fe4a9c67f94027071817c230956579301b9e58b80a787be5e7d8217dc25098ecb6d0c7f254e32e4f53a4a00e4fac0be0fbb1b3b8373f4ad3cc9afb3df01189ee3096e7c978219a8256c82a0ac2c6fa2a6819920da416699b04b71dac3212110e43414a3050f4464b86802020a588218b9aa780865e0f054199a0c290bcc70d6e6198a0729415e20af3057a8315c164d969881adeb8429a6689d42e8e8341fe6c211301b22f0da764612b4b28a85051f8290c14660cc32d8681a8403a3f9a6680402e8ec341fe6c1b084184b418ce08e704758236c10bc0e0c010880a4105e0c6b041a8319419ae0cc9040a8332c10120819061f8318c190e0c4106348333c100a0807040d82d64127a094104988277418760a2906448205c18720c4506238200c13de09f104fa8316410160c3d061b820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C11 := by
  apply Bridge.chamber C11 (fun _a _q _r => 0) 3 dom extra bodyF singles pairs
    bounds11 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C11 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family11

/- Family 12. a=1 and r=1 and q>=1. The membership period is 3q times 2a plus 0. -/
namespace Family12

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-1)))) (.ge (.add (.mul (-1) (.var 0)) (.con 1))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-1)))) (.ge (.add (.mul (-1) (.var 2)) (.con 1))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.con 0)

def bodyF : Form :=
  A [G t, G (-t)]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  []

def script0 : Script := ⟨6,5,62,0x1690b95,
  0xec0e5073833c1be0e33dd87516d834c1e20ef07683241d20cd04982d9bf28f7efa0730cb514d5565e108e6a4c3f6096d9ae84f208b04882041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨7,2,126,0x1810bb5297940d49b791730,
  0x132b4d2cf5f3c79f7f697699c19d77375fe38ba5718ef04041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,2,277,0x62033e6819419aa5555eb2359eca065c0115730,
  0x10181032400d45438b07e2d8744225148542e190d87c46268463420fcc0811e174fc392d1ec6b56bbc8e89659351ed129a55ae594db74bea1719954ee9213084c10041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨6,5,45,0x8b32252d957e9386,
  0xb00b705c830c18a09c83b1b70d91ca825c1520d306b82141360b506882bc1aa08304c82041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C12 := by
  apply Bridge.chamber C12 (fun _a _q _r => 0) 3 dom extra bodyF singles pairs
    bounds12 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C12 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family12

/- Family 13. a=1 and r=0 and q>=4. The membership period is 4q times 2a plus 3. -/
namespace Family13

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-1)))) (.ge (.add (.mul (-1) (.var 0)) (.con 1))))
    (.conj (.conj (.ge (.var 2)) (.ge (.mul (-1) (.var 2)))) (.ge (.add (.var 1) (.con (-4))))))

def extra : Term := (.con 3)

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j), A [G t, G (-t)]],
      A [A [G i, G (-i)], G (-q+j-1), G (2*q-j), A [G (t-1), G (-t+1)]],
      A [A [G i, G (-i)], G (-3*q+j), G (3*q-j+3), A [G t, G (-t)]],
      A [G (i-1), G j, G (q-j-1), A [G t, G (-t)]],
      A [G (i-1), G (-q+j-2), G (2*q-j), A [G (t-1), G (-t+1)]],
      A [G (i-1), G (-3*q+j), G (3*q-j+3), A [G t, G (-t)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (1,-2,0,q,0), (0,0,0,q+1,1), (0,1,0,q+1,1)]

def script0 : Script := ⟨8,6,140,0x8002d297defe1,
  0x21c0bc417982b505d60b7c18582e2f6b4e6e90d19a20b1415c831105f20a5414b8299065145494dfe2bec949aaa6ac2cc088577d924d5456800e1305393d41f82058606c7c8c41e9a1a9b23cb028216181b1f207a8c603672749032260c541323c1b063b048e094c18b820b042209f4646c7070a8b0ba08918191a420824262880103c4044fc20041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 4 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,209,0x5143744c8b8c64d327230249f4be25da3038a86523290a91d48893ed8047824791ca4ba8cdd616b0d730,
  0x19023706fe0c3c164825d06ee0b2c14c82a8ab8178583a331e220c4c128826f07420c541248269071a0c6416e834507360ab3326435282bd058e0b6c15767c78c6ea2cbccce61505c6b4c9c1306aa0b9c1c1832f070a0bcc1c3833b07120bfc1c5836d06e20c941b9836106ea0e4c10a827d06060a0e121723295d9c7cacc0eb474864848eff3d7da56d32c00c102821704f609919e7deadb530a60805829ca17d804462321ede08041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 4 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,8,465,0x98e4c7663cd0ba2d342999cc2a63a333199ad00679b3ca684c5361433559ad33ea0bd01264d327a34d1aaaab4afa585672990092046c36618009a063a07d0228089703d7debc7557ae812cf0404e3ad9d72a6062c3158b785b4e85327c92e48c6d47571b45d70a351b9a854bd45ec91ac8e05f22fa12826413249b314726c93689b04d8a66929a97528514cd796bee6e9465a6ef024812d60274513e88bbbc6288f1f58e2c15515730,
  0x3d006f10513053306ef06ff07cb04ad04cd07cf06d9067907e9ccf351387f0ecfce4148bc6336fb82c120b068461a7261f7fc7142ef9178dbee1e5733f2fca34d40646e20b66af7fb8222533d3065029733cd44e1f660d8744a67a633d7ed44a67a616efebe1fb098562bf9e85d98341f0985e28dc64300c933319eefe7a15b279df8341f0985e28dc64300c914526bd5e9f4132f06533696df42efc160d08c4e139a2e1b8d0325caa562ba2935e7e27a7d142ecde20b068462709cd170dc68192c1b82218227839c828e4e9fc1a3d3c7f06838294836e83a4d3e9b4a7a3b9d0e420fd06e505116dbb79130563374fcb7f9e798a45e319b4994799caa2423be14b86bbcde8c2502607c45da0da5a15b3bf3c10098303b8ce67fdf8acd6733da5a3e4724483429178c66dbf78e7f890a914b281116d3fa604a0fc1ac48a59417d26076e0542a8bbc287cd1fc4e980ce3c705aeb06f9acbde743a2c1b0645394c92846190cbaccde443b70138e0322e17d9e170f881f158c075ad45268ae6766289faff806704219190cfb461edf73bbde35de898504383c120d287f0a9d4f6a7026a28130396cb9a9c1e093a834a1fc4a391fa9c096cd4502608bce03058347a7928833f8980dcd45d8091483c7835683c6835c839f831a83a082d883a1830e83d0835083cf82de83c0836883b9832683ba82e483bb836283be832083bf82c583a2832b82ad83b382ef83b4833183b582b383b682f583b7833783b882b983bc82fb83bd82bf83c1834a83ce82e982a7836a836b83b2820b823e8374827182c76432594cbebe6fa85f321a75c522f6c499d52a88f2a50362113f573034d86c45c8a4d15cce191b8e357aa2d9a91c9deb1fd296ec7634a061261f40a0f1b9d30938981c3e2b180e83233c864f2a9844156dfd332eb4a45e319b4985458311b667399acdf473c924ba70be6434f48561911e4f2a882af4f5a522f130e0220a152296501fc289069afd86c7308a2b8b8322814eaf545b47130fe5041e3316a12e05821b0e87f2d97cce6f5fb1e15eee6a1d70e00c1014101c10241054138411dc11e411ec137c13741b4c10041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 4 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨9,7,268,0x1a10dc52307223a8c7a23d2950d4a6a508af44ca2d081e9185acd8991ae8cc80e40c091a4825e44d866cedce8caafa57cabe85dabf8672244a5fa4e1dda911788d3b45da512c88829e1d98ef977b2a05504a837635cae93372ab98e162931730,
  0xc0089e08a20bde0b9a0c6608960b86097209c60b79f4287709d443218381cd1912a59553a0b0565053b052f0630fd3cc5c240e0bf20a4a0bfa09ea09fe0a3d180a0905d5050a86050283158b17219b9f314140fc4ee516882d4170bdc44281689c33e4a2281109c5a1a0306170437061f05ecf57a434b914ef04d105e10619042f060f062313793cca4581fc776bbe1eff88afcd01b8908c427670161ca3f28384b86d28cc6fc41d91159b143b28ac73763fe1ced77c3d7e680d8907e532e1c04d10642ccab5a0c260c220b8a0aea0ad20b5e0b6a0be1f608381d04f22a9587e11b3049705e3042cdb86436c41204169c122c105c1694175c183418041024174412ec16ac1314171c1724102c18385e186e38850541854101c174c1014106c109b75b81007050d4173c100c106416a4168c10041⟩

def graph3 := build lookup 1997 (Bridge.missing 4 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 4 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C13 := by
  apply Bridge.chamber C13 (fun _a _q _r => 3) 4 dom extra bodyF singles pairs
    bounds13 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C13 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family13

/- Family 14. a=2 and r=0 and q>=4. The membership period is 3q times 2a plus -3. -/
namespace Family14

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-2)))) (.ge (.add (.mul (-1) (.var 0)) (.con 2))))
    (.conj (.conj (.ge (.var 2)) (.ge (.mul (-1) (.var 2)))) (.ge (.add (.var 1) (.con (-4))))))

def extra : Term := (.con (-3))

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j-1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G i, G (-i)], G (-q+j), G (q-j), O [A [G t, G (-t)], A [G (t-3), G (-t+3)]]],
      A [A [G i, G (-i)], G (-q+j-1), G (2*q-j-1), A [G (t-3), G (-t+3)]],
      A [A [G i, G (-i)], G (-3*q+j+2), G (3*q-j-2), A [G (t-2), G (-t+2)]],
      A [A [G (i-1), G (-i+1)], G j, G (-j), A [G (t-1), G (-t+1)]],
      A [A [G (i-1), G (-i+1)], G (j-1), G (-j+2),
         O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G (i-1), G (-i+1)], G (j-3), G (q-j-1), A [G t, G (-t)]],
      A [A [G (i-1), G (-i+1)], G (-q+j), G (q-j),
         O [A [G t, G (-t)], A [G (t-3), G (-t+3)]]],
      A [A [G (i-1), G (-i+1)], G (-q+j-1), G (2*q-j-1), A [G (t-3), G (-t+3)]],
      A [A [G (i-1), G (-i+1)], G (-2*q+j-2), G (3*q-j-2), A [G (t-2), G (-t+2)]],
      A [G (i-2), G j, G (-j), A [G (t-1), G (-t+1)]],
      A [G (i-2), G (j-1), G (-j+1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [G (i-2), G (j-2), G (q-j-1), A [G t, G (-t)]],
      A [G (i-2), G (-q+j), G (q-j), O [A [G t, G (-t)], A [G (t-3), G (-t+3)]]],
      A [G (i-2), G (-q+j-1), G (2*q-j-1), A [G (t-3), G (-t+3)]],
      A [G (i-2), G (-2*q+j-1), G (3*q-j-2), A [G (t-2), G (-t+2)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,0,1), (0,1,0,0,1), (1,1,0,0,0), (1,2,0,q,3), (0,0,0,q-1,1),
   (1,1,0,q-1,1), (1,1,0,3*q-2,2)]

def script0 : Script := ⟨9,7,342,0x8094001694bef4633fb9fe53df9eebf8a23b112,
  0x176064b064106a3063106a10627069f0617069d060d069b06530651055706cd678dd82cb19a3c7245320ab60c2a1766a0c3a870c8808a350acb608542e821d590413062f18a283058301b61b1a24cf4a532891086ac56ac81b3b9e14b4cd46b5083371ec160c06d8698894458ab66a359b1427051913b9e0f2a53e29c35429c7835d6c2d7ea34f92d364113832ec4ca556ac56d7a514c93d2ebb088aaee3f20a41090ca556ac56ca2bb15ae42292bb920d83d295926a5c85771289d10500a0c9a971555d0243065d886ac167c163415ec1a9c17fc17cc17841754170c16dc1058301b56aca250d4b44206b41b3319d403ce4733a1d54814d14a058301b563aa251157ac06c654a09fd0081412a02a110a8643aa42d450b4fa6a00e6660d880ec1134117c11ac1aa411dc120c1254128412cc12fc1aac102c104410041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,405,0x3339998cca6443921aa8e346a636c1b6e4b46b6360495cc646589303aadd6424a715b8be4ed27471638c24ef2759399b8cd246019410d24bde5f01479760d2a69c14e8a7a50127e93fca2a51951ba8ea446b8249f6c93645b00d8148823c11e44b847424211ca9062bc2fb4807015899bbb222f730,
  0x19021b835d823f8248824e835f83a78269838f827683588271835782f383a882cb66336bd62c8562ae1b339bce8412812833434ba7d353ebb5f3b539621b1f920e2970cc00d354c793793fec5a54be98ce6f3a2c69d610e9287c19202413576bcf265e9a3b69b6dcaf58b0985c306c4867379d0824a280668d630d53aa37165004b8826938a161afe1962ff6e25c54760aee0b920b2a0bc60a720a820a7a0b020b120b0a0ba20bb20baa0d420dbe0ab20b5a0bee0a894760b0d62ae67379d07c47268983a199f1e8355c7636ac1d251c4826913140ec199a3b826483638287831f8230825a827f836d823682608284836e832283a482339e94abedf9cebfd1caa0d128b1ebcdeaf97473afd9cf4d14dc05f295448205d0e896adfba516094aa65ff0181b4a6d90ef522b5aefc5db912e5d5cd87edab434c82512a578bddf166dd5cb89dea4ca9380c0ea56aa2532081c13062f188cc6a371cb8dd6ed9fd02b9b0fd261cc40292214cd8791e9984446372f5995f0f108d45dcf2090b8ac65ddcef4cc6b72bcac575bb67cc46737a049820220f44446cf078845ecde2734ce3033a0d1e3f5daf411caf25e32e339a1b3f8370832d83648309836583338366830f83678339836b8315836c83288368820a835182898371badd9a44c398808853360f4cc22231b83c42356673759c9b9f399dcd32d98ce67d7ac55b688905a7c2c5cc325428aa793d2bb5fad8905a4e2b9f4322ce875b8dcaeb62b057324ae6c3f5f0b46f408f2b75eb199899513bdc4774b9e9eb737b9f5e2f57f5eb161f2394120b466743e204bc582786495c6e575bb2b9b0fd542d1bd02261cc40292214cd8791e998444637078846acc329e2a7bba950b994dd6724b97125d4806082e0a220d72b425279d45c583ee584ae9c750b9ad1bd0218168fe2a2a1e84e513be5d8d4faed7d32a2199752e1977a0b16780505c0e576bc9f4ffb12072d9551292c3832e0d0324705881a17832140b0536c84b83a6c10041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨11,9,874,0x9974cbf33332c9984cb5a70d3769ab45da2d34368ab3d99eb33f67333919cace369f34fda7ad0e69e34ada1acd2648b342692d0f991b34d9a2c4f677b3babe2d0c69534ee645321667d52282733a99ccc7e641402aa8d19a8cb598a5652ae9854c4a61881c4141b808b824a1b408d4332068fb30f787b057024a12209086bc2760f1065832101a0f301e80f807603c01d03b01da0ee06a86ad052fb27ba9e90f5c7ad7c83de9ee87a23d61d34e9e75482941460a080b0121fb023c11d0930490f047843c19f74fd604e1a326e537062c1a39a686803441a08ce536e33d19d3a48c5662a16f3a185b42db3278bb05db24b1720b9648c62f3889c40dca6ab3391840e386a93389c94e366a736e1b80dbe3693639b113989ae1650bbc6be3083088bb8c766371ac8c18c186355010d6060a60b31a1714cf067a33519a0cd264636b1b64dba6b235d1b08b88676759bad13449a1184a73460424e4bfa5052f850a299a42d1e28ed4b9a5a52d09674ac95ed2de96e2bca5ad2d48e2470237ca8c9584b6a5b118cfee2bd2f292a302b816cfd27e73f26e8afc17e2fe280aae8a02cbbc5b1ce5270714e8a04505e18f4379ebc7627513377f3bfddd911d8893b0ddbced5766c45de111358a24519e8d148556ad01e29730,
  (chunk 21720 (chunk 10860 (chunk 5432 0xacd8336e8b6c1a644ca464a316d630b3c961562f64543b1206f8df99603710adc898ae1b03f4540d21f09954126014a33c7a8766fa955762eb0662dc5e8db1322c5b9083108af58f9001c83b1b58e8421883386f0e82057331c5b2c69328e01ca3b47f84103a1281db726e00cc1a8361942796eb0863e2d85e0da1642804b89c461702e85f0c01858faea5ccae56632c176390620991442ac588e51e43e87f8dc19a3606009736de8a416f2a69816d2e222e480948330ba454bc97b4a2ca9678856da518e2d9634c6dbb9482de47092978082074250710761903491e234de1bcacf6540bc2c87e06e184428193c222092c2ac4988a9230a4852892a2a84542b1c5b2c698d9486ec18b79252f09982081d0941c41d8640d24b0ab1266e048c650f11a23dc8a917232dd5ba3720b81742f05f0c2ba9732c0582ae5958b11c0394790ff1722fc6e0d26de33d808110420c42b2b5d2bb161ac457a2b86c0fd1f0264510b116e2f4660db1c439c800f512e681983506c0dc26a555beb75842bd4b2c78150745cc2d85e0c5196368591000523c44f0a71c0395b98273c3c9b702638b658d31b6da1040e84a0e20ec320694f6b45683716e0c215cabd146334798ac1ac3ed900ca1e2278610ea164370800bb1c8280620ec13830074097580c02d07f032112f31e6400d8300840601683f81914ca4650f113c29db70d54b6b984c8a2156b742e8970663ec7ead0658db44296638b658d83d0cc3e97604103a128388690f8205b50a0138dad960370c2db5b62d01583584b9b00704834105e1643f28204c1403b25451ca3c0e84a0e2a40348410761900c9314428d6cb1a636c71752d103a1283883b0c81a42085605e06490058221e0905822b86c0a812e2942a9264497d9032115c360540300b42944b899136a457505c0320d14e29d30458024110d048241495040041
      0xc0510d11ee33c7a89714e1d6db1c5b2c69c60620ce1bc40ae20360cc2084a076989438192bc58ca586070ae0c5393963c70170580faa014085e10406441382c299132a942f64c8ae1807185b13128728a52dc6b8f22eb6c1238409c141712d52c64f1bc1c71c4e8a4a6052458dc182404c09d6e2d65a60a4c132720134270500a2ba97327a5b0c64298991442c4700e51e43fd5c8be19aca06e0ba12e60a58740ec1dd3d2d55b0c643cb08572af49e16417c398518cd1e6ca0590dc200de05d0e322e25d748993c59530ad4638b658d31b26e580130500ec1040e84a0e20ec3206970ee0ca5acf716ca8a814d29e995b80ca1e2e2908370c2215b684658ca98e2d9634e24331b292528570d81fa2a0690f82a01040e84a0e20ec320695b65341994f4cae21b805d0be1804f0a71a23dd732e3610c7c528cf1ea380728ff16c2f06d0b214025c4e30638b658d31b15c3607e8a81a43e13284103a1283883b0c81a5b837214e308688ea1ee2044188414a33c7aaeb572af58f899162370800bb1c8310760c01d025d713a2764f58e2d9634c6dc22db70c294404103a1283883b0c81a4a003327c509b80ca1e229c688f770adc84088210621575ac4586c5d5cabd658264510ab16239c5c8e217e370800d81fa3487c0cf1ea25d805d0bc17c30ae65c6b098432c1c0394790fa1fe2d85e0cb1b426c5936b2a9958e2d9634c6d6da8808207425071076190348336e03287889e14e308688f7702dc82e85e0be185732e3584c21960e01ca3c87d0ff16c2f0658da1362c9b5ae6f6c716cb1a704158da650820742507107619034b701943c44f0a7184344750f76fee01c0b720ba1782f8600c2b9960ac0610ae58fb2c1c0394790fa1fe2fc5c8b21b82806909c19edad808210621042ac4586c215cabd63ecb0738b91c42c86e1001403107e8d21f0270600cf1ead)
    (chunk 5432 0x20b791c2805a09c96223c508b50b22003708d13e2cce8d662521583587dba4380d42f8834f6db62af45ea28c668f313c281d089c1252cb8a514de9f13e979260568bf378160d8300844b4dc42af45ea328788c21d42ec720c41d83a0600971a5eca837929a10faa4c4966ccc19a83526a8d59ac35ae75cf36701e031812ae5664c0ad17e7385d18416ad04dcc15dd0500c167b04dfc16790535c14db040141493059c4140f059bc138b059b4120f0444c1025052c410310533c102b0534c10150515415e304d04168d04f4415e504d3415e705064165b04f14168b04e54165d04c44165f05094166105124168904e84166304cd4167704c741665050c4166704eb4166904ee4167504ca4166b050f416730400c1017049915c300e71ce852e05c56d2e259e0cc2eb8b6daca9960831085d8570d81fa2a0690f8572af5841731b84005917563ec745d8e41403107609e1843a86009c1d0e51538c732a1143a5a7165e5cda7b5a2b419039a63cae55eb08146334798ac1ac3ec5d8e41883b0650f11843a86e100164300740974a4e4b111e2845a932921296944a416f238500b412a2a84689f16622a51900a04bc2704f05638b658d31b7181040e84a0e20ec32069730e5c768ee1de96d732d758ab742705d04c1d8410336e274628c7190c716cb1a6369881805a0feb752e2c55841040e84a0e20ec320690480cd6c0820bc1403b0193ce59c602a0a81e99632a2684e8a19494c05b1438ae1b03f4bd95e2c6e41c738d706c98138293645c9012925eb6d8e2d9634c6c1805a0fe0a82a07a658ca9c601b0480cc2084a0e20ec3206915ce54e8d81fa2a0690f82ac5ecb626250ee40a294b2d0c98298790a21ddc3b920badc441083108b0d6231758aae55eb08172388738bf136370800b2728e4d8f1622d4454b3301943c4538d11ee294678f512e249a9395d6d
      0x527a45451392c4508b5265736520b79402d04649f16622a381e866044118372590981cc100440d80782106a0323cf51ed3dc2b06b0fb4f09f93fa4e53ca7d918b21b840188315626c44200684ac26c640ef07a1992c84f17e39c5c8e20e0131d52513632077a8a516a31333646ae2e4710e717e9b11b1ee75642dd7908764ed97fbb747660d1f2435bcd041988476885d7a666ae7c0f89f34d87b96fa382160cc843b6548ed441110ba178302ff5d0a85a5a3b4648f8f99fb30635da2666c8d5d1b1ee73e60cf81f45bed6db1b5d0360902607308814c363b007a1982306e0d4d44210546e2145023e48290d742de600d01a103907e1202701b048ecc32a985321c0343712a4acaa97a74e104d8c81dea2945a8c4c8999499f63f07e8fd8b91c439dd89117e520b791c2805a09c96223c508b52df5debc1a3bab2344f8b301b0480cc2a060108ec1d1a956b4a2566ace0981cc2983b0c81a428b7107e105702e7590a4546982602a0690f872811d69fa3f6bbda3b4c0f44e4b111e2845a9328772905bc8e12528053cb41750f24689f16675cd68540d21f0e5101762e6e801875758a413333e258558bda4374ec017ca9e6209351a9ed3e68ecc1940ea9b1ac3662167b91b10852ebfd20a3b73e60cfa35b6c61e4540d21f01ddca07a6a26537411483387a09708ea585adf06806c1239161a2907a097163396fb0d03609019b910e6c0d9a535a4e95a6b1c5b2c698d8260a01d81b0601081040e84a0e20ec320696e360598dd2029c939a744ea9d93b8b91c439c5f89b1903bc520ce1e82b46b8fc12f5d3aba64cc4b0ab17b74ebe58023549a60d1d8d244530b9251506a114291928c5b49b9602ca4f48a8f4d8d61b310b3dc8d8841835fc8ec50098243a0a63824520a68824460a6a826a0d49aa3566b0d6b0255cacdce9302b45f9ce4e5ecbdd842bd5725))
  (chunk 10860 (chunk 5432 0x1403107609c2905bc8e12528053cb41751803a08d13e2cce8dd73d5164f507f9005caaf95f83907e120270640d2e89827860eb2d652c90a095020869076191b884a1a969e9bc60a8b2d652c96b41043483b0c813029ba20a240560d61f6f4821833f6d1c650f1790192d1837a00cb9251506a114287a3ec7e0fd1fb232518b69372c05949eb47698d20650f113c30875265176390500c41d82709294f1803a1d03cf78e2b06b0fb4f09fde60b2200f21825258cb1c1b0844b49456f8ca1e226d4528b518b34348410f406c120b91c439c5f83b0c8f1de63cd79cb947fbcb164c18282546e2129383907e1202705d4aa0d84225a4a2b196481b0481a432371221c439a514a8d695e30615c3607e900164f2068da1b8b7d73a7e56c06c1204809c951e50711a9696f8ca1e2f182a07a036091ad3c70981cc29851794f24560fb79051292c658e945668690820ec323a2143506b0360c02112d2515beb9d64ac60601683f81b0480e41f8640d2064abb8146334798970a1d83ba51578ad9830792003705935a78c30570d81faec0223e48290d742de67ed05a185d0664ccae98110842dda1080eaa5e985d5ceba0f81f64648e11f1831226c640ef514a2d463b87842e4710e717e4b0ab17b67ed2dd5ba74867edd7bc3600be5dc85e49a8d55123b3e660d0bb87844b0ab17b67ed2dd3a433f6c017cbbf7729351abbe4760ccc1adf3e059dc0360c0210961562f6498a817677cf04fdb4c1c9949294f2ea48ca697377621a5b413f690cc185104211802f954ad2d20a4d46a7cd271fb4767b4c18f13632077a8a516a31dc0b91c439c5f92c2ac5ec931502ecef4933f756e9d21bad600be5dca4d46a8edcf9833e07ccfa2df620c341202d09e1603ebba6c0ec1a71482de494a7975246534b9bbb778d3c200684ac0f0328704aeea824b062caac9b960232a1d4416
      0xdbe03e8d88961562f6e9c6be67be999abbe77d49b0f703d0cc0882306e4b2d888584c0e60802206c3e84200f0420d4f011c23b5bc93419a977d2885a0de20497da43577ce2b86c0fd3f67b81e86604411837259788ea026073040110361f03e60782106a5be0cdf4b0e550ecd202509e1d52a3910a2d85cadf5ce975538240661395307572230303234ccd74f726c3e842def1084768f14b2fb5f8bf57f35e15a35c7e0b91c439c5f89b1903bc5a1027907c961562f6498a81767c4f7dd3bc1600efdf0b4c49a7ed1d98373ef94a1f03e47ccfa34e5f0b7d88b156262781805a0fe1503d01b0480cc5c8e217e39df18a06b8270260730a61e428877774f91b00b278c3fc802e557cafc1c83f0c81a5d1304f2c29848360c02112d2bb0820ec323710d2345a0de20497d383bf544c2d32af86a42b86c0fd2601781a15c3000f032bc4554c38200684ac13c3a8704aedc424a12905bc9294f2eaeb831ea3da7b9383bf5be9394fb59648c94980333f02d06f1022b8600570d81faef8bbde7bef001a3246c7acf8b697b03783a5a7b4f71ee840f41d83bbd80f2f44c19793f07e8fdb47698d204f0c21d44e4b11422d4995ed8bb1c8280620ec138300a416f24a500a79682ea4655e3071d04f8b3100164eb9e335a60f686e0de0ec941b4a367a260cbc9f83f6af1a617173640b8b9b04f646d0dc1bc37db4a363067d8fc1fb5beb9d2734c69406c1203907e120272bb2725888f1422d4994328692905bc8e1402d0e888d13e2cc1c5d1a5456eb1ec3d73061c4399f83f47ed2a347698d204f0c21d44e4b111e2845a9328bb1c8280620ec138520b791c24a500a79682ea3007411a27c599d1bae578c1dad100164f19823246c7ddb4b687502d0810ae1b03f5e20c06c2112d1833ec7e0fd1fb5be939a3b4c7ac35a401b048278610ea2725888f1422d49945d8e4)
    (chunk 5428 0x62c81d8641b81a420c018047d0fab6380055d33586cc26c640ef514a2d461ee46c2e4710e717e60d1daff52c290670f415a35c7e09734400812716cc7b558a36716db5b08821087d17d3c047640fc2df15c3607ebfc03609019b537fe2f05fae7518c302404e74c208fa35b0e61e5f8993f0ff8fa35b0981cdfe8774cd61b309b1903bd4528b3dc8d85c8e21ce60dd5a3b5fe44fc0540f4d61b32df3dc8d80d824066fa5f429754e9347123b3067c4fa35b0a61e428bfa0eefc4650f1722204412a65daa90738997569c5d8e41403107625e15c3607e8a81a43e0650f113c29c610d11d43dc528cf1ea270600e812e6d6f8bc17e3000d824066b9d860c409c209a9bf11cd45a8054108145f8867e0f7df71212965c528833254550bcb0077ef85dda4d6988ecfdbe073e7c0f91f33e8ab1fc0b41bc4092f8ae1b03f5df231763912f35c624c516faac0981cc220530d81e4738bf0360901989b7e8fddb003d0cc1b9f986a382b86c0fd6a89449915c300b7d560300b41fc2a07a77e06c120330a21dddd3e4164fd5fb3c41b437173aba072191f9a21fe40081a515beaf972b5477e06c12033076190273f1201a537a7c4faab15dabf260568bf0dc200f10683f082b94650f114e10973b0a1e43e87f846196368593606d64928b12628ab1f4bbf1ce2fc4daa961e2b46b8fc7e4d502a3f10a24c5a8df20697d290bb1c832077bab141e9b887706fb88ca8650ea200d83326e580b293d7d63686e0de4a0d65f79ee7c07c0f91f33e8b9d5faba3f0d701c83f0901a4320737da911c23b478fb8fbae849a06c1983907e1202eb004a2ecdf62980d01c1f68666bc998961562f6e9ce05c5beb78f51f0470f803bdf232a1943a887d24dcb016527aa41f58da1b8379acbec3dcc01dfa4d476f81cf9f03e47d16fae7570d881204e0ecf89b8b554aecdaca993dc9351
      0x151013e70604410bd05fcc174f0499412b904c04125904ab412f70533414d8d61b341182c42cf723607a198110460dc965e04152101303982008814c360793e07c8f9c17b87d0fa97d2fc6060781e0841a96fb635c2a6c650f114e308688f77d0fa4120ae1b03f4540d21f0138590a57f633c7aaa782438841085502a8db0aa6136378810e712ec02e85e0c3025363583e07ccfa10b3dcb9d72b616ca4205b0bc18a3506d0e01ca3b47d0ff1682b9db2a075626d04146b0d9a08bf93dc8d9e012f2604c4999f03e47ce01902b0568ad95c2ba93d3e41181a0f4330220dc964f81f23e67d0fac1328130398200d81e56fc0e5c8a6db2b5003c1a81204e1642b86c0fd1503487c0ca1e229c610d11ef049f43e914afec678f510421553a81546d84712a6136378810e712ec1b6bf1562d4c802507f837040601089689c96223c508b52650a8520b791c2805a08d13e2cce8e069f03e47d0faadf81cd75afb5b036090260730a61e6078518200ec323f10d2ac18215a260f897a562905bdd1a8e81aa00f905e606abc9815a7f238be97e302b7e072e1568ad40d82407219034bfa1c0fc20ae45c2c14ac17d260fe44c07810d61b31ee46cf00c1c0b3f07ed83c0c56ed1da40b214633479a521b83287889e1843a85d8e4140310760ac1ac3ec4e0c01d025d3c0a6024c018260a01d92a28e51e074250715201a42083b0c8e887a8055a7cd272b20bc568f697e7c0291c1f13ef01e0426c80842c5a0de21100a605d0c1021743584648e0f73c0124c8ae1804ccf7dfc92c2ac5ec2e85e0c0e9d742a2470939e01ed263fc811031b696dacc063dc4c8ae18078afe46b586cd010f723678060e029fb692289995d302f9c22384768f1af26c5d0b792683d0cc1b92c90b07e1200d8730d8420352977d258198365beb78f51f04648e1e0495be9c54db03534c11829f806)))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,789,0x1a38d1a9cfaf34a7aa4f29973c3a50d0434b18fb971cba348b8f4a71cff29b71fc8b5c7d5eaaf0a26516841020712dd206b584603fb9fe48bc23b22e88764755be24a8a0cba049024ddfc444220f10756c645822c912e706ec3768446e234ed1775c446221114771d23e913499a445ccae63733a485caa931730,
  0x8a04448221c10f60dd30423821141c560e6b755f6549589f84a1218c89902a01509e9573cc8cd081c2e362aa162a2d97ba15161ee2989e67891e70bdd023e2c2321e651e36cbdd0a912b709c2b13bacc809881090ae09cab186265196e6598e584097122f8c8f3196709c2a370f70512e64178965197620bf5b97be5eae38f86e601ee082689ec48984b0fc3ae9c96fe0b0290a9ea749a51781cc591e34132a4363131328cb6dd204cacacb387cb13f6d97ba1e88496278ce518d843210dca32932b2a206ddcacb33fcb13f8fd1d85c418946394609815d97462154d001954ef743b0f11a360d0306d48383c1b1a0de506a28378c1434c4ca0810b82fbecca2c0f9145be1462651759025a8601885c28c4c8f27206ebc483a304c20e0bf0ec65cf06e8c430a43631c8f250f714c4f04bb05b169063283c41326966379e66f2ef745513c50130b436313132320724c7319128497a651745da0f6ca10f745628d082694132e09d906108376c15faf7be1e8c81c796637c7703bfb1e9bb05c2b21c895cc3f0e651db695d930d7416c20d9b06fd836d4169a0da7043d16410681b5d21e8ae2b065faf896637c7703c7a78c170a5731f0d036ba43d15c562588c167b0e0f4590819dd21ee082ae21852b8c9b3a2ae0837341bda0df505a382b14158e0abb043e838686a1bced360693acd62081baafb300bc54c390e0bb44cbe544bf1a625d57d96c594c4a485f8d1021716289968a396a40a3837841be02d0ae590aa379843dd5835f73b4d93162e1585e1ca278c05d7c05b2c8551bcc24d358377412003817ef8966379d66b113e41be60dcb06e4831ec18fe0c71041b823041b620aa8a502b5a081d7ade8080236bddf8626b75226a02a8a54e0700e04011076282f06e3820d41b7e082906de838441b860dc50701837fc1bf20d9706d2836ac156a0e01040482fa417da090f0488828cc146e090505148366417be0da306db8318c671a46c1461776070060805040383798420e036100582054102e0819040d836841b3e0d9d06ca820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C14 := by
  apply Bridge.chamber C14 (fun _a _q _r => -3) 3 dom extra bodyF singles pairs
    bounds14 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C14 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family14

/- Family 15. a=2 and r=1 and q>=1. The membership period is 3q times 2a plus 3. -/
namespace Family15

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-2)))) (.ge (.add (.mul (-1) (.var 0)) (.con 2))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-1)))) (.ge (.add (.mul (-1) (.var 2)) (.con 1))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.con 3)

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G i, G (-i)], G (-q+j-1), A [G t, G (-t)]],
      A [G (i-1), G j, G (q-j-1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [G (i-1), G (-q+j), A [G t, G (-t)]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,0,1), (0,0,0,q,1)]

def script0 : Script := ⟨8,6,129,0x3ff9690b95,
  0x1d00a7c15082a3061d3209212e2a52426a739857182a4a6a8eb11c20c1c109826c6f090b0c1c303234772a0608a8b0b9d0412131439081e20227011edf0d5bcbda4c5acb59c6d54266a0a11ab797b498b596b38daa84cd7a7d2c66356f1b550912e2e40900b1990cd5bc6d54244b0415782ff05fa08ec12683010416084410d470986188c130c2d142618041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,187,0xd2460112c9760bae25614e89a44d528b94554720104048b844d5517730,
  0x1140a9c15f829505320a7415782b306da0adc1b782fd06ee0dcdd1399901691178f158ccb77ac6095094506d60d441b2830906ce09bc18982d706c20c7c1b182e306d20b2c1aa835f0406085c1368335395b715ca6be93568aad2c0a082c109821506a608041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,7,411,0x3301988c3a68cb3e280f32a66f4d12680ceb62555268b732999accda821590a5052868c3462aa7529a94f595a5e52f697610d0860228ed67693a11ce0e796fbb7c5be8ec677b31598a85bce85327c92e48c5bf2e248a245294d4a0a5d529850a299c021776bba9c9ce4a28113389ac51163b730,
  0xbc0e720e5e0bca0e8a0bddf378bc9fd1762d248d191f3656abd9ed075411c45152bf64cd926d166411c4e675b0595183b3a27198805b9e0c8a8576b17ad3248d970f99cd743a03ad5893574115b37993fa2ce33eed77ba8e87a380c44835a8241835c835ecf8202c1ba5cee46933190302609c20d6e09b60d76086c3a1eb7db844f4954c11ab25a2dad96db55a6f97bafd86c68c2e358391bd4b96c8d0aec839082b083708292837d82d4837e8316837f8298838082da8381831c8382829e838382e083848322838582a4838982e6838a8328838b82aa838f820b82ff833b839a82028341835583718237835383868311838782bd839882c38395830583948347839382c9838e830b838d834d838c826382cf83888204820a82ee795bf2c1b120cc5a19158a00c11a41304101c131411b4130c12997c8a0c9c5bac14cbe4c2c928ae45947a43d64fe8b3c214ec8338caaa410041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨8,7,191,0x3409a6dcb293c45aa4cd17cff17edbf7913a47f5c02daca0c920221110d6c4447224912e705117768c4b2223110771abb6913499b98dcaa931730,
  0x8409141c0839106fb1f25b6f696e0c5aca960a5d4be73ce3c64704a38373744784426ea81de1b161adb82d3db90951111d794979818cbc6b7252a2627af29333435975d04a14b16e93cdd3944422c173c45871926f90791179065e0c3c1b182f0e0b0e4de15660af416082cd06d20885b5ad2072a605c098a5d59d916585de0c3cc9be1a8bcc9d8ad835706720cfc1a2827106760bd41a082ff060609ec13e834d04160925d615f14990602820906a60a6a5a5034546054306aa081c124280437042a085c10d82397e1c2426283d1c5e0d6411a83510406086410f10111d093d066e08041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C15 := by
  apply Bridge.chamber C15 (fun _a _q _r => 3) 3 dom extra bodyF singles pairs
    bounds15 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C15 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family15

/- Family 16. a=2 and r=2 and q>=1. The membership period is 3q times 2a plus 9. -/
namespace Family16

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-2)))) (.ge (.add (.mul (-1) (.var 0)) (.con 2))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-2)))) (.ge (.add (.mul (-1) (.var 2)) (.con 2))))
    (.ge (.add (.var 1) (.con (-1))))))

def extra : Term := (.con 9)

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j+1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G i, G (-i)], G (-q+j-2), G (3*q-j+1), A [G (t-1), G (-t+1)]],
      A [G (i-1), G j, G (q-j), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [G (i-1), G (-q+j-1), G (3*q-j+1), A [G (t-1), G (-t+1)]]]

def singles : List (ℤ × ℤ) := [(0, 0)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,1,0,0,1), (0,0,0,q+1,0)]

def script0 : Script := ⟨8,6,133,0x3ff9690b95,
  0x3c015282a7052a0a7c18982989aed0dd60aa2aab3cc474829305fa0a3c16982ff00d8dcd515220c541098216181b0e5b168470730b0d181c2a2c2e7944606468f4221982217190547484957707172738154747589784f534a4c4d7628c505660a8bac4273b2526874c5175774a500c16181a36686a6c6e8a3070730b0c1c2a2e784a0a0c1c11d824d0612082c1088224262876103c4044e820041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨8,6,191,0x1c4ce2734918064f527c2ec175c4b029d13489b251551fa8d9029de3730,
  0x3201828371066a0dcc15663505ebfbe986482b74e5c4c5a479e975c8eb2124a0d7deaa30a5d723acc8058213069a0db41ac836706220da41a08375040a085413982d306c20c6c1b182df06ca0bac1b5821705ee0ddde1017141a91180f160ccb01827106b608041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨9,7,415,0xcc663cb0ed870c3c9a34d166834b2a58d2a021c08b3a20070032007005808402a62b3150b785b462f92a494449823f71925352829754a61428a66977c94e182af357a8b1c592afd928b92aef62e5173abece2a72d581ac145957431768bac5be28113378faa5552cb4159b2cd5e07730,
  0x2200a320a2a0ea609f20d8e0e79f37397ea85d9dd1b0f5055315f75b2749bc5e598bfe9703822c91c924bbde0ef49243df34477c7ab3cd850facc5e30b24b238a4123cea0f2390c7e3b1a45210fc783a14271a65c32f215e19809393ca32ba5c8e431f8ec6914843f1e0e8b86c3b89c549254ee7a24d7cc061e1f1184c2e710b7cbd9f2fda94966f01686f04cb05790508913f1e8ea172593d3880441e8cc9830b83608335837982cf83708311836f8353836e82d5836b8317836a83598369833b837882ff8377834183768305837583478374834d835e835f839a83a7d32f348f2cbe645da31392c98bb461249279462437a1d2e47218fc76348a421f8f074440b041304f361d121c2140bd6227170985ad048cd679935fb05e6e16fb75aed569bc5deed75ba3e6e75e85cd59f11a9b562f599dbfe8305a3cbe9a93480a82678230cf8b01a0d20750795cb0b8619f16062b18c8e0e4505c106bb053106c9063906cd05b506cb054906cf056d06e5056106e305d906db055506d905cd06d10405053d06b706b907290407041704cd047104030409046d04c90450350c83ad410041⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨8,7,203,0xb8e39d86949ba918b9213b353baf657ad26afd97f5a295fbed7f2472e2af204876c23614912b85bf9a4816e2442b1245c625311788b3b45e05124888c441d92ecb771d226933731b05dcaa931730,
  0x6204c2097c129825506fa0d8c123824504860d54154abdb4c8e92accda7bd4ab837459db4a957b38122971b9b4f7a95706e8a3f2489b485d56349ac412119083d6d7d8d3c0c9288e3704707c78544874384645841b28231075b5e46353f37503a84749566b66ea0787836706f870a86c94989ec754a4cc585c1ad826a680952aef53ae0dd143bd3dc2a1833d06ba0b9e8b8ac3785d0836d06eeeae731d6a86b070f474a58cd1e643b6b56ed0580ae74f9f979954336d6ba0e4b03339a016541b7b4a77372cecb58aa12ccce0b1e0e10d664bd1bcc648087f8301045a904e944298383de5f820a83910712081c1af820504360e341c5820904320ce41a08345040609c4159833b04f609f415e82c106a20d4c105833f066e08041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C16 := by
  apply Bridge.chamber C16 (fun _a _q _r => 9) 3 dom extra bodyF singles pairs
    bounds16 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C16 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family16

/- Family 17. a=2 and r=3 and q>=3. The membership period is 3q times 2a plus 7. -/
namespace Family17

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-2)))) (.ge (.add (.mul (-1) (.var 0)) (.con 2))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-3)))) (.ge (.add (.mul (-1) (.var 2)) (.con 3))))
    (.ge (.add (.var 1) (.con (-3))))))

def extra : Term := (.con 7)

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G i, G (-i)], G (-q+j-1), G (q-j+1),
         O [A [G (t-1), G (-t+1)], A [G (t-2), G (-t+2)]]],
      A [A [G i, G (-i)], G (-q+j-2), G (2*q-j+1), A [G (t-2), G (-t+2)]],
      A [A [G i, G (-i)], G (-3*q+j), G (3*q-j), A [G (t-3), G (-t+3)]],
      A [A [G (i-1), G (-i+1)], G j, G (-j), A [G t, G (-t)]],
      A [A [G (i-1), G (-i+1)], G (j-1), G (-j+2),
         O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G (i-1), G (-i+1)], G (j-3), G (q-j), A [G (t-1), G (-t+1)]],
      A [A [G (i-1), G (-i+1)], G (-q+j-1), G (q-j+1),
         O [A [G (t-1), G (-t+1)], A [G (t-2), G (-t+2)]]],
      A [A [G (i-1), G (-i+1)], G (-q+j-2), G (2*q-j+1), A [G (t-2), G (-t+2)]],
      A [A [G (i-1), G (-i+1)], G (-2*q+j-3), G (3*q-j), A [G (t-3), G (-t+3)]],
      A [G (i-2), G j, G (-j), A [G t, G (-t)]],
      A [G (i-2), G (j-1), G (-j+1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [G (i-2), G (j-2), G (q-j), A [G (t-1), G (-t+1)]],
      A [G (i-2), G (-q+j-1), G (q-j+1),
         O [A [G (t-1), G (-t+1)], A [G (t-2), G (-t+2)]]],
      A [G (i-2), G (-q+j-2), G (2*q-j+1), A [G (t-2), G (-t+2)]],
      A [G (i-2), G (-2*q+j-2), G (3*q-j), A [G (t-3), G (-t+3)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,q,0), (0,1,0,0,0), (0,1,0,0,1), (0,1,0,q,0), (1,-1,0,0,1),
   (1,-1,0,q,0), (1,-1,0,3*q,3), (1,0,0,q+1,2)]

def script0 : Script := ⟨9,7,339,0x919808bffd692bd47f14476225113,
  0x51c0d160c5e0c620c760c660c6e0daa0c320c420c3a0d2e0c72996d9342eaabb8c4668b1aa34ca9532af26a0c2a80bba345e8a2ecf06d106d3065106cd041306b76b4455ad960351ad4324ee783e294f2a63d07381ee975b37220d9603b9e0f2a53ea9c759a5167b45a57763930883422800e25138a45688163f2090c8a90165364b2d8966ae5b2de582560b1aa035c2e5752d09225dc924b499458970b95d4b45ca6c2b5595515cb10eb05aca656ae5a06ada22bf5caf5743672399d5482d0886a9833fa01028254053a52eb6814406eb81ccc68500344d62b35a070542c1746090c064348d08120985116101e1008a28250a860944a304778ba06434c35c2e8886931d229403341836bb049294ca81202407d8ed2a98a934420dd0e3ac54e07b8dc410b2536430f3190daec126a9b040505ab059f058d057b069f05ff05f305e105d505c305b7069d043b044d045f046b06a104770483049504a104b304bf06a3040b0411041aad04c3062b0130c16ab04c30041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 3 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,403,0xc866423209a00e326a53379afcd6b2563901c564bf237929491c492e2d714c9c24dce2a938c9be4da6e33491a4cc0260212d49ec6925ef2f81760bae69534e095c53a269135ca3651551ea8dd70493ed926c8b601b028f048fa474948916472a5552aebcc9b9901e02b13a899bbc5553730,
  0x1a302f382c082c282c482e882ea82ec836f832283048338834e838082efd247e0938a754efd7fc0e0966dd80b9d7ea47a2b5aefcc9d6aa53a7104915b2da3630210605a3fe88732d98cd67556a738824763d1f9157ec78cac5671d6cb686c482d19988ce6f3a1f1023b2514082602d0672e8671048f47e456cb6dbc6c60420c0b47f653c541a24e28e9f56abab1acfb6e4012eb159586c584c1988ce6f3a0e07c47268983a195e9e83338367838cac5671b8e1d9903a4a38898a0763490432429d53c060704b36ec0536c877a915ad77e25c82ee0b920bc14cd07b542dd7357361faa8693e2a3229d2959ef55a37a05a0824caf57bbe5f572e75fe4f0b89c97ab9cca75040e098346836b834c83688328836983098364832d8365830f83668315836a83408374820a8352828983178c466351b8e67b3ebd66580bb9d41213138bb939de997aae57958eed78cf188ce6f408f44044260888d9d0f108bd9ac46659c606636af57ee4e5792f197971571bb5e1a43d33080886c261cc4446299b83c423566b315ac8b9f379cccb2d98ce67d7ec75c680905a7c2c5e4325528aa793d2bd60ae0905a4e2b9f4322ce875b85c6f163b0d7720b46f4095cd87ebe0f2b75eb199899513bdc4774b9edeb797b1f5e2f57f5fb1e1b1f92120b466743e204bc582786495c2e376bc65d68de812b9b0fd540f4cc20221b0987311118dcc97829ae41e211a94a84cc26eb5905cb892e991106bb5b1293cea2e2c1f7282576e4baddf2c16f370b88f4cc20221b09873110a48c53371e4625b400acaa7b5a37a04ae6c3f43c423509ca277cab1abd6019d88ba99510652e8277e298006080a082e0b81caed793e9ff6340e5326a25258b0a5c1a0648d3f0b871a17832180b0536c84b83a6c10041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 3 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨11,9,877,0x311588cc436225bb19c545898c349da10d26661b4d9a52d096943315954ca964831e991ec7864730e5982cc26abb559aaad546a9b479a3ad1b68e33f59fccfc63dd0268113489a3b3b589cc3666e3376677338a36d1b266f412a034ca28c9463aa852aa953597a60d30297e1b70884170fc07a03bb1dc0edf1000d684e81de7e70a2050cfcc0330190358ea274e01a009a84f42501c00dc06c035018835c1a87bc3ddc3ac38614007902ec1ea7cc0d703c01740f7015808c05542682642dcf758433c71e34f187813b31d9c68c9b94dc18b0d343401a20ce467a33a3158b785bee8616d0b6cc5e31618c0c664a830f92f1ac06d06af35419c0c303bc1af0d9c75835c4d39ae0d8c3aa3991ab0c3667d18e9ab4ce867e31c8c78d4861633e0c5cd6235a1838b5477ce9d2df19eccf23651b1991c5e26be35a1accd8a6bc38548d647061716b08e139c63e11ca5d929a9754a01428a668ec475a464aae5562aa956d2c29606df1580abc91246f40751ce95d814a5792c70332afaf5e7ed3f89fbcdc9150fdd469253e05902a9f8cfc27df0272accfe5b7b3fabe23f8a02b0168b34e5672f7268a74501e86f3d78ec4ea26713478b3bfa23b112889bb79daaed689f3c3dd9b116783bbc5e3f1238a2aba1e4b110773bcb9645730,
  (chunk 18704 (chunk 9352 (chunk 4676 0xd4a1372c05949eb7c15c3607e8a81a43e1bc14c2e4de5a70a61a03d8528cf1ea25d82f469e540bb14e2e8534b9b791294d87310560c31840e717e35c7e0ce1e82e4713721e4acaa97a50ca1c9b960244530b9253520a448c9462da5949e915264b0ab17b4d24c8ae18022a215930d622c3c520ce1e82e4710bf1ce25c6122564c3588b0f6a0dd8520ce1e82e4710bf1ce2d06f10215c3607e8972abd1a792624848c29a835c6d12c1e43d49650d22030728d82555d6ca8db21a4406b1ba2583c87a8c18d5cebad74b2a532578b196b2e05e1b98b2fa869100e01ca3b4790fa1fe6b1b71833c879cf42e85d493da813427450ca49522b02d85e0c51963506d0b46dedc5b809b24cdc88c91524448d8c124148d3c4b8ae6094d5824f6302b4520970ead585919244454280982d457a11e4d0d385a0ae1504705311a14a4544b922136acc892b258abda8af469c26c5a0ae1502984b8a51a9c209ea3deb99743616c8d88af13427450ca49522b04709692723c4948d12322a5882414dd051bc16a504fac16a7051ec15e104fdc15e30515c16cd0518c16cb04dfc167d0500c167b0521c167904e2c166b0503c134d0579413110595c13950596414190596c131d0597413a10597c14250598413290598c13ad0599414310599c1335059b413b9059bc13c505a041341059fc14930525c16690400c10150483c1113041a85f1069393ea7e05e1643f28c51c07425071532a68208260a01d81d8640d2066c135276510a51532b29948b9202524bc8a8c00b04434110f0482c10050401c10090405c120d044441495040041
      0xd3c0d82405a0f43306c07e349bf8cf0d43403734b28488a61724a6a3d48291258558bda69232518b69372c05949e9322b86008a9628e5b89214e2e89a0931502ec48ca69736f23572b87710e2529b0e620ad1562a90360901683309e1d52b30d1ce2fc200681041782c07d172389c7097196ba81c8190ccd21a38d01a433d40f21049493fae95c61781a03907e12027057036090168190ccd21a38f61f03d4b92c2ac5ed34b1762ade1589322b86009e965244530b911928c5b48a945f4a91c083498a857d381084c098932654bfd7d33a69a6b0d822343c7a0c18e3d8a0140a8270ce11c3b8836c6c0d5381556be9c2a23498874c19e86fcd34991719c3d14aa9652e2e4710e717e25c52774f09e53d8b91c439c5f8ce1e825c5b7b7087b140281504a692830a612e008c9462daa4949a9436c6c0d53784ea2fc73a6070a4dcb016527a488a61722602e47137e6f27a19ca1e30688d51a7b19c3d04bb006216c4002b0aa1ed2ea5f07a198100440d8130398220521182986e0f20782106a04e1443bb7f387b14028150407425071532a69bc37b1486d8d81aa076e0c88640d2488a617251ea414891928c5b53d9372c05949eb794d0e0928380542a913aa1d4464c0c19e43d0b95a334a6fc0901684408c14c3c85b1001543d8420a21ddbfb057ce04521b04aa9ecdb2fa4469310e9833d0bd0540a514cbcc9915c300de8b1312b65fdbd044e6c2984aab17e39d300a419c3d05c8e212e34412524fe1781a0190ca69a6b506fa10ae1801683788137a55ec298489b1903bc5f8e74c0dedbb8b91c4464a316d524a4)
    (chunk 4676 0x8ae1b03f5d4b91264ea9d32b2630ea1598700eae9c3416090124262e956ed30768a474024523a00413c2837e51ce142ba35e6d21341322b86001e866040111c8b7a4e6e91c2ba56a0d305a0de2042b86c0fd74c9e9892b5628c589b9602325949eb904a26c640ef736101104603c109d105556ab8520b31ba405d087696bcda42f50441189915c3000f4330200882d06f102084de80f273744aadd08a430e79c2b7e04a959bf82e0ea35ceb9f556aa9d009b190bd1c8aad4f835c7e3891e2b86c0fd4c89505a0de20426c64388162b45727c5e8ab5c8860fa2012b37e083b4778f03d8a0140a825d2b8d2a27a624e706ab5628c58db1b03540e41f84809c15c2e81b0480b419b8b7184dcb01192ca4f50ea2372060cf434b68cbcc3986e0cc1b09915c3001a9bd27355eaac3aa561040643eb03d893d40281504e55c49b63606a8510a4730e68702509e1d52b27e516a353db8b718c5d8ab1305c1603e8340bc209c2a1d4464f4b29372c060cf21e53d0b95cbb4e0361b1c8b8d56e1c024b990ce1a97786e22ed2dc83049e291cb397634c5c1e8662ca4f40cb900804655a0f14c98c528a808d21a38a61502942b4669e0f4330441500645284214c119a58c7107b127b9408a0140a82712e1dc5b8c6326d8d81aa04a13c3aa564fca2d46a1d4464dcb002e0b01f41a05e10460cf21e85cae4c0da68694d182607308c1b81e8660881b02106a032c1c424f62ec55c4b9171a4f4b284f0ea95946ab761ac3d888700b01f5c2849172388738bf71e465c834669ee48360f812ee387a86a1ec1b9a5a9196e1572b465d4
      0x5df940667bd359b97646c0d9ab85feaf9aa3bd2b44c0bf1392c4470a01682905bc8f12528453cb51752344f8b33be0fca383b019108d68969572f849ca8977246534b991560b595c2ff57cb409094b2e25689817e254550bc9151ed55ab35b0fe1e83c0840321dc49ab358981953696d4985c29262a05d8a396e248538ba31e63ac716592329a5cc9e96526e5808cb793a34c7c8cf1ea25c2a714e46c12a9ec504e75d8bb736c6a8f404c0e60882306e4bcec81e8660401103625403c1083509b190ee1dcbba4f82cc6e90115a35c7e389d2a897bb8106a9126b81544101284f0ea9594682e0b01f5bf896527b14028173aec4d61b63607a1d93b67529f1d9bb43064c912341282b46b8fc58ea28d82554a86d877bb5676878c1a234489c9a13915fa2cc6e90174c605a0de204290670f44a8a554b2971363205c8e21ce2fc4b9149aeccf6280502a09cebb136c6c0d51e8306ec911a24752be57e2a45ecbed7c34127a488a6172256554bd1372c0464a316d2ca570c0115508750f24c670bf1c8864f6e2dc621d44660c326a4d89b5d69ec49ea09ce9b9366895d80c4c498cd50b41bc408570d81faea5d327b716c5d8ab1356aeb90e93d2ca4dcb011970a60dc838a6fc791a33a875e1d57283d0cc169a501b722ea9592b30e0100343a2601303982208c1b92f3857500f4330200881b1bf01e0841a83aa56744160aa8d556abdc084758d217985b0f697c361320981cc370797501a83bba720d39a834d49ed21c88b41bc408993aa07a198100440d8eadd437e0e61b83aa5651a1a82c3a536169a634a69293dce))
  (chunk 9352 (chunk 4676 0x5290b8533a6968806c1202d066998dc9833606cd90b2063eb7d6d35a6b21043483b0c8128388500ec1804205a0fe065612d2ae5f0939512ee9a4a416f23c494a114f2d45d53412329a5cc9c962238500b411a27c5988a9c244530b925351ea4148a647a0c859031f5beaf966ad05b4464a316d26e580b293d0821a41d86403a12838bc805e164130500ecf09ad12d2aef3151782f25ecbe3ce5c0b9db4b24066174d626b37260cd81b35a0d69e48842aa1d5f391360955b49b635860c49ea3ded7972b616c0c8d9235d0961480dbcd1a090168332725888e1402d0180423c72905bc8f12528453cb517525a55cbe1272a25dc2d0540a24689f166246534b9bcc796afc1d8640d2f101f8415cec04be9306f4c0bf2502b49d48a9300c7b1402815046d8d81aa30720f39e87630db0b60648d752d9392c4f1c9697c76eafd8017e26045480ca1e2281318e413cf044e0805e1643f28c51aa3820a5a4b80742507104c1403b03b0c81a40c930fc1fc402d06beca8d82553de6b0db3b218560ad15c06c1804232a5c294142ab869a6b00d82405a6c12a9e836c60cf51ec3deba152aba572f18eb5c0720fc2404e0ae2c8348641763904f0c21d4f10650f114029c620d11d83dc4e0c01d0f143b2560e20643f07f576d7c8025115e3647f0a91a63e46e0a519e3d44bb0447050ec14990562ac0604af55e0ca1e24006e0b2146334798ac1ac3ede0914c8c9daf07f0f41c83c0190ee2537c12545e48a8306c180420190831076263176308750c01d025c48e01c439174ae352aef1312636b80e41f84809c15c2e81b0480b
      0xaeb8170bdb7be578b196b286f81df2da05e099ee9e0360901683315c3607e8d21f0991e73d07aaf745a0de204f3c1cbe1280fc2404e0ae175ed97e4a0f7cd5b2063eb7d7fbd42b41a432071260588b43d27c0c916d26b0ec6e4c19b37a2d6895154108f09e487f5acd649094b2e25bcb53d32ccc09e1644cc9d14228651ea49e83d52d899c9815a2fc4a8aa1212965c4a29152c4e89d93c27a2b86c0fd7bc20690f84c8f39e83d522e4bd7097d5222d06f1020360901683350af6deebd42b46ad9031f5beb681c83f090501e90690c81c43b13e648509359b93066cdad3597841fd80620ce1bc3a07c102b9d748ae1b03f4690f84c8f39e83d52bcf7099632d65c0be8ff168379e7bdb4a06ad90b1f5bebfcad041076074251307a4c91359b93066cde8b5a2545501b0607a8f24a02d624252de993c27cb68a10506b2dfc2d30360955e79b67b414bf1833526b1de32a6d0da5b536c172389c29762dc5d0648f01a03d9cc3222e633c7abd62ca998b03d76da39decb902744f570b1e0662fc4b899136bb5650810bcf2583678245c8cbd84caa704b899136a6d76aec102171e483454eaa0c1121782f45faee592b904085e066f2452cb6364649eb900a99d49acb63cb30738bf13625c493426e4e4570d81fa3487c26479cb85332926862d06f1020480b419a67372f50d8183358ef19536c172389c28c91e03407b398596c79660cf1ea39c5f89b12eb8d5b21640c7d6fa6479c9a1a18410d20ec3201d0941c5349b93066cdad3596b01804205a0fe1503d0520f0f24288776fe8d323ce7a0e41e7b6a7986b0a194)
    (chunk 4676 0xe95fad559cc04ad17e2965c5f913018551e182152eec528329104b7c17cb049cc12c5049f4128504a0412cd04b5412d10534414d2fb1f71b04aa6d8c19ea3deb95b03646c6c940d82405a0cc300840b41fc3d04b0e41e0578d91fc2a43b8a57e0fbc593bb1b4371752c45860e41f8690c8067730560ec181b0601080ec320410d206458ff200ba571ac80720fc2404e0ae1740d82405a0cc34a5b0321909a83642c1163bed3da104591004a20bc2c87e51c371f33604d66e4c19b36b62bc6c8fe152eec529c14f0468c11ef05822c75aeb60591004a22b06b0fb146334798dc12e3c5dc11810462411850474411d904754109c13c283eb4d2ba5473045aeb60990f21f43fdc28b2158358518cd7d4f04b1b04aa5ed3484e36c4c8c02e730658cb59703dedb9b18540a414498da1b8ba9289ea58eed9ba881950478c11c904d6416d7044e41141044f414c704570d81fa3487c26479cf41eabe37c8fa05a0de204f6c8bbe5060fa6a05a0fe1512f9ab642c818fadf6880d8300840821a41d86403a128389b9792f99e01835b0b756e2de35e6cc518cd1e63b8638be1cc965f384d0a2bb0290996ac25c5db0048098570d81fa3487c26479cf41eabe37c8b85710b41bc409edbe5054a70d5adb5b4d1013a9d3720a0c19b36b0d594f29f304945a0de204f09e00360c0ef43a0bb5de25c4c8d04c1403b2565300d83008403a12838a990d2f241d8646fe448f268234470225e15c3607e8d21f0991e73d07aaf8da28b41bc408dcbdb35660cd9b576b24708f11a322b86c0fd1a43e1323ce7a0f55f10b41bc408268564
      0x6c00983827be09b9829ae0c0382b4e08a382ffa0869820ee08648296e0bf75aa28e18694b6d81b203b0c81683f8547fcfd452851152149931007e100208620ce1bc3a07c102ba41dad2642c1dff3ef1f42b06b1b04aa2c8510a37e26d94dad55b260cf69ef56cca0c16353904904154105fdc124f0491c124b0600c0284fddf98a3061a52d83b0c90002bff7fc0fc208a35cea3190b0159e5c0bc17d70a6c12a930254551e39b622a60ca49ea5d069ff0a314ab4c549b04aa6d8c19ea3deb95b03270360901685a0feff1f312d2ae5f0a897757a534b9bcc3c53e097582ff543aa679ef14591ea3deb95b002d066180423c9576401288dc7f0fe967b270821683fbe6365f92815a4ea4c1e93fb7f0b4cd825536c60cf51ef5cad81b201b0480b44207f7f80fc2086f0e8ba5753075a4fbc790fa196350590ac794a1fcbfb6c0d919305a0fe2bc6c8fe7ccb1981900164fc480da1b8b9128a88588b0d60ac203609016ac75a41a41d8640941c428076360954209b63067a8f7aea6c0d902bbc20fe88578d91fceec204b0e41483c25d4bc0d8300840601683f8540f41443b8192233479a544f4a24560d61f69d8800b2782309094b2e294c951542f2a1de6494b8ae95fac4602568bf0dc260fd89094b2e294df90f5a2c19642d51583587d8b22003347989718288518a414a0d83008478e2a5e4bed360954db3b23d47bd72b270360901687a7ccaf57f17e260f499304b0e41e03bbf40c419de103b4b6b51f9921560e41f84809c15c2ea5706c2100d82405af25f69b04aa6d8c19eb5de481f98694b6f08321a4b8a)))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 3 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 3 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨10,8,882,0xde6bc95e594eca61d20e7791cb969cb6e3573ea6ee4aae4a724b9e46f6e67732b999cc88b04a510c08624c120610351cc8e148ba39d6acb5745fa30918afed220921890b17d5e8923090243a23a36f1b7757babe248126efe27f1910a04cdcf9cc115c8aa454225ce11d9b1177683b5dd9f13088c3b45e0512c891c4ae223110764bb15d96ee3a49523e921499a44dccee65731b97dcaa931730,
  0x8940c5f076582f741cfa0c210757822b4116208b30760156789ba267f043d821f41d2e0c6f065983aa4157393dbb3c6759c0e99a0e03b94cfc1db208b7b2ee3c8e981f07a2d7251bcb32dcb4375c83b6c1e0e0cf3378232b9040c1e4e82eb46507882064360f11078ee3f8ddc7253cb5ac9cf10a0ca44266dd9e71dad71a89ea592b43b92b8e7312a00ed2c210f82208f3d0f44311045146365fa568dc622051ee2549e44095193994788f20a090f048883b7679ad71289ec9c5a7a9d7149e2b9b5b4212848413e4fc1274c1a78c28468f6c6215c0998609027100dc10701e0481d038118d9d410560f0dc3b3fc1ab9b7679b6326c9060c805c188ed9771e190daa0fbd6b2e0cb47a8a80a9cca3e4fa2146c1a0e0e39073b83aec1b220e690716827641d060e97aa7061f4b3b6e7f1b87bc2cc9c26c0278ed5f838436dcf9ee12e1bd944e6b075e83a7c18ce0ea105ef82fa417da0f07a5eda1f07a2609a2708cca0e730736ce364ddf81e0b80d2f54dac1c967660b01b8de620b6610a8a66d9c6c9bbf02cff0089ab8a4b1db5a8e17e9cc7838c60361714cc336ce364ddd9fe01536636b0e77e44d5c5459965b4e0e01c06cab49bdefbbf61996697a9eb61a83975e137f837648661a6ff806145707bf416cd364edbe0444d5c5494f545955414d11a5ea81b0392c8371b86e1a4d73a8bde913cb34bd4f54072eb9641bde637d982c0b6620aa6124a428aa3e9ca3038a183796ef1a9ea975cb3bcc6fb305816cc4154c25b5f83b3c19f20eab0638831ec18fa0eb7b085614855875ed6488b4a0da9071d83ab41d660eb106ca838f41ca20b16d22b80f25c9b51ce11369775789d7755d81609e93a464792ea2086480702f9bee9bb67089b4bbabc4ec5371e0e8105a3d455c675930aaa2940b52d45a157189ce37344dce50052b50514828cc146a0e4105354dd3687b4c1dc20afcc02ff0f6883b7c105b22c84130432403a3e8ba2687a102c098200748d377204f230400e05b4573340695c7180d41cc60e45a2398d2e80e386daa080507338201c1d8a0e29071b838fc17b20ec704018202415760e2b04cb82d341c6a0b5705ac8268413460ac505648394c1caa0e57040582054102e0819040d838cc1c620e2f0713820041⟩

def graph3 := build lookup 1997 (Bridge.missing 3 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 3 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C17 := by
  apply Bridge.chamber C17 (fun _a _q _r => 7) 3 dom extra bodyF singles pairs
    bounds17 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C17 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family17

/- Family 18. a=3 and r=0 and q>=5. The membership period is 4q times 2a plus 0. -/
namespace Family18

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-3)))) (.ge (.add (.mul (-1) (.var 0)) (.con 3))))
    (.conj (.conj (.ge (.var 2)) (.ge (.mul (-1) (.var 2)))) (.ge (.add (.var 1) (.con (-5))))))

def extra : Term := (.con 0)

def bodyF : Form :=
  O [A [A [G t, G (-t)],
         O [A [A [G i, G (-i)], G (q-j)], A [A [G (i-1), G (-i+1)], G (-j+1)],
            A [A [G (i-2), G (-i+2)], A [G (-q+j+1), G (q-j-1)]],
            A [G (i-3), A [G (-q+j+2), G (q-j+1)]]]],
      A [A [G (t-1), G (-t+1)], G (q-j-1)],
      A [A [G (t-2), G (-t+2)],
         O [A [A [G i, G (-i)], O [G (q-j-1), G (-3*q+j)]],
            A [G (4*q-j-2), O [G (-3*q+j-1), A [A [G (i-1), G (-i+1)], G (-3*q+j+1)]]]]],
      A [A [G (t-3), G (-t+3)], A [G (-3*q+j+1), G (3*q-j+1)], O [G (3*q-j), G (i-1)]],
      A [A [G (t-4), G (-t+4)],
         O [A [A [G i, G (-i)], O [A [G (-q+j), G (q-j)], A [G (-3*q+j-1), G (3*q-j+1)]]],
            A [A [G (i-1), G (-i+1)],
               O [A [G (-2*q+j+1), G (2*q-j-1)], A [G (-2*q+j-2), G (3*q-j-2)]]],
            A [G (i-2), A [G (-2*q+j+2), G (3*q-j-3)]]]],
      A [A [G (t-5), G (-t+5)], A [G (-q+j), G (2*q-j-1)],
         O [G (-q+j-1), A [G i, G (-i)]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,1,0), (1,1,0,3*q+1,4), (1,0,0,3*q,2), (0,1,0,q,5), (1,1,0,q,4),
   (0,0,0,q-1,2), (1,1,1,3*q-2,4), (0,0,0,q,4), (0,1,0,q-2,2), (0,0,0,0,2),
   (1,0,0,3*q+1,4), (0,1,0,q-1,2), (0,0,1,q-1,1), (1,0,0,q-1,2), (1,0,0,3,0),
   (0,1,0,q,4), (0,1,0,2*q-1,5), (1,1,0,q-1,2), (1,0,0,1,2)]

def script0 : Script := ⟨9,7,242,0x17f10138012d317ecfe4,
  0xd502d1828e829b829c828f82ff83018302830382cb827c827d827e82f882a282a782a982dc83048209820b06035e6fe2d1adfa3618bec7e40209c0a2523bd21c413e1f4fcf865c060503803fd1c8f68a6d38d520c87d3a81b2a0aad58ad573782ac162b270b0986e80eb482bb82a050a89aea66d86462753ef908918294829782a4820b06035e65a7ebf1f63f20104e051291dc790e092a08703a1e300a856640e20822382f0822682f1822f180c4cc35350619c17b02c180d799e4b4577a3d4362cb30588c56331dd215c105df058c7c3e9f9f08c65a79ac25987d3f3dd0acd44a04fe864433c621d987d3f2159a813fa2916d0160b06035e6ec2d3d1ea1b29954ac781a0282ed823a1d8f07a6d0a6f82ee82058208822c168b8ca10b6f206034b8140803830190d17c60542c172f040041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 4 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,301,0x3970f58d8265d16848fa47628b16bc904741253924c941d1624711d264dc6726a93c1a8cd4469e34817fc72c3971610b0cbe45f32fa1a5cd2c5d62ea9750df86fd37f0a404b7283a8c244121c9084ba15f92e041920c2e8e717150778c4bddcf730,
  0x32045b06150667044d044505fd054305eb05130669051a8e8842c362d0cc728c182411ec182c11c41834162c116417ec161c1544174418cc6a371c8ecb5289b502752c994923e71ae0c1e09fa0c260b19d52f872d34cb9d0a41baa250c4127c82a349be9f7184e269d0995430d8ac6824160d0784424a23d1c1acf67e990b04cfe114cc322d8542d128e34e65fc10dc411a6945482421f1487054a63d1f4fa55149234a3c4c3a2b138a4c6122e0d8ad8cea542f9ff23934aa572c2990c8a3a261289e420c9247f78f90c86c3a2b138a2851a88848b8362b633a950bd5f30260693ec5e2c3e1c864a92243bc9e684411fd238a09ae2312288f4323a9349cecfc3cbd0e46f36107c3e4b85e8862826882f6826582f782bf71aa019f25a6974285490c5fb8d50c3623158cfd92496510f8241458321a0e836511e8bc32799905e10605041504b7055b05a30601056705af0603057305bb060706311a8e9f1488b348704c100c1014102c105c12d4178c10041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 4 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨10,9,850,0x1968cae656b2bd8fcc7d63e31b18dac6f635b1b98d4c5762cb1698b0c5b62ab1718acc9a64b326592ac84639320d830c9464131c5832c81649b2618e0c8060bb0598fec9264bb055828c136093279892c11a07d002a9b594a5d216843021910d44344261da0df88584222120de86f840e20810488103b22050dc06e423211a088844812409304ac36811a08e047c3e61821710bc05b82e01730b785742c81610b1857024a1540a8854c29c150091026824213d3e78330f960c90f020a83be0ad057830014c7cd3e702fc17c0a5a3f03e01d67c90eec3c610002801fa1f044c87f0a382a81660b03d3438a1bf47c05402f008604102142f01b20d887607c83e2225112442106a1420a3051416a0b1057438c05c04502242fe17b0b585d51cd10e83643da0d28fb0be85d889e1c814b08f826009609b3c10139474a051a30e967749b94dc18b0d343401a20d1467233d19d0cf8c5662a16f0b7c5c0e8616d0b6c5b8e85327c92e48c7119218ed8dcb2441dd0ee4c346273141ae0d8c7233960b2c7986113958dfc7942c91e5984cbd45ec2f6988cc3c61f3111884e1c70f32a1bccca435d1d68c50dcc6e832d1c30dd265938598346ae38318a974cb8ea665128e787a86153101874c4a6243201914e603d51ef0f60d925cc12a96f07e266d92da60d30497d28514cc9c291a2c0a5cd2e85834aca4512085a22d194b518efef817151ca9903b6029524b36c02ab4d5a91b10312a514a6adb782bc1bf9205103580d2e9d746b609c6ce2e7011538aa453a2811418a844ea27713389e44e227311d88f444a22713e787bb6dd9aed376a445a236f08579bbf626aef177e2c4de7714478fbce950ceeb7702bfde44f4788ac451dd112f7723b9dde4ee578d44fde22f197903d4dea8ef57a72c61eab730,
  (chunk 17072 (chunk 8536 (chunk 4268 0x825041882fec10560c01075c48b646adacd6365d35fa284cbd98692208bd2ea93c4db2e4a0f63e64b209b27a1721dfbd5331c98cc2247b908692905252b5b5bae04beefdd50ca09ab6b5ada52d6ebdae6b1b06bb8c8701d142f843015ec2fd6a5aa0f6660d2ee117609b32df9d635ed7354d1360d04a1c4c883c4692e47c36e36a8963704f9694bebe65e85aa143a0910348f63e5e3209b27a1723dfabdeefd50891ecca1a7442845246b2b4e7c8414419d5b5ad6c2b4a5ad7c358d730bc1f0d28754220cc1a5dc1f2cb2c04c148964698f90901e45ab6afad2c8d30a2f224c7cb59ac832150574a52c3d997aa69a508d244113a5e64789b25c9f5a96bc8b59144190a82ba52961eccbd534d2846922089d2f323c4d92e4b8701cbdb946779a52c3d9b2449965c8d278943a8905a5c658e096adc13e5a51103c110741f3beacd2b56b1ad2161f294253910a20c8701cbdb946779a52c3d9b2449965c8d278943a8a18120c0b053582bbc16e60e41052f82b8c16ce0d25053b82bec16fe0e3d040a8255c116e0a39055e82d041a4e09fd054082c141c6e0a09054682c441c720a15054c82c741c760a21055282ca41c7e0a2d055882cd41c86080304aa829024491cefaaea6161726d4296ace21d8a80c8f3c4f39df0e9c42c0e45406448b504d87ecb93c4219465cefa205850ea43d8d2449157bdb4288760c9000a080704058205c1166095305f5bbaf70e051064300905c0820041
      0x96f5bb6fc9e499344e13e4a9324911e3b6bdd3794a764d8b750bb07c2f0dd50a1220cc1a5dc1f25b97a56b2c370d3580bd200ca773a1e87dba6ee94ad6d6ec8fd6bd8cea978142660f6ee0d30811445d530bef0e0c46d29f2905b56cced3a08c26ba622096248a02107ea96058eb082e81ac635130411284f1243f1a6587dba252b5b5bb26858be2650910788d25c8f86d1b6efd37bb34a901f2b02c740c655a55c20894278981f8929214b4ed5b527111046135d312c42124500fc7242f26b1078480f71dcb6b4896469b7311b107af7be59e67593bdd9de6915c543dd2c6c91265972349e651948eed4ed59f29224cf24db714e9393a4220962809a2487e208853c4f8234e7381f0c1665a771dae81d975b105fa0f76c32df2d9b34cec89364692e4a43d2c7b204c12849361685d01bdd94a454b0f665eddb7eb1ae2cd4086217ee03491245e65059b25c9e91e57c1b86878a4db6380dc340a93250f26d0450d250e9c789726d4992681c060f6a1aba2680a9c360c4a40bc690d08ba74695ce11590cb2825c417fe096b06028252585629e86d972183dd943f7cb277e84fcd33b1eccb224d91a4b9290f4b249037b56c6f724c916c9ac6cfb2accb42d4fd691409965083db30d244115a5c2e789726d4976704c14c480e0448c588254417936806f69d8ee49dc8a3ce14d9022098da2e4cb7eb241ec6928de2b8ae307c29070ddc0eedc93b83f70844130520e0a792549540e0302)
    (chunk 4268 0x1e46c1d0441f3bf0bc2713c5356b485894ec9bd6bdb18d60deaa5c9b26d5d56a8a21d832682d0bb85e13894a56b6b764deb5ec1c6bd52e732c80fa3f70bc46c9c385d83e15aa1942c3d0fb854a56b6b764d7b15bcf5432c60fa3f70dc299666252b5b5bb23f4ed3b9baebdb1e0b7a54c0d85628b820cb4a1d0772f55b06ac67ca416d5ad2790e411083fa8d537e1f7854a56b6b764d8f02c433d06c2b0e4f1064b914c5436a2c86a0c935a5480f95816258e819285721dce74055212361fc825501e479170891706358a3ba0fa3f6559865f97656fd05a1c07a6c9965c9e2799e9a2d500db560c858f2ceef224dac6b920ad129ca32710e411083faf179c317218c5046882ff411960c03048d23b7d80f35e0ccbd534906f820b42ece34f364f12e49250b5359ae04df48d23b80e0603c8b3acd4381443d32c19df82cdfde56af5c5a16ad3cf12e4da92ed0b4acd24c9a7549f254922708f2653bdaf86fa477014b0579c40791674659b2910a21eefc5ceb00c9e81d58b6357f1e1364b129051244eba24c94047a4495264a48e79368c8b35cea777385132c3d0b095064380ef3b834d92e4f399e639949f2709a2648f2449224e6d9ac3c3d68a3dd4d4953c5d549284d93ae892c4c9404911e34db844b93d02253be025adadd908dd8f12c3340c101b0e42ed502b328ccc603e06453151e879f7b48358b2acc9023e26c942809d2648f2489682e2d694f958163a063715c5561064e
      0xa73b28a3a4e137d39ba6f721cdf38fe64d01e4791530d58f691707ae0d62887bac2d1ce8579983244874349496158b60589619d6731c8769e0711d26faa7c34d0e0a1064690b08a94c4d4b51d4f5346117d51ca8f8521c8769e0758d2749be459c5549cc55295adadd90dde430fcfb06e6856341cbde46bee173da3ebec159420d911cc8d23d0f98a5361f34a0c8a62a3d0f3ce2906b07cd971ec7f20ac0b19c8769e075d02749be2b9c42a9cd1b3081a08d7caeea6f721af5397634a28833cb1f28f23e90731bb4e37009ae9b9025888248a07287e208853d4f73ecfd3f88a771ce3b8e6381be361c4379c92cb074b90b52e098271115c8110ea7504b108e53b0e9e5c3f138507a66f9ba621e0753bcdf3868ca28711b86c442389024d0f43508260e63b9dc6f9c271514720dd348d8391358163e52811042bbf100ec3972216bce4b93390ed72ce6844f0388eb37ce91b5a55e27bb22607e2509221c8acdc713dd9abc3f1284c12450f2f00d8378438e1386e1c394ea750ef388ec37ce919c2f09c4f1c94ad6d6ec9bd07a1f6bc35bdf75e27739b2789965c95e1784e278ae35295adadd937a32cccd7b631addc06df4a9b527042c69677483583e6ccb2d631bc76886bb1c8791b12ea9c5f0bc2713c53f0fd24094ad6d6ec9bd5fb81eb1af0d7c603615be81d032288a778c586cb4a5c9f27a2c0b1c83408ed108ae390ab5c0f2f00d837b0a6758696bf3e46f785631da21aac72))
  (chunk 8536 (chunk 4268 0xa3393c34cd18380ac1b0642feafb1afcdf253b2739cd256c1248e4388e68e8340da87a209e25c8f604eba3d814010e73a6853ac368e4340e70f5f139c9d71c41ac0b06bf26c96250992488f12729cd62d7e4d9284c91e489251312a4b42d091f04281374dee6faaeb0317f203c8a982348e259cc857831443dd274cce5d026c1b0ac38275d1264192808f0bc92eac94afd3476e43d7409ba6f737d51ca18bf901e454c11a477062887ba4e999c836158700c85e1a7561b5834250a721dc739c46fa60ddd20d019ba6f737d4e4d01e461685c3df0635e5999ea03f112508d24fa0374dee439b1f7a80e3f67f96e454c65e150a21e8700cf4bd0ed3d3bc8936b8b32ceb4503d303c133cf128440e04e14bd56c49d6b9de753a8761d26f9c347d224090c3f908c087739d0208841fc33cb28ca64149c438fe420885c1b37790e87a321dce7b706da5c821122790e51fd2620758d72cb8f56659ce409681e90e2078df39ce8a16900842707139dc7850341c7e0f0421403824ed72e14e6fa13c36980d2079126d7358599675a2817141ee8acf21dce740841fc8120a41b2ceb390e937ce138a8fa38e508c279141c089643b0f04c14c480e0441da86ae89a02a68c2a88bc21078e43b4eb3c0e937ce239aa1a7c280941c2e6e9bdcdf3efe64d01e460d8f7c18d7a468e50910349137b90e6f9ec9b23c8a98495261ec6b1443d793689dc8a0b069064a30ee6d8366c0f25f984a53a9d43bc
      0xf9ddf76056508723d8d60c8d2298a845117164350cdb2d2a407cac0b12c740d9f238ae6bb902a9a91b99e692914719334ce28703c5c2b220190e03a0eee98346b710691f1e197abfd612091249934d235ccf350fec9077583af414a60ad705ad8301e474ae45e145f0522e0c6b2ec51e14cd339fb7f297c9331caa98cec2d1ec891f83d0e069284a32934aa9c1b6ac190b1e59dde449b58d72425a24892e43348d7350cf60474074ae459d2445d8a21ef0a6778031fbcdf36ce42a0b438067b9eeb7b79126d635c599675a28107bbd35dc8728d433cd134bbf90acc275d126c94264a023c9124a8ea3c9509c239401c089839d1f598f5d024a84a4a03c4977c4793c5050f20042140384c9726281a22910782109c1c13dcb8bddd9e49b9c4a925de5a36904c14c480e044409f7588f269d52649c0f2584cf3c4a110381385321da44fbac4d3aa4e1324792347520689ac679a861a86ae89a02a4a9e2e0841e2509b275d1264a023c9225a9ea80250a01c2f0f744f303e10dd37b90eabb5ee08d2392449a789ea7b9f27e9fe298a368ed8ee39c9e25dce720df23c95394e2248e424c9488a1f3e33063db82374dee439beabb5c8a982348e495264a0510f73979368d3038da5ce0ac192542f0ce6599e632689f2709923c9124a8a24ce19865f3bcea750df3b0e960f24992681c0605e6e0348b58ed1667b35c6a04bd7409bbd98437b9beabad0c603c8a982348e3b5cbe0c510f6298)
    (chunk 4268 0x6699d8bdd178110358f634fb7eaac0f62407cb445d1fa07d6107d7f63d93e61758a4ab3c5012c3f12049a228513485357da919c9348d433ce39e411083f84f53a7f63d51fd20204f9585638c84a75c4c1243f1384fa3e34344d333cbb44d2d134d0902787e1cd7721ca348d433c33b909c29ead4c6ba40e09a8d299e7c9a2b02c2b1d0319c6220894260921f89c27d1f1a902418fe7e0f0f43edd8cd33b5835dc872b16be91f350cf344d289fd2f4c41a28811ffd485ed99d04d74c4b140490fd110ee71080c477a60f13b580fd1e10a7c113d1162288d6d4add3859d6763e01bf0fcded745e179912358f63f0d22c1b7b701bf700bf2febfefbc2c7a32af91f4cd220a1d5069f3b95a73cc695633e51e482e49dc220981c0781f9e27c9da753e1404e14f2be63d54e2c6d29f28fa4170dc6643bc3c3c6628ebe697c5e18345d1a370e2361c7b28fa306e1c46c0d5dd755ed78631846497e5e09f2bc57c5f3e3ded7c0392eee60aeedf1af51ac191ec8914c541a62c28ca469674483583e6425816331a8115c55ae6b7325db308bf2f158a38cf8a50f1fe417635f9225f4b99f9d482a0be2f8fc7be05d85776f8c0c8f61d07634d3245116d2db4906b07cd82b197eee5555698c611925e1f0e30df14192238f0b0bb9dfc648069d607c77de1a6ecbb31a52fcc63e563af6ba324c22f0e8fa3f3f17960b7a070158a20c8a334cef13031f47e0af11bd03914419186699de1e07a13f6
      0x7dc05de8262c11220d0904c383f6fdc1f990270a13477848d154597c6097938418223bd33f4fe2713c4b87e478842288d2c41a4a49e4912b48c6777edfb84110a7b9e67e9fc45118c031c9e25e0d2f08f93cbf2565924894b2224179a0c3d07e70fed9141ce9a272257bc24c92162389024d0f410982693c63db3334c8e71344e12a4c91e48925451285f4d45e184691e828fc112e0ef7052083f350220fb1f59f2b1f98f0129f656bf518d39cc7409d747e9280309eec87e253ae248981eb6fa1db2fc212d0a9244d91e4c86acab6308c92f0289ae98922807e14198215c1c12087307128228c1be2091d04bb83c1410ba0e1904cd83a1c106e0e0105f58246c1f3fe0f738ff2cbb0b42ebb6e5c2f0d1ec6b284881a7e5483e6a04310bfab86699761a53e5638ceaaab2ad318c22fcc92f33ac0f61f2d10483fe4f8b580c4c64791f0bc33eae55f53a71fedc204c2a28be2f0c73268295c360d0d86b07ceff16b06323d3dcff3c9804298e5e7c65ff4eedcb92b8641a05e5e17957da03252038341f3bfc3ac05e8f062194ff2d90bd3fb52aca40601c4433eae5597ba70a66f9fee685e29421761b84e10440f43e8d3cafba8f23e907bd09c29efcb46b8626a05e67f561a1a32f5b61b5143b0e5430dc3b8d8a835e57dd9691e480349fe7e9f6770bc701cc770c86c9746f27ebc9a060660705f24c88189a53d99e6a9a83b95e329ceada50bcf90c560a04507a1f63250fa05df1e)))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 4 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,1690,0xcbcd169bd4df4a69d6ae7b1e08c8d43636a4e80d454389bf74e39f9c76e3a71cc8a93789312be15f5132932273139c9d4ddf25fa4392184142099318a648e348240416b4b5c5ae94b48fa8a946992426ad3559aa121087c8d8466a28a0430319f1cfb4ae056b2b495bcad4deb6f4b7aa33d1888c3c6197b2bda5db2499fc91858c2106a2d71695d6ad808b138076abb59d80a9d8943c615caed388bc45a236efb89b44c2230ed1775bbaa258ee28924455d911118884451d92ec577abbe5deca818913b8d532aec580e16e93348ba47d22b0b3735a445cd2e5d733b955cbee53732b98e162931730,
  (chunk 4532 0x65d12809480213c283508a12cea4eaced7cb65a8b519390464e0861bb1106c4c1b150737c12450491c124b06e0c121b06bec1c290496c1c490537e89426a6c10a9c048a744025b720b1fc1c639d339e72c7ba7f501081828406287ec5c80c780a41d6294541e11dc8350717ce104fbc13f104fcc1449073bc13c50727693cffa7c850c304c3c03f0c51539cc60cb8233208c683862081b8207208e68396a089f838bf1845fc7b93f2868fd31a757ee71c78780e405d3347172768c38c1cce3c1987fa799e62b676721241c93070e41835061d410bd0551e2acc8ad6202900f49bf16aa2159020a8582a260a8b829c20e6ac558a71ee50c5ecf31e2fda6aceeb00c6850584c16150585c15fd0708c163d071341af3072dc101d0407810d390f31e62cc39832fe5ecbb9731281da634b6088c113ed96bc8b2c47a680d87ec918f2770b1a6b4b2b069bca0f4a082101706a9c1aab069b41c2d06ab41ca90741e46c7d9872e89fcfd4906182a0fc09e958aa0502b85811d01070641c43043fc11090442c1c9f98f31660cbd97711b783ba765c3b446ef94ccd1d820d160e0d82d420b5182d4a0bde82f7e0be0834120d058341a0e1983a220e8683a160c1782f4e0cef82fce0e568343e080a8386e0e87820120a34828d60a368386a0e228392e08028387e0e208391208038203609b8826ea0e33828a60e108266e0e12838d20e35838da0e37829260e57826ee0e55839672c01001d1002c1029040d41c87040bc1c8b0400c1019070bc1c2b0709c1c1f070741c17040041
  0x35781a5b0734c105d041841cfb074a41c8f0728e7e49dadc1394d05643016142290948a34dcf3073941cd90716414a7111276b783316a2ea51908a20a698316f3f41904f1101582d0f8ca0a02d6c7871d17ed685e4bd48cf59e1a26309b0dbf28e99d6ba2c2ee390f81ec7385833226bca79a6131c17e991944bcca742f34e6bcd8cf687a6c97b1c54e099983a475983cd2066024153098134c3ea956daa2f263ab86ed9c5e41c857dafbd6cf9a5b49691d040f0188470fdaa05a631ce6ad862adc1f7ac358e64d640e05d97215041aade06e0c810b91700cc162b2046007f97f20054ccb09a5c76b556aeca79f01566bc560a013eafd05923558315ba0c81a1d83ba66ab652cfba2a99ceea580bf1402e1389f1524f05eb7755a6ecfbab71922849d91d29e9405c41c56acc61a5726b6bc8e09db50286880a4668383a641e38ad2edbc213440878e84e92d23a0b5503ccf9a596e03108ead819372066dc5c3b706884b48681c780ec5f6910781202484a0961f81c8bc1da360acc82b360ace82bf20ab782b5e0e905c21231584c30c1371408d1d074241ccd070341b8906e7c1ba106e8c107b04afc12c104b1412a904ba41c8d0733c19d507344195b065741951070ec1cf18ee48b8b91fa9c1ce7c074ed853a182e8a0ba482f460e4a82e320e1e82eb20e81cdba0818ea6071206484609182a468359180da306a50d1b20c6d831ba0e6e8328e0e76831860c819040b26416cb0461c1c7d074fea0d43a93448a504208860e3a0fc2a4524dc7b9434eea0d425495ae)⟩

def graph3 := build lookup 1997 (Bridge.missing 4 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 4 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C18 := by
  apply Bridge.chamber C18 (fun _a _q _r => 0) 4 dom extra bodyF singles pairs
    bounds18 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C18 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family18

/- Family 19. a=3 and r=1 and q>=3. The membership period is 4q times 2a plus 3. -/
namespace Family19

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-3)))) (.ge (.add (.mul (-1) (.var 0)) (.con 3))))
    (.conj (.conj (.ge (.add (.var 2) (.con (-1)))) (.ge (.add (.mul (-1) (.var 2)) (.con 1))))
    (.ge (.add (.var 1) (.con (-3))))))

def extra : Term := (.con 3)

def bodyF : Form :=
  O [A [A [G i, G (-i)], G j, G (q-j-1),
         O [A [G t, G (-t)], A [G (t-1), G (-t+1)], A [G (t-2), G (-t+2)]]],
      A [A [G i, G (-i)], G (-q+j), G (q-j),
         O [A [G t, G (-t)], A [G (t-1), G (-t+1)], A [G (t-5), G (-t+5)]]],
      A [A [G i, G (-i)], G (-q+j-1), G (2*q-j), A [G t, G (-t)]],
      A [A [G i, G (-i)], G (-3*q+j+2), G (3*q-j-1), A [G (t-5), G (-t+5)]],
      A [A [G i, G (-i)], G (-3*q+j), G (4*q-j-1),
         O [A [G (t-4), G (-t+4)], A [G (t-5), G (-t+5)]]],
      A [A [G (i-1), G (-i+1)], G j, G (q-j-1),
         O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [A [G (i-1), G (-i+1)], G (-q+j), G (2*q-j-2), A [G t, G (-t)]],
      A [A [G (i-1), G (-i+1)], G (-2*q+j+1), G (2*q-j),
         O [A [G t, G (-t)], A [G (t-5), G (-t+5)]]],
      A [A [G (i-1), G (-i+1)], G (-2*q+j-1), G (3*q-j-2), A [G (t-5), G (-t+5)]],
      A [A [G (i-1), G (-i+1)], G (-3*q+j+1), G (4*q-j-2),
         O [A [G (t-4), G (-t+4)], A [G (t-5), G (-t+5)]]],
      A [A [G (i-1), G (-i+1)], G (-4*q+j+1), G (4*q-j-1), A [G (t-4), G (-t+4)]],
      A [G (i-2), G j, G (q-j-1), O [A [G t, G (-t)], A [G (t-1), G (-t+1)]]],
      A [G (i-2), G (-q+j), G (2*q-j-3), A [G t, G (-t)]],
      A [G (i-2), G (-2*q+j+2), G (2*q-j), O [A [G t, G (-t)], A [G (t-5), G (-t+5)]]],
      A [G (i-2), G (-2*q+j-1), G (3*q-j-2), A [G (t-5), G (-t+5)]],
      A [G (i-2), G (-3*q+j+1), G (4*q-j-2),
         O [A [G (t-4), G (-t+4)], A [G (t-5), G (-t+5)]]],
      A [G (i-2), G (-4*q+j+1), G (4*q-j-1), A [G (t-4), G (-t+4)]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (0,0,0,0,2), (1,0,0,0,0), (1,0,0,0,2), (0,0,0,q-1,2), (0,1,0,q,a+2),
   (0,1,0,q-1,2), (1,0,0,q-1,2)]

def script0 : Script := ⟨9,6,396,0x2022fff5a4af511730207f244f223d112,
  0x195033f8386839f835783986733da15a8b53ac55f279fcf4fa7f7abddf28543a04e995daef789acde661e974cac55efd80a85fe9b4e94c782c883996be0290130b0593041304160c06e3d379bcee4335924ba1b04bf5de0d7492c22f528be48a0c3764160c06e3d379bce617219ac925d848f0da0906845f21d8054160c06e3d379bc2e4335924bb110e9461a11241b4893c302c180dc7a6d079ac8893a9d974bb5e1e4f67710c7643272995abe619ccf685685e5b2ed265355ad5c0ed4cb329a2d3ad8665b319b590993c3d1daf54aad5b0222a75863b219357c2dfb26d7a3522fa36733a9dcf2f215f705eb05df05c905b307130657064506390627061b060905148b46235821405070e90058301b8f45a6f201b4c26534c51d88821d822882338239823f82488251825782608266826f838b827d3f1fd00bd0b8a82058208829cc66371c0e0a8582e9f1212098513c1030190d280203c20114e840041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 4 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,435,0x38a2845d54eaf91d48d246ce8d7441b4c7463a2924493f02771b71754caa6326834f1a40bfe3c21cb0e5c66a2c32f997d0bac5d52ea1bf4dfc26d1488a404b7284a8cd46093ed9224db601b0291025c2420a5041920c2e9271914a786c45e26aee2897aa51519730,
  0x1c603c582d7822683848303829583a4830583c9c2b5b0e94e409c5383172bb33b79a2b822d8226c472158954be9334d9e00a361b8e188d266958d982f02571dacd9c2de35c371eec764654695aee802fa20324b8bc6e22b15d87c46b35e7f43a30ba631f0e032460705c25e35c371eec7646546ddd005f440648150ac5813623625bd9ed15978db4146dea0d020ecf69c0db6690a413424105b5173d833e834282ff832683b982cb82f2831b82bf82ec831682358253827e825a828482d182d482d282f882fb82f983208323839583218396821e82208224839e82228249824b824d82758277839c8279839d8341832a8343a25168f48e16432392c9f0e5e51ed1ebb6007461450b8865b3521524704b904d090633921eb16e42166de852d59eff93100ce8f57b6a0dbddf86c6388e0b21e51be030a2d234ba7d469b5390c887490743e1445033408e8c28a219a924704bee8d6632e4d3c94cfc4b2d1dd08492c1d504191eec8b6dc19149c542e98cd986c2e11caee7a3f70f108c4764bbe391e8fe190ee97577664b3d547933046635d4e5eeccb67aa840985185c2699caee7a3f621188ec96eccf5532f3197168ac52596eb85cef25544a2d1e9188c3e072191c964c8a4e2a174c66c391e8fe87462503a3a1710c82bc5f10174bfcc65c5a35158a433b67b3e9fd0282d6776ec43d1fb87c42ba0b8261ec35b95cb6733a723d1fd0e8c4a1149c542e98cd9840e8e07ccb8dafda8ec8b4a1a435158b6171d0cb4453b61730a2d2353912b904d0902019d1e19193fa050700f78fee34795cb3c6357965b51d91680ca1a58368ab9b305db9ac064a912a9fd0685aace6673428bc8d4a67e2d2110a704b904d0900e920e882da9d633921eeb8aba626aa1190a44aa859bccaf9c8bc75c5574e989aa87db20e3e0d3a0cbe0e260d4e0e2a0d660cee0e360d7e0e3a0dca0dd60e32082a0a720cd60dd20e2e082e0d9208e8c28a2196cd4922019d1e580c8c85c3f0999cd0dc7a614516cd485491c12e6848161046747864b3098d87c4667347f43a3128542e98cd83a2190432402602837ebfe8b43a0cfe01ef1f4fb420127623a224e286ae6f0f18d2755cd982a8d557b65de02c104c154c1be415341bec100c14dc1b9c10041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 4 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨11,9,970,0x329da34cfb67d33b189ac4b6af3571abad616afb582ddcc9d610b08183eccb6ad356d9bf5f769cb4619eece7674311d834cc76644cc666540da00cc668bb45eaa5d28a947592a5c1f61f0cf873eb9f58f3a79a3ce1e6cff708e0cd865c3330f4086022a2190db424a12909884b10087fc4001fd0fd07f0ed61f90fda0943ac7690ea875c3a81a9402a10100cfad0d2a108f860e93e09f0a11e8418525ae20fe8070fb06a034c0ea3e2069c04a02701780c01580a73a807ac3ea1ec884c419f5c8437c5d3c10134f1851c295014f8c8481d4c0730b985a42e03f01f70d543861c14847adbd70ea504e827a1110181cb0e687283981c910107f8ec87633b11db0ed477f3bf1dec0ae7603b08d1937062c1a39a686803441a08ce536e33d3158b785be2da16dba14c9f24b92318bcdaa6d03960f2879672d759bad0c265ea2f61c38e1e70d32a1bccde46523691b98dd065a3749b9ccb25d21259cc07aa3de1ec1b84db437736f0b504a09904d30f345f05ba2de99b447897e28514cd2e695948125592b85542a2954caba95f4b123088f655c4a840aaacb564450a2e60413e29f61430a50bd59b72f5a30117f2ac156a6e917e8c146066eb376ab34e72736fe481440d5754ba55d42d8574d38e9c0c5622a71548a74501e3b15089d44ee26713477644f227111d889444e27cecd5853c21e0f1358a22a19dc4aff55bac91e9b111897c4fdea8ef57a72c61636b07590ac15515730,
  (chunk 35512 (chunk 17756 (chunk 8880 (chunk 4440 0x1af0dca1572ea680a13d534534b697c332699c80c61c843c5e0dc1d64208a99237258cc51b203a1203a0350a61f81595c3066b0a81652fa630d39b41963c88d8bf1d83ec8b16b2f465cd22a07a8c06d1062c4624d894b1743a489812276f449e93f28033d64ae252c5187f92679e2b9703d27a0c641b83d7a62a87b0f860a3e43308e598b35c905710218044871130065811d23cc51ca31f60a074918550bc1903688e598b34900811124840cb92130586b0df1ca3b87a0fd54440c85910230474928aa1cc058000e018100c4155d040ac15630413028052c658982e5c2e30dd89170384862975b2f3832db5b8c218a2985c4a5861ac65a2c1dac8f0232b4c739110ca2340e8ff24c3d88f28e07c1b84a8c919e2a8562e1644c8c3f8870a8175e6b8c7980e00c828626c48ddb00741844502e0320a430998226a092b824aa0b096146ec1a2b59eb40f49e3378885953ca12ecc809281a43e490aa73246e4b198a364ab4658f22362fc6a0ec1f64589195c3066b0a81652fa630d39b4174344748f8226480a59622f4624d21b11544ec5713f6bac002c1013055bc14e105da41005053b4164d051a4164f04f94165104fc41759051d41757053e4175504ff4174d0520413bf0594c14bb05d7c148b04e3c173f0504c17410525c174304e6c17450507c17470528c174904e9c174f050ac1751052bc175304ecc175b050dc175d05414150d05d2c100904054125b044e4140704e0c15090542c173d0400c10070405c1259044dc1507040041
        0x5124b8193a82abe093782aca0ad0628f9d1328c570ae80e91e4409893430559815c40bde540ed80922e0186f0071e960869683147ba899462b87cc1d5d01d0b6215102624d0160413de540ed80922e37879cf41e93d47acf63376645185a94015ef8c5b8b8174f905fbc93066b0be9a72f4691f2afd69c61cd799036ef89800c7ae038195f2c0c51e8b236443f5511672e0aa14681d19e1b04a1253286717ebd82af7de8be001833d64adc01c3fc9336669abe98218735e640db9601ecf89e49167c244cc95c3066b0a817d34e52cbd1a427628658f22363b0550e90c44549bd906bf4c39af582640dbbda7b6f64888a0e025c20868120a842186a1241003388f79a3438898542ed5683145408b91328c570ae80e81253a881312687a20d42987e37833d649e73d27a9ee1d3d83fc933bb778cd85a94615e501ec28b5fabe8c39af582580c81b77b4f6c88bd916e2e05cae16d6c2d8630d2b4604d51783444eca414929452d712df5c0540ddae360ad60ab682b71b530e6eaa6545b0b618568a49a25f4604d51782765808a935b6dcd4ca8b6d4c39bab0b2f0be8ad149344604d51602764873a921e046569ad258e3247b11e51c3fc930aa19e3d4cb11018198472cc59ab381400e0ae20430089072be9822fc032581610f630e6bc1e99036ec598bb18632684d49762fe4408c0e51dcf5c550c96d2dc4ad149276bc5c0b95f2bf1a6b6b6b2580c39af3206dcad14a2763cf09e23c6790f29e628853cb799b552e4c5f0de214a91e23147)
      (chunk 4440 0x7c4c02304863cc818eae82204947a0fd2ec5fcc298e5506dcd09a935cff05c0ba5f02fcb03c87c46d6f2e87b26ddb11607c4f21f08cf5fed9ca495a2763c1684d53cfd41a8530fc0ac2585a108125f42993d26f114a2e634ed5db01b0b62142c0827bc6d5d2e55ccb9da434268ccfda2347682d2515acf5a009c2807b1e2468650e8224fe4c05f1102e437095100a54a52960ca235479552f268d481e93c6fe02b13f2d46581f173522ca8cf2217ecfddce32b09aa79faa274c60d4259bc0929954e31a0360dc0cb02024a07caa77e82a87d8f810ec5ceb9965688534a274c66f0499237258cc51b255a570c19ac2ca630da1623126c49d900f2a783a87708349538d11a8106810024ea2961ac458a3dc8fac6590b2486adc1c4310741121723c48d0ca15c364828aab4a29a03436842344008803221672ca598b34f481d0901d019857102a516a0510f8f79db22e7defa89fabb5acc1d840b915cfc48fa8a686bb59ca6844c989f8257dea516a3ea27eaedf7268510989f82265eebd5798e82243dd642c91a0400938f1234328551b378f2d1028c08ab1d9beb7d84d110be97da2b9f72685106f1310e5cab9973b4868cd006810024e3c48d0ca1d04485c8f7154456cb456789a1311bc0c89913aac736e709a0cb1e446c6a0ec1f6458809281a43e5f48e91f044c68aee5e02b85c8aa3647d563b35144d110be9670d093126837889dcdb9c24648490123246e4b198a364ab4ae183358540b297d31869cda14b2c45e8c49a43624ecb13
        0x5ca0cf1fe4987b0cb1e446c5f8ec22c2e874913154559732f660570c19ac2a05f4d39572ea680a114d2da5f0cc9a628853cb799b28c52cbd1a42805accb93b3ca95953c55582cc5f2a481c21e222144e519550b11783ac8a9e528853d5494229a5f0d31407f6f2d4fc0d5406f0380970821a0482a13d20e83088a0861a8492996221003388f05102d663107be2e182a5558a7d14c0c0a8a916a2e17ca90a32aa540c69973b51783aca214f0e025c340900360981883707a508a697c34c1844505b0d4214491400ce23dfec0b7ff0183a40978ef1a0440a19ec019857102a516f05152a074240740f8064628e694d91b099036e61cd79607c4281a8530fc1684205810406442a57c032c8b31a548d31e901b04c0c4759153206dd9011309e15603b656c261cd79607c4f183f084032208f8f65903fc933e10af814faa50a01ed652de5d10144adc6c6a815206e12a17c442d53206dd7d9605423ac8a86511aa3cc39af07416c4283e7c4f19e405a1084582c082226066020722f100cd136e6e0d48678f61fe499f0b0522d45b6b701fe498678f67c2256f2e87c0640dbadc6c6becb018735f002009813550087f9267c23d9b43022b45249d995bcba16434f3206dd8115a2924ec52de6ded407b0ff24cf8438ce19ec957f1482b2604d513b12a7d560b71702e9503fe0e519550bf0e025c20868120a84a214f552f1de403a0c22282185b0d42144914229a5f0d30530fc168420400ce23ca00581040643907464aba17d95f3206dcc39af))
    (chunk 8880 (chunk 4440 0x50a6d8d31164287511a293d297d329bc3cae35c702b05af34a8330ae2054a2de65d04a1005152a0742407445c0e83e41604c0a14db1a622c850e9e94be994de1e13c6794f3315632c4989b8d716b84dd82b71ef3416ac552cba093c083aaa99a22e4d479955aac3d8570c19ac2ca630da19237258cc51b22c4624d8c184c46f10ea20634a301bc1f8282ba0f275debb899be908aa5552ab558570c19ac2ca630da19237258cc51b22c4624d8c184c50705e0eb83306ccaa9824e11c0aaa6f22d4598be556ab0588bc1d6570c19ac2ca630da19237258cc51b215e588c49b18270620a2628328951bb777aaa5e03847728b91126a3cc7b0de0d542ed554bc017a2f99aa2e5549a88aaa56fc7b155aac2024a07caa77e9068b1e62b860cd61653186d0c91b92c6628d90cb1e446c760fb22c588c49b11d23e089c181549885c9bc5b48817628c5d65294b2f02aa5e4d1a9027e5a8cb2bd2e64eccf3076aaa5e022e4d50560ba2177aca88a9012503e553bf41963c88d8bf1d83ec8b0ba1d23e0898aa38cf99eb3b674554bc9a32e6a44a513f2d4658cf13b1e88943c154c8103088a0320d552a166c7b0de1e6822de88a8906615c40a945bcb2d6685152a074240740501804487c0324554b2e06e0e41d2aa45ca6d8d2ce542cd9e032143a7b13525f378784f19e53ccc658c300728dfdbc8e51dc3d07e910230494678cb17e2f85e0aa174ad11a2806615c40a945bcc69e085152a0742407404c0dc1e8611141f00c9551678cf2b016a6c1
        0x8cd598b336fa510a78b317c508a697c34c2c45e0eb22afecb4355426f2199ec29accc39e33ca79980b535f43586f8e51dc3d07eaa2542e50679262c040c85910230474658bf86908dbcb821542f05f0ba42510a796f336aa4f29e62ae5d4d014229a5b4be19934cf0dc716b32e0b5f13d6280e0ca31a5426f1501ec53ead198b3366adf4598be2845f0d314429e2c45e0eb22afecb1e13ce6f018330ae2054a2de84309828a9503a1203a1572ea680a114d2da5f0cc9a60f90a611268510a85dac304c48ba1799632ebcccda26518cd5101ec8486f0f32c542ed54a4292d05a8b5a2e4d0a20d0ad85e65bd3117844ca319aa203d9094de17852ed61642d85c153428845c79959a623d86f110221518ca9d9af183ea9cc91b92c6628d92ad27e2b8658f2236570c19ac2ca5f4c61a7368588bd1893486c49d94a6c0bb05c8e8224fe1842c8530ad342888549883aa144c8a178b7d7844fc7591529efb1f50c4408854632a766bc60f9012503e553bf427e2b85f8fb22cfa87c14f702de45f0bc1d64545d1137c2761242804ae9a3b49684bc4a51552f268d483e927e5a8cb173268fd9561228853e13aa11662f9522a01622f07591553e0b5fdbd620a2d50bb5662e0d171ec28c6f0a01e33cabf57d3c330e6bd609603206ddf11659d0501c8354278cf29e6516a817eafa7870914f98735eb04b015c3066b0a814429e5bccd82d3206dca596b32ef589db8328051913b5846e05bca2e17c2f075c1512e19bcb8116a2c4598af0e0ea0b026)
      (chunk 4440 0x1c9131f0f8457ab07512010611140ba1e8330ae2054a2de87caa99a85152a07424074540aad561ec0f80494ea9f2b860cd61653186d0c91b92c6628d94400560b4b1189362ae414a6288678623b03c478cf21e53ccf45ca3926f8e08678bf1f6458809281f22c4759151670e4898f87c22b0570af888a5c5a93d290e14ba9a088b1189d9682d4c91abb081281b832819610f56e99432cba58d86e12a192188a118234c91b9364ab584322648570c19ac3685a8cb15f30c6c49d9387ac899188c12818c36431110fa203b64408ba214298829a0ba9bc7148a0699e340b79db2bd7148b972a284d06f05c3d87d10214bb64409a1171bc44cbc49f96a32cfd8a535c6ac1944686e12b0c4b99237258cc51b255aa321f95c3066b0b298c368bc4aa979346a416b9623126c49f96a32c5cd4894a33c4ecfc3d6a8ba8370950ca236188887a1c04b868120a84350920ce23e188b8760f4aa957634cf9a4aa987887511a294c49a1551bc3d8cdd9b041086100b1e13ca7981e83f552c598cb1862ee50d71b61ac37c728ee20642c8811823a614c70cb17f0d421b92080105bc3856ff0e4588b5166fe057a807a0f81fa9b63404190a1d4468a52fa65864c598cc3a20c618b994338684d71b61ca3b87a0fd220460929672e05d8c298e86c10c2004186e78cf21e53ccf45e1b9472233ca80cb17f0e09fbf6294c18570aa87253d5494b29ac1c137a17c2f05d0552cc1c6b0df1ca3b87a0fd544c185c9032164408c11d24a2b855135406f14f9ec56
        0xbe2216aacc036098570b91d04483288d0dc2562dc5a734e6204bf534a9c658f2236fe028468b2c818f101250a9dfa0ee1e8460658aa1ae69cc04d09612429e93d8c41bbbba7702e05aaa3166f80588af1b0fa284528aced95633789d13d174403d8df55ca28534989351bc270fa284520e2261dac55540cde29a2e852a7cf62685100b531454378899142f17145a8cb1572ea508a697c34d0bd0871130a85dac508a514ccf1a05408b99ba91714f014f9ec67a8a13502d4c46f22a183c479911b83848f58343d0cc23a130487ab789a2aa7d25bccdaa95cace0ab975340508a696d2f8664d32684c45accbc510e22621786611d098f43e8a113a27bb66fa8b9144371288110c40766121f44d89c3ac8abb276c53cb799b552885171572ea680a696d2f8664d34292d665d342884c50dd133ec5e2fa89fa187d134f11e53cc510a796f336aa5ca39272255cba9a0284534b697c3326987d9162024a07cbf42d665c7c3ea27a502221461582ddbe0eb22af8489ab87caa997b35898ab1171ec2a6554abc4067cd25c52204c49a1141bc3c4794f3444728e49be0ac16e3387d9162024a07c8eb22a44c7c3e1510f9552ac8808815ca6289712a248a540ed955335346049172ab3d8d24d3a68348699c522837878cf29e67a2e51c937c704e14678bf1f6458809281f22c4759151662d61c9131f0f8457ab540ed9553352f2049172ab3d8d24bea682f45f1c522837878cf29e67a2e51c937c704e14678bf1f6458809281f22c4759151662d6)))
  (chunk 17756 (chunk 8880 (chunk 4440 0x36bf653897d32c640cfd8f146b558ecc9a2217d31b11525f4cb1946c578c6fb4573fa4d0a20de262130f62bb1a7ec8911322745017c442d559806c1303106ee65cdbc572e1944686e12a135fa8bf1f6404940f97e814c3f04b1083e024c698d51a1dfbbe17c2f05d2e0741844505b10b02433f61582b9561347d2bc82b0190fe200413255e8214ac95f3106c160bbf77c608d58b31622bc5ab873266e89da019645a1ec57634f482f8885aab300d8260620dd9006511a1b84a85503220842bbe1d6455f0913390f62bbb35aed1d9d85f110b55662214d098832c661e234370958c87898d4658c40981883744c89d142f66c0e65cdbc572e2b85c84d7ea32c7d9162024a07cbf40a61f8258847a43e024b200aa0644108577c3ac8abe1226c1563b33c47a18d2aa443188de026062510a7a2a4568b51732c65aedc598be16a2c45e0eb22a2bdfdc0f7faffd538ec22c3a489c5b4d15d0ea23452b32319bc3cb095c88a3d3161662996e4db1ba37661e5195528b5f4bf4c09aa2b45e0d11492e46754b1442de66d5496058461cd79542845b4cc99036e500b5997276a40d81d634c5111a295326f0f48987b15d5646008cc22c05f110b556622e3781944686e12a88d13227450c6a2e01b04c4fcb51968bb179538eb22a32c7911b17e3b08b45f1d244dfc0ae5ecd78aa979346a40a53f62e6c05caad8bcd80be9a71785285d0be70055cba97c34c5e8d23f624a91bdb8029e55cba94d2f8699f50a734e622cbf5812161ec57634d75afaf70
        0x3e3914229a5f0d31a434eab632a2644e8a17b395736f15cc8ae0fc2105f8fb2024a07cbf47ea3e23546877eef85f0bc174c21ec578f40cd09a343a879102215aab315431a63a97d12a8c5d6ca9d9bb07621944686e12a06c130465ec2e4809281f2a9dfa2ad7ea2b87d91634f1a87c1a434d070759157c244d843d8af1e019762f31dd6aacc67c875102210ca234370954c4c698ea25518bad953b3760ec40d82608cbd85c9012503e553bf455afd4570fb22c5f6350f82f45f20e0eb22af8489b087b15cbb1798eab55662bf67cd263b0b3c4c698e86511a1b84aa624d11881304609f1c8a114d2f8698bd17d55b19513227450bd9cab9b78ae645707e1082fc7d9012503e5fa3f51f11a2353bf77c2f85e0ba610f62b9762ee5e511a29538b556615f35c6d95fc6c4be9943288d0dc255459e13c6794f3317628be97eb8d0360982407458461e351908690914c3d8af1c56aacc8c6aa59706511a1b84aaaa45caad5615c3066b239942ca630da19237258cc51b27ec588c49b129052a0c2e2578d1e382624d11c9119bc86478cf29e6628e35c5c2403a1203a02b05d1a813028052c6589b1205ab85c79bb60aa5971e2634aa91746c06e8a1e105b10b184694229a5b4be19934d1b8a52bc68ecee384674d0989f514f554cbd1746f3c4c6a36037450f082d8858c2796ba20442badad2ec6542e4570e822516c614229a5b4ccc3b8ae87511ad559918cde06511a1b84a9e33cb0958a38d0b62140e8480e80d42987e0b42102c0828448a)
      (chunk 4440 0x1d04482d8858b7175845790b21e4448a0b2261e9672d05a82f8885aab319f349342b603288d0dc255312682f120cb696b2decbd1746f3c4c6a3646204c0dd13227450bd9afaf77842b85c8e822416c42c5b8bac2429555ac4fcb51968fc1e42abb57e4fcb51962ab1f8443d8af2150ec860a879102218e0b556631a4be8954632a760ec54b06511a1b84a81b04c404940f954efd02584d7ea4fcb51961f645824c6a8fc3e0aa9575d6bda0e0b915c3ac8abe1226c21ec579080cb81732eab556629057ccf43288d0dc255a4a624d120d0ea204428898d31d518bad953b076206c130465ec2e4809281f2a9dfa3f515c3ec8b46a1f0ef4759157c244d843d8aeaa5974725aab3231a2e4461944686e12b0c8de3173c6794f301b04cc51c6c240901d2351c87b15e3f05f110b556613d27f2003288d0dc254bb2a85c4a595dad6674cc0d0b47902663826245c9a23f9e263518a360260620dd1222644e8a17b3605eebcc570b91d04482b45a8b6e69cc3f50a61fa350197101fc40102252c957a8c819c3dd640f12342a98146554511549402841a1ec574468a56aacc8c70c8de46f0ca234370953c6794f32a9628e361201d0901d015b8b05d1a813028052c6589b1205ab84ddb8f4d0f62bc7d8f2b556646343a88d14a9c8e81944686e12aa2d2fa653430c8de18631eaa18b31b3c6794f315f036098233145f4bf5c68745846be351b78690916c3d8af1e58d2d55991d00d8260ca2343747c1a254d09a38f6aa15fb3e692c753126808c1
        0x2e544b49951e2634c812fa6565ccbd983b576ca4910c6204d268b83707a1182f0640da55cba9a02da664b799b9002282d88512425c4816b32e23e05b65696d84c39af3206dcb041078d0243a36f6d0dc181181354568d12912925e09db092f2515491d92aa9595221864c618f83d0c81b64c1bc3caf59c702d287a631c9453247982b0411c25a130a928aa88e91e92b2595132a724884f2c32378c658f9e98b00f43206d608c0c4b08e84c643889876acd08e91e92a8b8f62a2654884de4323c6c658fb0507a190472cc84c5c90aa724048c243d8af24c1c8f924b556619c33c6824806511a1b84aaa85228750f220442c754831a4bea3175b2a760ec4232f60360985c9012503e553bf47ea2b87d9168d43e20e0eb22af8489b044689112a2644e8a248878af23e1e9e263497d32a200be2216aacc33c6823102606e1944686e12aa4554b80712a41bd8be0b62157b0bc1d64562e8ae2024a07caa77e82fc7d9161743e089be1610f62bc8f5aab30ce19e3401944686e12aa455eaa965ca419ea2e69298a3626886478cf29e6636c598a38d8481180d8260e91a92c5791c0a43c889132361ead5598cf9a49532ae1944686e12a989342e2552cba3922e4471b2191e33ca7998a38d848e2c0e8480e80ac1746a04c0a014b19626c4816ae1376e3d845790b21e444899170f42f888918296aacc67cd264106511a1b84aa624d0650cb17755120ccc9a632e66d5532f5568b8d39a48de7898d46c8c40981ba2644e8a17b35f5eef08570b9))
    (chunk 8880 (chunk 4440 0x1e12c26bf58d4124d2e1546edd6922e9492b25508c11a23a569bc3cd2a4494ab11e2409a1e44088592aea766520bc9a3520fd8b98c1282544b89865a8ba55a20442a31aa3b32f268d4849e2e6454dca5378c8d921e53cc520b8977786e45c2bf634e698d211950edd694a745d290de4323c6794f331471b2a40e8480e80d42987e0561684202e0b62163505810409814029844c5589b1205ae2dc79bb50ac1bcaa477a510a7975284534be1a684e31664260487510221634bb1d9bb076206c1314a55a12c26bf52fa69c24c6a8385d4be1a62f4691fb1a3d27b188b0f662eec1407012e1a04803a0c2228350920ce23e05933c47a0de034d09a97329a7d31789a2ac112525111f92a99534269538c85a3b49634118278550bc1903694a52c554bc9a352006c1303106e0f49f96a32c5cd4899e7ed0a55639d5984d14f3f512afa43f3f35f2508e91e92b26e50c9994088c1eb1a1698931b3e67ace99db2b2aa5e4d19735224fcb5196294679fb129284748f11f92aa899549b44326511a2644e8a0f149f20c699039a8b2e71cc46204c0c41b84f0aa1783206d05afd55687e056210be9a793af08428827bce28ab9753405f0d317a3492784abcd11ab51ae2f52944fcb51967ecc1663565e25289f96a32cfd842cf3246e4b198a364ab64a14f93828b799b552570c19ac2a0594be98c34e6d08fc952ae5d4d014d2da5f0cc9a6296588bd1893486c55296b32e4ec5f2a427e2f07591552cbd578bf26b82004409511a06582294548ad16a
        0xf0f33826ff300b796d9785aca08c982b49523b76faa6d98a2e450a681e9ec4d52fcde4a53ccc926016897858482a111e24823826fe66ccc9970a670cf1a0548edd5429157aaa5c022e520b99552284d10703088a0b6214494be8646f18bb1b3c6794f301b04c1183206d628e35be07412e2423508f568751022163ad517531a760ec4230640da2544681b04c0dc1ebf5812525e21d43c88110a22634a31d83b10360997b84b09afd65a8492a6554abb255d4d51de88c1281943746a3cb8551aa497611dbcba9708b8a99552aeb89a4aa97009a15522894a6f20e32364478cf29e6074114270540c61b03907a0fe2304a31471adf00e835056e2e0b3de0500b589b1271e6ed82a3548ede5c845c32d65c22e52cbde5bb475c08989ec804d1294de2e2646c88f19e53cc114270540c61b03907a0fe2304a31471ae0dbe01d06a0ac1d416844f781438b05ac4cddb8f607a4f6311620cc5dd8280e025c340900741844506a12423c33c0b26b4a5b4a40c81965a4b20f2be588227e5a8cb2d2546a92524a69632bc320659692c874b3450ef9be86a0d019c3aa376e18c3206645c6f0f34a90d52c0338681a8751022163aba9763b32e05d8d194a7ec303606d0dc1c038ad2546df590acd9488a12fcb043a88110b1d5d4bb1d99702ec68ca53f6343586faa265a0f48190b45d282191bc94a3198d9e53ccc8cd71b6786e45bc37a2be630c918a2ea534be1a629e625f1225a52ba5222344a89d141e2634881df37d8bd1881309212e241cbb991)
      (chunk 4440 0xc6c380975433043246a12a6d8d31964287511a294cb0c8499c33c68151aa476eaa148abd552e01172905ccee5142683d90725f86111416c42c3c97c6f0d8d920b34ddbcce9908ba6903d634c650ea23864387210f9460d51aa499d3425c0599d34014cd43a88110a22634c8112a8c766ec1d881b04c1183206d5ef33dfa93f5d4d504689594f1a8abbbd3a554bc9a3520b596b9735224fcb5196294679fb0e4d12915d13f5ee15694176f32d1707012e1a150cc10741844505b0d421433ccc44689913a283c4c69902f78c40982313f8bce65cbbf5812841d06111416c429bc86478cf2b19628e340d8260901d2049176cdf551a2e450a69351bc3ca799c2b7c6f455cba94d2f869a4014f7d4e4438898953328d06611d2a01a925b2389498d920a43651c84c528664c955a2b494ba921b24147129392843670c2186310632975a532264a6292cf99eb3a676b90aa9793465cd4893f2d4658a53e933c4d1fb2ac26a8d523b798c8b81e83f98ea6d8d331642875119ec4cb0c8de31763678cf29e62ce5c0c298e328670d71b65f4f0dc2b7c6f4580ab94d2f869a4014f7c4b020aa108010c22d2546a9262cb84412fd462f72d465a5e8c5a530951aa476f30e5c22e0e025c342a197e0e83088a0b61a8428679892f0ca196550a597bb4744c9a2191bc62ec6cf19e50360982331471b0243a2b2ce5a0b503a0c22282d88552cce97bb474c4899344323792958b9e33cac900d826628e343940909075db2d2546a91becb897e8b91429a4d46
        0x2bd0267a0ce5833a20b48829a20ce98288110aeb76733e2ce89ca670ce9a055129954b805548a2191bc6387983238370b38099682d46717ba269b939c39ec94cad1dc99d9bae00b796b2da28cb4e652cbdda3aec44c9a1101bc3d8ad1dcb80336664cbd154d05174165904f11e432c875119e933b37040de214a906e1081b441a4a4854d3916b4cf94cab1d9cd1268885f4ae64d138d11a2644e8a19035b6aae59ccbbf08c1903688d12afd6351f03704134107b066b41692bd975a6844c88271871aca8a4a10388a99964e29ac8b8388987760f6651ec5166f0f19e65fabe9c318735eb04b019036f0d0ccd69baa999606a9c20f51715794c6f0f33850d138033909baa99964d60d44fd1703d865298de1e53ccf0dc89502ca630da19237258cc51b29bc588c49b19c0dfe6f975401c04bcc199811c137f29e534be1a67c41c32067636c70341a12e05d9c137f7ec53ca694b1d36d531492e4a596b2d89b9358aa2c03026a8bc1e93d47b01303707a640dba996b0cc5dc3bb0dc25545afd0d1306400611141a97d18735e19e059606ecdb0d115a276c1964db52caed174d6580fb40d82607a640db9e33c8794f3314610d5dc68480e81944686e12aa2d7ec6a5f461cd7b812c10d12297823595148f206108f411c30486419b4a597bb475d8899342209b324b51961b24166a4d39aa1c6c9059a6a8d523b79ab321174d686406c1303d9706f0f19e53ccc51c68480e935e6a1679b0c7038097543304324cc44e15c116d2de5ac2994980))))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 4 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨11,8,987,0x4b868c4e1ba80d06e627318ec86da38f1a60d3469d5384e238f24568ae49e13b89e289b21022d52669642b0a42881a90725b23856ae4409a84d451ac8cb450a2e604102f5e84fb2ac25522a8af4d79f17b8be2f4979cdc84959598a36fe42b21146c464da6ce90689beb615d6112088f16c2224e05d81128898bc5d57ced376a4465da2a86775c45622311077bbbe1deaef977b2a05df5122771dcaae5348fb996162931730,
  (chunk 4880 0x94028850c2b8677282021044086f1d2b2544aa29e4bf37e4e1440b867720ac41a5f7c4f4de3a084803dc04104208c123c17ac1182604d09e13853948211e0bd27e23d5f809c0ae19dc82b4be201f13d378e901040a7d4fb9f78cc2a233c7b92924e24953c624e0a07b82529c1dddb8829c3ddf612f7daf18220410842c7ec1201047c41245053123e474f75040546705d541256e209638925a0f9e3040102584b89406f4de909612e3384a0cc71021cebd07a2265e489807809dc283a7d0270788f304a3dc14118f05d6411cc3a8748e51d015db38475cec5d93e67ceae80800e026051bfba97501cdd23c879cf5d74a8e0e298d5f2b0616ac586b9c79826f03b676aeb9d8bb27ccae80800e026051bfba97501cdd23c879cf5d74a8e0e298d5f3df5fea9180aa5798e7047a0795058bc179705624158f055fc10e4e9ddb3b5768eb9d83b2766f91f2a8e57497dcd3d37b2f8131871546231ce08d11c643937e74eed9da3ae764f91472ba734f4deca630e2ac04c2b1134e704c95720e45d6bab76ced5da383708eb9d7bb0764ecc7a8c746697c4e2087c0f85e3be3780388770e11da75eac1058ed02282b072141682c049292b2494aa103937e702eadd382b466a3816bdf058f05e3a084803c0dc1740e91e72ba0e298c40a9b106e70410b038f780901d01c04630107040380981403c19cfc1737040bc1733040d4172705d0c16f305cac17a90507414230504c16f5051e238043cc14bc3138330680672d0401c11450451c16ed05be416fb044ec16ef0549a635760ded4100905cf414db0538410030401417150532416f705c5c100b04054101704064101b05bc416eb040041
  0x4405f9c1043060a3197ac1182c85a0b6f60f4b553ced4cd69d89c6ce09b68281209ae82ef20b4482ef60b982a40b8c602f060635e1082fa5fa13bf817046094137a6f647889c7a4238450711b6230458d911149e83bf817046093d91e2f3c4e0da1bc1c4468d9118371c28dd24e41d13c3822e69508335700c419263546a806c1077f02dd13c371ee69e9bd9782a501338e0e20955ec0e0524a07bbf816f49d2b8f734e8de9bd97823d46729671c1c44e2bd81c332061573af41e48d119aefe0582771ee69d1bd37b2f0412b8e81a1c5ee2bd81c5531bdb102f7c41a97104a61ce096ff054a29552c0dddc0b1e60a5e189c1a0344690971b0251db5578c0b6053ef056e201526070e8211c0f0680e01b035064d4d8cb4468a24a8a6278101c7bc0878e91c9b0372680d9c42454103d25135268e209ba08490924426280ae220220880c9003bc771efb5f102b0a5447b9272504a42b884c4fb50423947a8e11e0880300a019517ee3de33c680300816bf8056fbdc2bee12ef41d4016880edeb3f308cc64328660cef61b63fe6d2da88bd9800f45ffbc90e2efc1d3f3078ff5e10c0e505ce3cd79eab5c83c371e0ec1fb8e074af41e83e4c6abd561151d05d3417a2fa5fa3f97a4ef5feb447acc64230650cc19dec36c7fcda5b5136bad81af03730661fdbfc3345f8a9072fa65ca903730691fd17d346548339282698bf3982a411dbc178904ac412b304d4c177104a9c17a4fd07abf8138f4c7389a1ca261c43eb18e30a60f77eed81b63c60801102104107cd118cb6a6bc41cbc177505e2c163f0591416e105df4163505313c07eae15fb3c74a650821940084e2128a081c504a2)⟩

def graph3 := build lookup 1997 (Bridge.missing 4 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 4 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C19 := by
  apply Bridge.chamber C19 (fun _a _q _r => 3) 4 dom extra bodyF singles pairs
    bounds19 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C19 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family19

/- Family 20. a=4 and r=0 and q>=6. The membership period is 4q times 2a plus 1. -/
namespace Family20

def dom : Form :=
  (.conj (.conj (.ge (.add (.var 0) (.con (-4)))) (.ge (.add (.mul (-1) (.var 0)) (.con 4))))
    (.conj (.conj (.ge (.var 2)) (.ge (.mul (-1) (.var 2)))) (.ge (.add (.var 1) (.con (-6))))))

def extra : Term := (.con 1)

def bodyF : Form :=
  O [A [A [G t, G (-t)],
         O [A [A [G i, G (-i)], G (q-j)], A [A [G (i-1), G (-i+1)], G (-j+1)],
            A [G (i-2), A [G (-q+j+5), G (q-j)], O [G (i-3), G (q-j-1)],
               O [G (-q+j+2), A [A [G (i-5), G (-i+5)], G (-q+j+4)], G (i-6)]]]],
      A [A [G (t-1), G (-t+1)], G (q-j-1),
         O [G (-i+2), A [A [G (i-3), G (-i+3)], G (q-j-3)], G (q-j-4)]],
      A [A [G (t-2), G (-t+2)],
         O [A [A [G i, G (-i)], G (q-j-1)],
            A [G (i-2), G (-4*q+j+3), O [G (i-3), G (-4*q+j+2)]]]],
      A [A [G (t-3), G (-t+3)],
         O [A [A [G i, G (-i)], O [G (q-j-1), A [G (-3*q+j), G (4*q-j-1)]]],
            A [A [G (-3*q+j+1), G (4*q-j-2)], O [A [G (i-1), G (-i+1)], G (-3*q+j)]]]],
      A [A [G (t-4), G (-t+4)],
         O [A [G (-i+2), A [G (-3*q+j+1), G (4*q-j-2)]],
            A [A [G (i-3), G (-i+3)], A [G (-3*q+j+3), G (4*q-j-4)]],
            A [G (i-4), A [G (-3*q+j+4), G (4*q-j-5)]]]],
      A [A [G (t-5), G (-t+5)],
         O [A [A [G i, G (-i)], A [G (-3*q+j+1), G (3*q-j)]],
            A [A [G (i-1), G (-i+1)], A [G (-2*q+j+1), G (3*q-j-2)]],
            A [G (i-2), A [G (-2*q+j+2), G (3*q-j-3)]]]],
      A [A [G (t-6), G (-t+6)],
         O [A [A [G i, G (-i)], O [A [G (-q+j), G (q-j)], A [G (-3*q+j-1), G (3*q-j+1)]]],
            A [A [G (i-1), G (-i+1)],
               O [A [G (-2*q+j+2), G (2*q-j-1)], A [G (-2*q+j-2), G (3*q-j-3)]]],
            A [A [G (i-2), G (-i+3)], A [G (-2*q+j+2), G (3*q-j-3)]],
            A [A [G (i-4), G (-i+4)], A [G (-2*q+j+4), G (3*q-j-5)]],
            A [G (i-5), A [G (-2*q+j+5), G (3*q-j-6)]]]],
      A [A [G (t-7), G (-t+7)],
         O [A [A [G i, G (-i)], A [G (-q+j), G (2*q-j-1)]],
            A [A [G (i-1), G (-i+1)], A [G (-q+j-1), G (2*q-j-1)]],
            A [A [G (i-2), G (-i+2)], A [G (-q+j+2), G (2*q-j-3)]],
            A [G (i-3), A [G (-q+j+3), G (2*q-j-4)]]]]]

def singles : List (ℤ × ℤ) := [(0, 0), (0, 1)]

def pairs : List Bridge.PairGuess :=
  [(0,0,0,0,0), (1,0,0,3*q,3), (1,0,1,3*q+1,3), (1,1,0,3*q+1,6), (1,1,0,q,6),
   (1,0,0,q-1,3), (1,1,1,2*q-2,6), (0,1,0,q,7), (0,0,0,2,1), (1,0,0,0,0), (0,1,0,q-1,3),
   (0,1,0,q,6), (0,0,0,q-1,3), (0,0,0,q-1,2), (1,1,1,2*q+2,6), (0,0,0,q,6), (0,0,0,0,3),
   (1,0,0,3*q+1,6), (0,1,0,0,3), (0,1,0,q-1,2), (1,0,0,1,3), (1,1,0,q-1,3)]

def script0 : Script := ⟨9,7,409,0xbfd5fe2fed7f3014801ad357eeb747a0453227913888ec449e88ef8,
  0xaa8168c16941d541a941ac416e41adc172c173416ec1d6c18b45e318d9148f1978c5dd7155269eaa76a714ed69eaaa5abd66a1b5657ad9df43a8142c1d42a3870d2492c9af33e9fe083d4f399dcfb342bcf178cc6e3a498fa0679b564778cc5bd314ed6e36830260e9d2893d16934ba0d0aa03a2e1d8d837a33299d747f4030eae2151a549e6b37a60704826144b0c0c064349809a2d2683421d172986a1bd1994ceba3fa018640ae582cad8c6645c873363c3658088141b11229264061a62f418c0ee671aa52be386065c786d023c5b8a4c8d3178cc695f1c65c7a04361e1309d3845aed86cd5c2369d8ed7734ec352a9e733acd6bb61b3571ece67b42a811a8d56b55820542c174b840784022950968835c8360839882a9829d82a183448348834c8328832f8336833a831a831e83098542f1857c74522a35c59971f89ba0bb1481c45c43a1ba9d48136219062105f8fd7f0d7178d824160c2ec515f1d53b8074cb8fb7206d41ba9026c4020c220bde0bc60b7e0b8a0e42080a08d1e78b51075b8fcc60bddd09c695e2d8e32c931e81a006db4092e858289828d826982708277827b8397825b825f824a25930aa56c4ad6e988595c5295349d4813409b04a3047a3e1f9148c474a54d637057db9576a49d4813448304930471072b0465072d044107270447072907250723040b0411041acc04c30632c130c16ca04c30041⟩

def graph0 := build lookup 1997 (Bridge.stabilize 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok0 : Unsat (Bridge.stabilize 4 dom extra bodyF) :=
  certify script0 graph0 (by decide +kernel) (by decide +kernel)

def script1 : Script := ⟨9,7,468,0x3da3978f5ccbc2fd756bab25442d14d2269647828c9213a29d123a14fd27ee4958121c5ba314a8a5652a8eed4aea5812409104769944cba659c69533a9a49ae4d9279af00f147887073949bbcddc6943018f8c7c03e11cd8efc66c2c41628b185762bc15e97e4bf45fb2fe0f00d327283041a60e4e5dd2ee1c04e0470313c0a8053e26e137ca3ea43520ae0d71093ed916c03605b049104841064830bc19ccc526275133585abc1530eec776bd015111177642a4951b730,
  0x6802698377826b83c682658274837e82788368837d826d837c82bf827d83d382c082bd82c1836bbcded7e67372f585b7dc6e4fc7b3b9967a8a0b12086609fe0e860cca0af352a232067cd6bbcded908343b1999c1e12411a81a708839282ec839382de839482d18395821b83a2822c83a3823383a4823c83a5825683a8824983a68331837dbf23915e541df102c844b1b86cc1b2e8286bd2059e8442ddf7cca673258c325b065f066107afe4c5cdf0cc5b8c69a4bcad6b75dafd86c765b3da6d76cf38cc5a1d127d41e08eb803f1d0e47ac29f0e078a89dda6b9d7f1838d61f1189c5cce69359b18ed25524316e3db3faf1a59b0df71bf9c1677ddb9d510cc33e0f0c5e27e2bd43e150d875db97c7219047a40603fbe0f618438572e2422216bbcf82183f8b8f614438b72865e2296ab60fe19101ec288719e48c846470f88c4e2fb63b31da4aa4862dc5a47f5e06545deb6de2d8361a0e775bb83c13ba7e036e82f75fb7e1c0d06c37bd5db7af6793d1dcf124f7b5de5e036770d20039de0a7663f2187c4627163bce8c8c7692a9218b71841fc32bc16a8acfd0e7f01d4e771b80f37b0d87c4627178cc6e3b339a31da4aa4862dc4763215c21d87f0caf145da6aeff80220f89438894907b36cec0978bc46e365a626dad76db4c25e6f61e108702ce2cb1aae04aa41ba5d52a9788a18372829e8373829b836f82bbb862bacc4b8ce2cad1ae46aa955d56b32d97cc2ad50ae843b1bca5515a974c263325ddc32593ca65745a3d26973fa062421d8de6886c58331e1fcc6a252757a99e28598aa4c0c92937339aab542b94a18a453b473afaa8572a94a2568b55b62b5738b2d52b91a984c665c8e8f4b45a3d26974f9fd0168bc610d8b0663c249fcc6570ce3014102c104c1b141c1419f41c1c105414a418fc1bfc1a1c1c041a4c195c1c241a7c1c2c192c1b241c0c100c105c149c1b1c10041⟩

def graph1 := build lookup 1997 (Bridge.plusBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok1 : Unsat (Bridge.plusBad 4 dom extra bodyF) :=
  certify script1 graph1 (by decide +kernel) (by decide +kernel)

def script2 : Script := ⟨12,10,1616,(chunk 6480 0x7a794a3c9e44ee9372a0f503283937062c1a38e99498a515294f1679f3cd9e8278d3d09e9525293549ca4f9e24f1a7693cb9e7278676b3cc4f227953cca3651ccec67729da9d927793b73b34efa7713c09dd34d0d006883411a28ce467a33a19f0cec67e62b3150b785be2e07430b685b62dc16eba14c9f24b92318bd488a32388c90d45c9ec9e0cefc76a9ea4f5cf0277c3b61da0eacdca3851c349114923b81dd0edcc3460e3911ae0d8ca4751f291947e723520a900e582cb9de0f387983cf4f7a8b13dca2d1bfcf08794a701648e0277aa65512290d446a4230997a8bd85ed30f29214dea453871c3d3fc9fd32a194d3f86f34fb18c13ea35d1d6a7c1462a004f6a8bd3fe6e637429894c065a32b0fbd466a61532298ce186e93199954e1660d1ab974c4a22402e3a9b1450a6d514a99944aa731668b305a62d21448a34bdc5cd1291704b90a68535289873e3db32019154dca2a535a89ce603d51ef0f747b071236418507ca3d951ea8887d83f653aa9c87e03ed529a7c9460a749eb28053ee9f112a894c48a9954cca660ba22542e1a9c47e266c4c22504b0e50a299a43d1dc58d4b9a56531098725f12f51d290948095fcb0095a4b940e92e25a72d416a4b325a62cc16949c6de02972e74b54e185f92548a569432a42f34a8ee1960516c1808c092c91646078c062a4b00ead7567ab655a27493a345222f52cc8d946722ee064be65f3cf9128494e2d096c607f3f52a594a98171a68d3cde26de58b2c84de4b34e1760655c2add3a7bc25e02adf785bc0cea3443a205ba2f0d7fd03681baf75782b648ca4e767333858ae456a2b71588acc54e2a914e8a7c502282b0c5683c75e3d1578aac55a2a11518a4c4ea27713389a2c2d5e0a987763bb5e8114c8a6c4f227b13889cc47623d112889c4f9e1eacf5443b6ddb8ecd7a8bc2de14a8f581ab9d5ccaa15513b5222ef097842c45dfb13579dc5115f2acc7803c0550ceea892acbdea0f4f57fab095831477912cf564ab2457dabea2a4ae954faa0222aec88883b2562aaf455c3ba1dd312f7723b9dde4ee5598ac595eaf1a78dc4fde22f197903c49ea6f5458bbd11df0ef57ab2bd9e9cb3f58cac61eaab1b58d3c4de2aa9358f2a5d609730
  0x16476b432e9972d6965bb2d9acecb865ab599966cb26b232c5ac6d656583589a48d226903485a3ed23692b411a0cd05683b409a02d0363131998d0c6362f31818c8c5d62fb1858cac67c4d3545a9cd426a634b9a9ed4d6a1b4bda96d50652b229912c2c6a3b289910d416a3321da5ad4064334b1856c9f6a534cabf2d496a2b4d1a22d3366bb549948ca6646b1dd86ad446a43231946c7661a322d866c32698b1d5862c30617b0b9a20d30616b2819435f8afa57c99b75f668933699b2cd86acb3febf75fcafed7e9ab0cf0678b14584ecd499e4cf682b4039924c968cf468aa9d2b695d59aa636ce1f7afbc427213cfb67da3ee1e78f3e87143b21cd0d487443ba1bd0e087543921a50b8867436a1b90d085b10e887843e221111088042a1c210d88704281c00e0882c41820610686e83761bc08d847023011308a045422c09404b025c12009143121950c086143242a50c682740ca17d04c81740c08603b41bf0ed885842e1bd10386e012408d04743edf0a7f43f91fccfee1920c5863c3041830c21fe83267f90c7064431017a0c505fc3027f80c806342fa1890bd86302f01790be05782dc17e0b91fd830e1860c285d42ee1800b985bc2e817609385742da16b0b505a42d01640b2859c2c21630b005882cc15b0afc3002b41580ab055c2a81550ac853c2a21230a705402a4122027848427c13c3d89ec0f500ca7e13f1a1d507e7db3edd0b07a77dabed10aef6c42b0304f547a93d1a039f70fb342a9eda62107542a083cf667ca3da03343bc7b23da81004508397e62229f9a0ab05482d21ca7a586e80a408c8374193ea50f01f043e87cc3de1ed418a21a13e88e8503ea10f4fc143c82ca1bc1ee11187d10708330ee222511888b116223c4571071081ee0f6e0cf067224109af91408203dedaf6b3d79eae6233127d8a14c05a02c3ab012008e757826d1c911afaa7e83f3e14d0b6a3a222045487e114c2b21510a7a2b853023e14808f012cfea1950cb04a024c0503f71fbc29a14a090026429204d02606502541290290144fbe7ed3ef1d78ebe78f3c89e4cf0a7863c39e24f207923ca1e54f2c7883c51e0809c75a3aea8114b8a5a52da966786a3a5062829416a07502a8214123461d2a9),
  (chunk 74976 (chunk 37488 (chunk 18744 (chunk 9372 (chunk 4688 0x43b92915b03c41d81fc3d4064c58d8cd54d581e81f419581712afab403f83180c860c40c52bf5572dd55207f5bb06302c2cb01901b1a1685b45b61885bc1761a25be5c01d81bc1443025c32c9e0c402543343589e4c44c583cc26c3689e8c64c682d83243d4b6c3744104003183c42ec34c3b8288e93a95f960b2e32d81d81ea9102184d94c24fa5004a84b8f03203427552303909b32449e4a0095097164ea4e8cb40d29d298d98da4da8dad2c02a02b83ccacc2ac390a3441c410cfc3ac4003f04384483e82942d83a0458aa03e03804644299583b03b43b8b7d5b03c56e96e01fc3d40b006cc5994c9e18004c11442ea2eb15a2ee2ef14d1752f216719112b188f28f48f68f82ea5e42b45de29a2883222ce25634246088d4115a15b6562ea08caa1a21a45b8b74b70ac25b60580360fe136ca612e4f012a40b04bc59501fd52155c2f03142884b2905106216d16e84dadd81616580db2984b93c04a8e4aa4a34a907d06107607a057065019141761784eab76a8e5b60585960c61360360320ae0c294494612a12e480160850c12f48213d04be2092b13913a1251280d20625e828dd048720a37c11da828e1047820ae841222823cd0572e0914415ca824d50572608e3c14718248b0574e0901c15d28238305746091fc15ce823fb0573608ddc15cc824730572208fbc15c78236b0571a0916c11af82b87047c60ae24123382b8b046a60ae0c1264824db0573e08024100a8223b0425208f5c126c82b85044720a39239aec2ebaeb0ba8ad17789e8a68c88b38958d001820070424e097f4100282017049ae080041
          0x8a85483c4e8b8024825a0ba0dc06c07e0b20ce1d8cd0256cd26cc94c94e5321c851a15615015c5306481d052214a0860721d607a0681c0cae2be4ec2c64ee2b82ccc0120125998a159a4b30b48a1ccc49409ccb2d754cd467ca8092804882465c66c6899b064cad99cc7448589c09619a99ad9c90938b03245245967b0fa4d8ad89689f0a70a28958d2fd824a45f45f650ace2141201259989589c8858750cc0b30b3cb4967cd109284fc524b2d754bc8aa9964048824644ba59b049072d9a069082c8348388419bce0cb003002f59c02914894954a451453856c4ad832c824ad32d1ad12db85b07606886f0840513370622d08f0c10c228543737837704b05405104a1429a5d85da09016c2ce5e05e22b4a863222ea17825614428c294296866cda0960a809409e0a28806e019e19419c19218c809f4dc4dc033032831832439429d79dd807006050928203104bce080ac12f78241e5825ec39a412ca218c14c18c20c2474472c84c8346904a539b3253250b3385405719d05598918984d85288708908c88b32f8851312027511e0668694294812a12e1414ca64a68a60140130128397497717793a09232e88f0902539b33320b4a64b00a80ae2b30e428d0ab10e1120fa2a40a50b60e82902911162a82930eb0fc1192940e00f810a10765e4a04a429832406104303905703d0346606635ba5bb0d12df0bb0ec0a26025504bd60893c12f9820585964e858294e6cc036960a461e6cc42cacc390a359844384483e8a902902d83a0a40a44348b80458aa0a4c3ac4003f0b78464410a503803e02f042841c2899783b)
        (chunk 4688 0x3315543185383204ada041d99dd18c575a2c1941e41e9124e2459058c571803e03ea329c58b08b30ae076852d30b568053914e15b12b1018a50ad0e580aaa660662728a9429c27e33e54032e336248344cd0326706256554d020e40e00de681ccd09a181c41bc294c1d61d58660650630648707729907b29b06507e0c5a6144d0017829ca8e2562b620154158a14b099fcb2107cb44b50a18a1ccc0cc4165a016fca24cd44fc67ca8053956065c66c68849064d9a04ada0da083043090a130017418815d39c234082f03082b850b60c00a20bd0855a70e5607122be7162c62cc2b8254e15182d42f028828620629429293130e50e820f92392990410982a82b33f1980c882c8d2168ad406614789f9080ad0630652a58958640648923341c202f02b830030a2f9c38a88ab0a7ac33c3ac41f34e06205905705d05f4293ab0cf0ca0ce0c90c62057e5825eccb0cb2cd64124965d2cd424849a49c4a0cd085483c6cc94c94e9600ba0dc10e0b20ce1061c851a67215615015c1e6cf88c4384483e8a903a0a40a442d8294458aa0a4c3ac4003f0464410a503803e042841d9799d9290568bb8bbc1841d84acbc815d9e59e8c583d43c43b99ec1fc06418d5555143142f028982a4ab085e170051062863633644a23664a64a72c12f135535608c0760e428d0ab0a80ae07a07d0e82902910a50652930eb1000191042940e007f08110754855708e08f0bc0c53650a21560ee14f0f015146d601a4cf0abe6c60fe6aa6ac0320f40fa0ca2c3589e43689e834c374303c16383283e0414e2ea2ed24d2506750c4a24a427c5d22
          0xd02d35265b10c506e1080670a40ec68068868f3ac3730e307e69044007506507907b44d3720e90e70e0480aa0ac5d25daaa6b6e5805a2a40b56b5418a2101481d81bcd0044349a5d5741fc06415c188eb12d8354370a4c34c36470a2974175a3daeb94281e16616789209689f125904943143998816165819b3434d1628933519f2a001201b67419719b1a266c1931cb2b66731d121627025867d2521a420b20d2102c841f6940830a46930d16975a90560196990d56956984364260dc08b087500081090606789f076a11255612011a10221a54b2107c34d0d909820c36422c21ca4c205400240714296420f833b441d606ab4aa2321303a83734b06986c9499d89d903d83f032950db0dc41f4503b206707907e065125b01ae1b61a610b6d4a54e056c5384ac3142b4681e1661678a2975a3daeb94314399883216916a2f230381616581989f12590499a8cf950024b491c0562162701d401201b19719b1a201925866c19367d1cb2525b75b61a41080ec20b20d21041f2c068e08312b14e5355465550b50bc0c50a268f6913b50e30903bc4f834308908d0816083ed1ed2010676a85212010e10211611a86e7681d21ce1c040394b583803a4207515319e0738718700615a15b62d62c2d456956b55656762e1672f02f153912d13e0c51450de1911750b56852e0febaa50a07859859e28a5d05d68f641250e66205859606624827c49666a33e540024036cd032e336344cd8ce832639656cce63a2d18908589c09619f49496c56c16bc6903b042037882c83083483884107da1019c06418da21a28eb1a1c315a24))
      (chunk 9372 (chunk 4684 0xad0a68e5895b288a31058a50a5a199ba817018018a1e9b78a6182b651b41141466c02201f02502d01201c2ca2cb03b03201920237048549bc9c0bec74d9ac310693f99399432c32c82a9691098e88e5925974aeab540921048a7176b343288a2a5809588708907d1520adb5488b1541a69a71a79781b61b59b5355283691190ab0b60a80ae0f30e428d0eb1000fc10410710a6760a50e80e00f81a425325842a41e4805db4834845dc02101e0bc0c503b0320d20a20ed0ee5e20f102b0f50194ab01c024602be4ec2c64ee2b82cc18bb8ba4154b48b4c4917601fc18d9a0825a9d9443443499e0b717752a0960a619a810c9349450796ed6e16f40fc0b006c0cc0f406519748922ec334104b28a583530810e1122a41162a834d34e34f1190ab0b60a80ae10a0a56a325866a24d25025141e36666903603f0e428d2990e82912983240eb0430390e003d0346a56a45bb2df0bb2dd0ec0c40a260058596032036116e56f006c0b006429379382402f02f0a49a432f505e06f87685205a8628510f2cc69b2856a108596904c0ac3a29a5d85da6600244b042c3a85e02b427e292cd8322cb0cb22563964965d228c248bb0294296cd0412ce8d4041a34849a4a04a24a485483c0ba0dc06c07e0b20ceccac0820c24a151f00f0b30b3cbb0bb4b949589d092c0b0b2d8740cc94004806c7519b1a7cbb358e5adb8d208410590820fa12a19a9182c84182e84384585234e34f34e80c83fb4c8409692b3aab14684806f86287a25ba5c1da9d99ba34008188307f87c95107907d87887c077300630642ec2ed5514235b741f2
          0x550ec2e36130de12421614907f1081d466814666b14b58859d01201b0c466c6ba1cb65120b20e21041f52303603f0a46bb03d0190330345970390bb4c70a22b30b66008608852e96a9ac184d041c0c8b30b34120b40b440ec18cb501541fc064606296e16f1428b699785a96d85e0b894399889f8a48520ba19a8cf95032c8b48cb8cd8d1359b5c1a6a21930482d02d159d0632d405507f6ad6ab1d130966b21121321421641f3aa27101e0360226b714514648c61d5fe6135ef14b03b0320ed0df0d20190a201c0253ae4b910d1116af6050ad6a2da65e4e2924d6c1d2452285c4a1ccc52384fc18c1fc4905d0cd467ca805399a05a465c66c6899d1a8864cb444ac15456daa57c523d8558043480ec37c3b5a942880d00e5324438448a90458aa042846580191661669428b69979d518402416816881d8b894314399889f81135603196a35a1605528917433519f2a007f16919719b1a26b319301901b01c0254f64fa3ae50b4ff4fc0ff0f968f1030f233934c0dc2930d51060f40fb0d90f10f80d30ee0a210863c63515a14d12b6005605805a50ad445706826a46a66ac50c50e6606620905a05a282253068855655e51266a27e29233e5400c65a83a232e3363440fe326d56756d5c9f076a768762d64b1400a3884484c8583543fc3e5a3ca883643703d0b21ac13eceb4edd3dd2152197a12343ec34c4184444343c840c2902d42f05143e03c5ac43b831428842845c4611190d8ee40c00b9817e412e05f05eb14e15b12b0c22622a50a86e56a77077206205c252ed2f04544604282904184b35816ac72c7a0a)
        (chunk 4688 0x8a4a36d303359557115a14d12b0e148d8e828cb2d9aadcaeea4e05a0aa5a40240360c60fecd8d74da22a62b4a48256090d4ada429e2a22a47aa08208007a08608a52e7ac08c08e7ae8a684c6b614e15e15614ab855455ceec5601110640f40fc420a32cab72b98a701680d81e09580cb67b6802893e82a025025826a189dd8b00af0ae1727c3be3bb16215e15c0c2c82ca87485c78209e0960a809424c94c85418ef8eec594588578570496da9429b8ad8a7095861682ee2f114e2ea2ed15b13e2e914512b12d1842650065265472cd8c6189a89be9bc95a5b6d9434a9074472c4fc524d6136532410c1681841799ace5c4d19980e415c4c44dc4b9964ba562176006c82594482c83484107db240d80fdae80d00f548db2051418cb414e94b05a05d9a5180162c6ac60b38bab57062da2db6ba52301914507f2d254853b2d11681766941c566d8a5681566b614e5465c66ca7467ca8064c68840540570528317e2816c30650465a50a2da65e26226e2f86ae2e250c50e66227e2f42685122e831266a33e54025c31a5142d232e336306344cb2cb03203023265d24962ee248bb0d66d72d44cd04121a25bed84c0b80120b40b443b0b8c37818cb501544201fdab5aac744c25af49589d1ac49408599ad621afd67404806c2ec3119b072c69082c83907c0d80fdb01b04a90e0532010c0e40f40d006581a69a78558540570528665f2e96be0a25901246a50b666803d4d60432971ab3829a5da2562b4140cc0d0ba565c0e44902ecc919a0288a642d936068a20a294296816890418486896f970174b5e0c5e93300632d4
          0x2197c7852360b63b78046c44854934ad6cb2161d420e27f66b2086511c91ca1cb1cc1cd1ce51c41452d6ec02202d01b6ee6d658856f41241351851a6593611360ad6ef6db01e01c02302645845913013312e6082a8343460c07c094d7007008829a39a41ac09889b89a097070a46e14146e202d6e66ba6d62f252a51d1912d412d6d507f1676e859459b57706203303c0490196ea6eb17216916c3323bb3de32205f05b0574c2dc2e08327bc0b20be0ae1d06109016417415c28b994f9988b80b60b4863dd3e217033217316916c0e66068e2d82e653e2d22e01db3163166967d64d5ec0b00f01240cc158065b8c658ac4669b9020db9464c6806850890c502c21c22c240204e8ce0cf212203203843848046840894174181a019c1930a7fc8007fe12010a11211a1022018c1915f94a8645b3030baac3ac62cd2cfac9abd80901601e02481982b3361420beb6b9ff2001ff84804284484684080cb7036e1c6de0752c406e2c30676886df3e26dd18c2a13e43e607b07e0652231c31e8907cc0f20fc0ca1d0e90e4628639b74f89a2019d0610646185fc5dc68c40c114e8bb94e0c08c20717917a6c74005172e417c07106a3d206b0686d96db6da45807467706d06f4530720a73f40a50ab341545ac14a14e1115516829c2a829428560569fe34421403f1fd03736c03a83283ca27227858058904444430b10b0082f668e6946962f431030431831e2ee3022c4f44f95bd47c06dae83052363b6a19420a36632c96d16da950a281681bac416f03196a299a9129080d83f82a81d82435eb5d35298781a0a581c8a3269)))
    (chunk 18744 (chunk 9372 (chunk 4688 0x74e14d4adea0c61a4ab61c0f00f55d410c344f58325a08318496fac1b5d2ba83201e3528713d13e2c10550565862eb5ab5315425501080ec0b50bc0c50a2221bcd1e5825c0ae87deb220780c4d100aed4a30120125c04c01c14298198310290590889e89f16606606a94792512812b24d0650ea0d23358e60e68e72d22d2b81ac32a0a9907606f06308405e05a85134ab8221b02a025825027828a229e786d86c869b027d3d13cf0dc0d90d30c190192dfe0c1349f01289f415029481e71499e78269e882882502a0928f3c73ce00e00c0a592ccc27e7b47acdfc0980940a48c68ae28028434138141158500f6050c302b16816983386281e166167824aa52a7aa9019b5289689f0a2b440959f11f799899e0aa8660a78630a88642299e0886fb0463a6a8822a2ea32a28de260060660c65065465882877678479c0c20ec0e0556558686a2c3a265e66cdce56822a1fe1f267ed1e4944a04ac41041c42805a2aa1e81981aa5540bcdf4c199840c6905f45944343c8accd30d45348f58370a4dbc99ac1c815c728734739b5c3c44443ec4180e5b4010c3641bc3e00d00f434c3b9bcc421be0190b51b98bc8645be5bdd55031580a717517689f1748a28968958807f6f557e01913e2e919106367712d6f66f714e2ed12b14520a6ca8a16a178144143143195483205151444ac54453c497535d37a03fb52831a9b2a02a785a85e0628510d54e53053f0c50b50bc0a20e1da5c25c6c58584b081a45c01be0c8a88a6a18ad4817816a14421422e23086c8201161201026406dbb8b290457507448259ad945660734b855c04
          0x938ca1b02a10410710a016825b5d38e16586c809069b3606d86e1422228be82782538d0e88e98ea30838db52819b1f0c8b6636b9f62860060072f2933cf30632832a32c41433f05120820e21402d04a6ba71a2cb1d11d31d40126ad61071b2846a517d03363e1916cc6d73ec50a00c00e4807607a680c220882ec4f67d8a1aa1cd987ce32c33c342334326459ad944b096647340cd5d5a900f0499f99e06e14986a86986c877140d50e37150570623243ef3cf33f0d90dc0d31a27a27c27ede206c07e0b20ce106e2c28c1905081482c845c180b5bc9ae8b2d268048751c019ad944328c70734738309618421c3dc40325c45c4c0cdc48159c516ac35438c3b1c55c1c15dc20188c90fbcf3ccfc36437034d802e82fa142131f5860874b4a873b410700b33c3ce3ef32106205f0570e59cb32b30b4c1a21bc1d8d0420c18ca8cb1051c308388500b4331bc8cf0f38fbc111a200f4064886206281f82c83398320a10290590897586316f816866309b5d19e1e70ea1f7822190b2883134401e82f8e682bb52ab9019a12b333e34e30632832a32c41412d0dc29333c68f20820e21402d6590d90cc0d56f20d36ba49a1d46511cc1cd1ce4d370803970c034460fee1ae1c60c650654658c0e1fe1f267e678d1e1e46726986a06a241041c4283a81b85261aa1e81f620620cca21b21e21f039c1a61dcde894ad1038ad503c22504023424020449539a728b28aa070468480448408930632832a32c41420820e21402d6f26ba2cb49a0121d47006510ca31c1cc1cd1ce0c27095860ec10870b0de68f5743ef03c6886a546d)
        (chunk 4688 0x49949c15515a12d14572760de206c07e0b20ce10660c658828df859c1e467269869c6a06a242805addc1e81f61fe1f2d1ee3220620cd741e21f01dce5ae5ce543a8cd6b2ab3e2b42eae58a85d8bc9b3018c881c1a717819e347b8caca0663358e80e90ea1bfa4ab048d105e05a851063064229a2a0ca8cc8c98ce8cfa2b1be81d206cc2cf5d40f22b333934c34e35035129729672b1a56e60c6546585965e44121e81f61fe1f2d1ee3220620c53441c4280241e21f0688e4a1dc97ee542963a8cd6ca2b3639439839a2cee2e7ea9a67a8ae226829226226e29a28c25c256c124d2558258342902f02d4314288481f82c83398319419519620a394093242cf0386ac20820e21402d6886ba2cb01272570066c0ca1530c971f7212e063d71a1911d01d11d21d31d47177243ba64149949c15517512d14572372672772271e6f90ec16764360210070c942ce25629e2a22a48a68b07006fc2182202320742148b62284c458aa0d380fc16419cb2dc5d2652704640484b4515c953f5c91440555ba44adbe453dc8854514d160430440428f00713d806035024fe4fd16516215e15c0e1bed1e596c2ac280242b6df2dcedd27d8a2001801c39bc5c842d92558658503482f03b437c288586f17097108407638f0666b7130418818c60060660c6506546588281984944a04ac41041c42805a67879ce02e28d747de088596d1007a024d4a01806601cae479a39a3a234895bc4c18ca8cb10508388500b5bc9ae8b2c049c00c70309a08344349c65c60fbda21c74354a40f38a4c134f45c70150fb4ab8218319419519620a06886
          0xff0f968f7190f233934c35035120820e21465117d6ce0f40fb1031061ce6d70f10f86f90ee5546f70c554210de206c07e0b2e841819c20cc18ca0ca8cb1051bf0b84b8c8208388500b5bb8b81ae9d047519ad9456996796647347381240f00cd5f5610158191a95c38434acc445cf821dbcc454ad503d040234240205817db03b9882c98319419620a39708410796083f9ddb5610410a016b108e6941b28b5d0318be8e88e9b9e8bab6bb26b1fb2382481981e352ba0086959b9f888aa3f73f605f0620570ae7c56c0ba0ae0c47f47f622a230214290a109844c45c4282b9881b18319620a17db6613d9ddb5610a016b35b101d78aa8af0b60e80e88e90e982a8a9b9db921f0374b7cb0f81d96782400cb9e01a2403972904d74932938934d9821a56669c25a28a27cc402220aae6c2ca5122c42b8e7221422622822a56ae74df2256c3e29e07659e2a22a40908b66fc032074068a1cdc13c1450fcf705c85c05a4436608b88c08cb1039c02ab9b827828a1f1ee0b90b80b48f6ba49949c49a6cc6f912d14513e62061f12b05503b2cf14f0481520193800340392c2102cedd2c847c20660a8e662141140c46045442829738b00b20ae0442e43116416015c0a210d742cec94078d4a09409686c58c22e21422686887e2dc2e42d24990991059c5684ac282213e18e98f18f99019099101b01f82c83384198319419519620a01e828992377048046844b981a05f6ac20820e21402d7020626880810576ba6a52cb0330340122ce2cf72972566c34e72f1531082e164b63f2e019117571a1d01d11d21d31d47173ba644))
      (chunk 9372 (chunk 4688 0x459ac83967d69966d67568ce505d43b059c3103442d9afc2882ecd1b71b684b84a8419175529c3351846f165f75709b4b136d0970951ad5859ac8a5e01d8b36cd642842c74c910bcebee16c18a1781a41444837837dd51678a5ca612a19aca688508597f1cb9d553c93b83ac390a343803a0a8cb8cd94e8cf9500c98d10731627931528c31a0e80e40eb0e01268a68eea40cd2474597ca5ca60f5826ca68d042d9d44ae4838c20ae9944af8850858e94e8ce9cea4e7d3b93cd3c922179c41c4103cc3e8c559e03903d43ac4003f03142f03c43a03803e02883b9826d9a21c104b84a8565f03b03c1d120520b2112c92ca2d02d124774f1a49a4a60240c65a8348cd4e4a0fe39239639acd697c78e75e98ce34da4828af4afeaf0ae8aecafa2961942a61841a23222ea2b41bc2ce1d8e9ae9c192d0418818cb3a19ce2219e83ac0f4cf5810410c1000f4309f8a48a90a30a78958635803603f34e12d13468f7192e974b3d43260390346f503b03d52f0450b504774742445313513012e3626226e25c0c0d80fc20cc00c0cc18ca0ca8cb1051d107443c8accce4d30d39d2491a81a89eb269378986997b7392512812b10410710a01698b87a07d87f87cb47b8c88188302182636701c8a58be8d237935d06107887c01e81a36b8e50e707737cba4352831b7bb7eb06e70487462cf74745314815114614f12b12d53d54c0bc0c50a22217e19017a18c144142d5b9c1219994d14b8f645144b44ac53c545d142dc2e42e9174f5c148140128a96c22ea2d8290270250607f6e370d70e6f130632832a32c1d12d432f6e73d60
          0xa740fca700f4610111b5cfb1836601d8e615b17f981182993994995b9716516692512812b10410710a0090d2392b803b2181cf1d43ba28e49349972360849c49a61f60a60d61016c0f40a412d0b514513e14e0bc0c50d20a20ed61a15b12b6e76e93e95102a20ff0f90fb0f876304403d03f41841917216e16960a227c0a242061e420c1dc1e2207440edd84181e3b0168168aed052360b63b7896a12596d242989b478c20c2aeaa4010b1b3bac14e1439b690492c1281a28aa9419429873359410a98a5acfacdb658ba8b39073a68d20ad0e6ab9b01d175003b03c1ca41f2cd2d05da03f2d424b03d5d504320929729875329a13f14965975b2e918334675512417c72e66875666975e75f2504a866a67825826f5e372a0ed5a4ac4e44e80905a05a2086cb2cd64944a00c65a80aa5305d2b3eb4cb36b3ab460febaa6822482ea1d82ce1881a241206ecd0d5634841641c83ed7607e296d8028c176d7eb4844850858b3410dcb8b2121521922179d7f17dc2902d43142f0d883482883b5809b30d81d74a44a343d0a31d70615b10e6ce713a8e6441c4103cc1143c411d0a10a43f43d83b9788007e14902188214a19f9a00839a787d07987c0770780789af07a07a9ce9cf3ae0c80c68c48c2b620c099c0bb8bc8bd1af8be8d1997242872c804339d39a39e28319004518d17d04717a42442518617f1772453866a61459a52e30850e4ea534d88de261ceac296eb028ce5ceb442842c74c7389d49de9d89e4736910bcebe816c2081e61ea1f42001f820e18a1781a41e21f01441dcb4b4597d964cd594026dd648259)
        (chunk 4688 0x56c44021c22454822c5502142321dd64d58614ae5b10ae8c30af92a92b025c25460e615b182993994995a089dd16816888401b20a1d7b5610410710a3770aa8af0b603196a0168a9b24325b2883f8ba8c88e78e80e90e98ea39eb9d8c21f014e14eab41e41f2ca0482d02d12e124724d25320520b2110120632d40552e066a72507f71a6ac1cf1d11d31d464864b4164173ba64a61f17519116416015e1676f915c54ed2076078eda3a2ec45945a0bb408c83c83e25aedc39bb404818cb5092c93494c81482c844a75c941fd9a8691c68a71da872472c738b7cb80611075065050f1d4f54bc3b0379bc433c4c83282f02d4339d2c288318324f501041141000f5801fbb481d81e01e8e8bb1019965166968168aed021822096b7680901616a3b61524b29727b2e948a48129d07f5d529a21625829c30a2091842756f175666925066a66b76a5a60ec76b1a41c91ca1cb1cd1ce7004c63ce53d52f0ca0c20cc0bc0b570b0a274c0c60c96041c42059aa9aa7ca3c72818a17814816c144303443499e00ec0f1bb51d95d57dc9e0a7482473485994482c83907ca000fce600f411410c11d355095d2c4c8e8e615b17f981182993bb40732932b41103b03c76724a2502566ac20820e2146ee2ca2cd2d01917551a40120632d464529c1cf1d31d472507f0ec18464649460c60f3cd6f10de0b50bc0c50d50a271d69503f41b60e5c07607839856c5fe60460a64eecc28ca4cadd94b28b349289409588208388505d4048691c959b073c74c750f34a1192524d82182983584438c5f43b02902d42f0314348289a3da41441074
          0x3183f896b6226681c81a00cb52815816b1e31b31cb1da468ad0c88ba8b38a2895b598a98a90a78aa8ab9db9db0ac086888bc208508b88c21b2209dc818017301131154424373b80302bb02e10210ee65c26765c08ea5165bc412eeeef0f023a2cd6c4cb22b6e322f0441cca239239639ae86b0810c58683a0c811458a21ed4a11ce7c10221a10a81ca0510ba8baca00e5d3a0568bb8bbc534ea44c44dc4d05d4bc859c4fc4b84ac644a8e615b17f981182993994995a08a0a12512812b10410710a3770168d235d3ba0e78e80e98ea30383fb52831b10b11397327bbc833b443c01591fd9fc9fb20088c08a8868888852f1962b168819a77f40240819e1a11931421a566d10222ef6efa0dc33a326342efc21422622a8968768120f20ea0fc0ca5445c460b990291290f81f81e41d419450d00c9b9f0ce0cf0373be08508b88c21f22620283a83c83f0329111311411545c43f40407c07507b06514848844ef433834032c56232633424ac8fd9004434445cf83036961a0ea0ba0c20ca0883a1620878d00ce0cc03533bb9f0c98340868cb0362069feb77980320331086ac2cb2ce2e301b5a664b66b1911cf1d11d42b67414142c30370380342c30830a5c6d5853850e53a68aeaa2aa50a61cdda27e292e5c2a6296cb22a428cb6e29eeeaeeccd63a23a63a856cc42dc60c6d4a066e64c802ea988448508593400b0b2d07d2492440e406c0d818c1fc0d00648166166b1e3243210ad0ba8b38958903b03c76f2ca1087730122e177031472559e03f27803d09904304429777129a1d13432ad2b077266b2144f04ed18))))
  (chunk 37488 (chunk 18744 (chunk 9372 (chunk 4688 0xc02a9064ba6ab6ac09e994b035834035209a090d1b079579379671908de2daa308dc0538db868a1d97dbdd5fde505d429981dda8b9918350360340715e16c7356f91690a69cd82a285b01aed040d41b61a60d01aa0d8a1235e21e1de44a9018c190d39b057957542d9e3197c9c08251fc26c96092ddc99a81f4abcac0934ab81e90a90781d81b819c1950bba3c3bc73c43c795203faea9a736090485b3c632fa3f84d925bb93ac95799999a15709f9ac09889b95589a0971a132c99201cbc8335129bc5a0f01a01b2924d25141e5bb0366a50340ebc8f104e01f45484b069c69ed8216c1e6f18cbe8f08fe136412496eb2cd430a66a4a04a4d88eaa6d0618964e5c62ccf0ea86d26d6208a921ea20e2001f81781e21f01441dcb8310315dd1e1de20b68b751dd1f8b803e826c29082492c379dc9d64abc624614a20ccccd0cd4ab9b10634a284fcd604c44dc60dd55e3521559860c809a0970c0b971a11b49b5b2caed99208387e12c01c87c33532f12692712812892921520f1b4252add84381b04186684601601a06300c86403f840aab8473662368bb8bcb00bb2dc2dd0d12df2e00c40ec2e30de0a2108184ac4ae4b0ee8f0ef104de4e09009021f4548f143524d81d2182f04b4d3db0426c1fc2d43cdd65a94064614cd40adb11d54c312cd2c9cb8dacda4390a344117b57783ac4003f041c3a03143483e03802883b03b98e43c45d43d5e252d1814235c824af30c30b6c41850aee6f0c6746286da96630ad8821ab1dd0421dcc9b9e0cb8cd00cec84484c850858a48a2cb2107cea5e149a49248a453bb81b09f8
          0x2794a03c9490329d083e95c9ab131011042804502923a10792b906535607d1660060660c6506546580c60c80cecbe4944a0f4c34958820838851e6c1fda20645884a61ba0f88fbc751b38faca743fc3e5c646919aca88a707247287307347383ec6115fc3e1c5c5d5be5bf5bdc3b16c5965e843c1e941d4b11e901b98222222882880877057a31032a70ff0f92a42a30fb0f80ee10510644f3f307907e065225527e27e60f60fc0ca183c8ce4d30d38d40d443d03ec3fc3e440c4183c43e03b8787b16a96b033a2996c07eb4409808096c94c0829908771e107a078879079a07201838bcf97321109983709709b3d020603c96383f03283aa544744813913a088aa8ac85887027427225c2662688a87ea0e80e4cee0de3c1b4b0d07907de49e1c18c1901d0b1091c93494c81482c844b40b4de6d9dcb30645e69274b2c510ba8bac750048568bb8bbc534691e7523928ba8b38e48e58e60e68e71e3a0ca0ea0e222222b712a0a98aadaa814709907b3ce07e88288085205e05a86906287a0510760772c187889e87907989595a3a5a8c9e90350358343068f6905140e306a50906806c10bace5cafc4ac4e44e85a0bca412eaa39a4944a059859e42c5383483083a8de2c16928c1ec2e92c93017816a18a1be1a41da144886449589c89d018c1901b4b0d07c4f8ba4928940b412741d0b1081482c8444b4b307519dcb2c6919ac04872472c7307347396c5c019b1061075055071e654a0d20ca0da0b20bbcaac10760650a99420a50b90678608b70b20b00aa8af0b606f0be8670ae0b4bcbb2fbcc2bf8620628630baa)
        (chunk 4688 0x80f18c4eb625a0b583221d82ead44df22a661eaaa29618adee1a4f7cabc2aa28ae9a25671829e1ba2a28d68d21b01a81a698ec4ec1a5836435434c30608610318323443d60e8184909bd887b96b21386d13d18c18cbde1231a31b2d02d366b0f006e0dd7731042944b61003b03ac10714b15516c1530ee65e7ba3791707bb6f95550c56800d26780d355a55855e0d413e12d14574d7b738814f07615167746960dd2d105ac84e6366f40dc7600fc0ca2d80ea2d28802e43c1eca6d36d374b5909c5481f84fc524d604c44dc1b853c5184d04b81944ac1d51091005b85c85a4d0c20c28318323d60e50e8104184909bd894e3dc0d2874e565129d29e34575515515e28530e2b32106ed13f14915314b0b615214678c14f5ac1757b70d12e05550de7b60c10c22d642737a37906e07e07b06507543d44244016e17279460b5cb6a2b42ce2561418c190be8728740820c242d83019656c4859e302f43b19456b02888405d43103156b555459dbe5cd5ed10f50843301d41b9ed41941f8a6cefcef0594588571503c83da249de0b20b10ae072c80b67477ae7354220ca43d06e28f0757b306507907b4493bc16416215c280f80fc8ca77e2c22ca2b81ca90cf1a3dc64cecc60330328309eb85363b78a728c2840676883e23ef29d68f29c7a71846f1140e05560de5540e415a0832431818ad1771778ba9790b3b510c88a98abba68b07d2af2b02ae07a0760702ab0652aa06f072186ac9ce5005721ea7421e2200f52243d83e0ac50a43f01b8a44c69388a34e281d93981e81f419481641403d283a9620373d4077082883a
          0xe53cf3c912c0ad0ad833bd81393e61627414e2ea2ed1672f02f16887ac1cb2b624a25013e2e91451911751d112d6a21a466b7b728120b20c20d20e21062d62e0d14e47b10ec0de68a7cb3b015e7b60c24c016528915c1626019851e18c19419215e1de79e4818c19019dec09589c89d0b41795755a21eb072cad8928941f24a10b1048e88d23359059061069071083dcbd8b6227205b3c62d63138ba8c8be3be0be3068be434bad72da8a99878b38a5ba6bd68aa8ac1d821286a83734aa2303abdf03d94d83283f302b132f3303496e70636887ac7b92800d10d26784f517d15539f2d338c6d76250de55e55c3880b60dd19114513e0767af12b7bf67714f07c15106546907a0d438a0d30da5a1bc1be5a06acb5ec56500accac657229a2ce27c25ad4425661e29628c2927209cc7421d01c81d61c06de1de49e7818c191f1419dec17957543b072cad88588247459459ac82c839f056c5e099643e84fdf01ea8e0318323c3bc93cf3b79682f2aea833bd816616790b104bd60e595b0160198e8b28b359059061069071083e0bd8bdc96037ab623e109f2722af05b0a2bc62d63138ba8c8be23e1af0c40c55ad5551676f90c0c6d10f5816c5a0f62d0ad04182184f7a6360f20f676089a6f22d82e42e02d254348b818ad8b8b4d4a0314291bdc489682b168169907908174aac2a5a8f2b501e166167824ac496006905207681601980db7a9813d13e13f78779279e76f0635d848b61c3450677b02d02d32092161d429c7ac1cb2cc2cf65118402c03320b20e2106f14e92c055c0f30d27ab6f54e58ef62cb20c60c85))
      (chunk 9372 (chunk 4688 0xdc39038214f10590610710807683f96420f9402b4ab584189689f3510959878a58a30a40a49729d4bf03ee87d07ea34233bef3d284704387c04087e0461d0a60f72d643742741f2800f008b0870837df08108f2bc3923a51041070ee261fa20083e86e72610611611e10224b1109d0a4b203f43d9e943878274a2fa2f07984504707884087a8441c70c1cc32965120e0839e3a03a23a63a842256c60afb4250449c181d265051bb81fc4b40b40ddf35dd1e19f5dae9a94b2d2712680cc0d00485144f8b3c0e1c95c00b0cf353183280fc330309f65f603b03b591592590d8646445d459c5384ad838cbe695b20a016b5d1658093929e6a8806a94eb8e94e0c21072a49303803972e0a42c372d7ae122b42b6fa6ee8f24f9af0cfa05e05e266c66efa453e422fa8fac3a23a8faaa261a405ac20d74659ac9589c91cc9496556389288240cc691a9472db8c70e88ea395208a89b77016b5d080ec7a26ac63462d01266b7251d1502142ca51051250e2c42bc2b81c728741f4419640ad0ad975176a398b397817889f1748a29048c88ba896b2890990b242a43358af32f905205a86285e069051076bd1300b5d0169db8af39ab9a21e81801715d9e01de8b28b10ae3020b20d20f2107877cd77415a15b59558e62e62d2ea2f02f103302c6a50de0ec13e2e919107f7ce12d53b5565480d56c80b50c50bc0a40a27cf16528828928716215e15c5ad3059083ed2a1b810686c84ca0011610e12010234a40b2107ca4c20da64579cd5cd108422c21c204241400594a24570588983183202b168169af2aea82490b138104bc3b
          0xfbdf3492c0cdfc08586919ac82c830834838841899fcd6798ad8b907c6440f059c56816420dfc5fc9a956bc155a755904b59644fd384e1818417815d8024b332d12d2a6d26e09e9ac09889bb2c89a0970d0642d22d40492ce2d10560332cd03c6a5160fed325c6518aceacaad22aa50a61c28a27c25a2a6296256e9a29e71c2a21108be8bc11411c102692492457f5224b8c0b0b2c18c1fc15412042006c065dbc7acc356335b1e90b0c8afd366081751760de0df2f14726285857ed2e320920f1cd0e20e30e436c6ac63363a01201b02c7257cd3cd1d165121121221421641f4915fb6045fc03607f04805503b0190340380397e95efd86d66d81d651a1c01d01cc320b5606f06fb47978b140c8b48319b1d17180d8843e6bf590a3358e78e88e98ea20e95b3b3b20b0c30b041b8681982a824352a132b0df7ea02c2cb1d12e303901b66b21121641f4915fb6045fc03607f04805503b03401930502d8850a30a50f153393343a03ac3802baa34826522f9928720c18bc9462679ce9cf0c48c28c80c68c08bb921671685941752f21917e75fa21666b1d11d47db7231c1be5c4c861a44e2e54183b03b5dd1f35e4837cb7cb89ab1f5df8884484885085907d245229f949a45bf1aff01b03f89689f0a70a2bf235281981a32031e81c01c8ba8c8992192bc4b7c94c941278a65a66a6627507d08388007e08207987c077078078a2f87a8b5a68bbb0b88ba0b4b02cd63b63764016719117512b10bfec00d7405611f6d9ac3b1e88b098b56d988d6c9698b7cb891d16f96f0bbc5346445d4b448240cda9459df8594472)
        (chunk 4688 0x41d70e083204265006526541bc1bed1eea8fdcffeff5000d203a23965c08eb00848d399aca35ff9664824ad1679fcd8918b80cd9440f064456882c83083484107d0a600816420c17421c4b5a8a00c54cc3da4452c555d34ea4e40a94230ae600420439823c380e4c3ad83f90692cf016165ad781e00dbe680cb4e82bb2c83089f9c41056256456307f0550636a50e1085706826a46a65c60585961109765306880c25587680362960b4ccc0bc2aa50af9a0ae2a60320fead2ad6ace25a27c28ae9a25672029e1182a21028ce11ca83a0a45fe83803ac29b59b63fd075946870074076ac2e06c15916387fb1912112132167fd5f86ba01b6ee6335011677d36f92805605a5c669c914916bf0bfcbf276e25a27c29c28a2b62d8256dd2ff87be05c0600628807b62e42e02d2710d50cc5b85c85a42907b35b790e8b5d15b016a0a080e20e30e40de0df68f7547ee2d633d36c7f92e034e6c17f70c17732cd5910c521472020f1d16f22b66ba41402d3c5961bc1bed1eea8fdc5ac52067a6d80245c069cd82feeff018252654aee6e4a18a5bc42868a79a5383a2308feae40cd639639a066c4ce0281c7d6f38a1e32210a0be0b6e88e0ebcb80b8cd39b05fdcb58a40cf4db0314420850a00304a4ca94838f29bc80b5f35ae8b2c049c94f34745fd5c819ac72c0cd679c04fbdb8d43cfac0f0189a9416c17c15d61959961701719a736096b1b60e88e5862884060b563fa966b1c3900c890990b2fc3fb1e5016b5d00db77319a7f8b3be9b7ca13366e76f97d3085961a45c08ea4f06d0fe81ca30db006cb791f4824940959
          0x628eb6b0c209694e36abaa8a1d102c2cb04966666b01201b2d259f7255d52f28122091912a44f128020e6511c91ca1cb1cd1ce3af4be15314b8140a46d651d6d512d48cbe090092e0ce02e32f6483b026af00aa1986362aa2b4184e8e16aa5c25ae9a68ae9453830864a1ceec615cc42024b3592b13905f9a736096912912505b4082ea868904c088d20e5b80a630660613a39704804966665f0b680d59f20b20d20e21009b78c2f23097515595a019113f14912d15a66e6706721450bd15330f12b0c10c215214b43714f7ad04b15515837844205404f04a5ccd64ac4e4090092ccccbef1901a18a5bc8ec4a4c4ab46b4049413617841232301c2b414453a6625382aa50a61c3082a629701e34841c420ea2ab2e9a25aa472472872df34125c05c6507481482cc18154354d380fe019c7489a3b7689fb2c840d22e00c52dc2de0b52db0bc0a40a2141bc1bed1efdcffeff4d21018ffc2ce2d0dd2596c56bf402442ce4acd6a203a35601437837da3dfb9ffdfea02c434810713f982180bff40492b1041281251658198094043f839282490b2bc8e68d20e78e88ea20ec0515b28839194e94e0c23989f60cb1588cd0c98d00d0a17a1e1f702582782a0253019c19e68f7fa6904323ed04b05404a04f05143f3ea0e90e70e02259c59efde5c00aa0903a23a63a8fb6c7ce463223437837da3dfb9ffdfe9a411d4b8dff8d388244200b0b2dfc201806c85a01df35944751860155dbc064d8e48e58e686fb47bfd40034820e8761719a736086abe582c833884383b8a9407f2562722745e460724a2502161d41a41c91cb)))
    (chunk 18744 (chunk 9372 (chunk 4684 0x25deaf85f45f60ac42c3a8fac28291b05b1dbc4bb0bbd21524d2b5b2c61175c858750838a70824a74a7994472472c735074f78f895dc16417c18812415df590c06965c0a8e8c0d80db358e5be6c1140f14e9a2baac07174aec104b2890590690710820fa1481b01f82c82ec1202a9692d1bb783f868c0f81981a2cbacb01c85d862263b60363af2758209259c5a301a27e292d9806659a078d44a5703e2a661e1480ac0ae2960c20c428c70f04616ce9a2562aa29a760b521986361a2e8e18490569f4cb516a16b9300310344309a085406c0f335c10840c829c33581d1842876516f115528530e20b20d20e21015314b41f42939403605905d0b681c78c2ce2d162703303c19181f0560572d406106282015a7d35ae5a84c00d10c40c268260df2e9a5a271019acf018cd00200b0b2c06df35f5c065be41fd5804896b76974a4524c94e90b0ea40eb2890590820faae01b40e1020820929c27e4744764774781843a60ec2e30d10c40bb6f10b61080a2265385960aa5a45a6308036ede0febaa0c6de2d4a412cbe068ca213607241c64c50073099412e12a6a0347440b0b2c2fc3220559ac9589c8ca0ca804806c94a0688125104107392be68d22630e48e50e68e706137320ec0b05e97901f82c833841c098c8c0c0aac0cb7c896b7689e97494eb87b8894e0c2398b909e71a706638c85105aa9b82aba53a6302cb2b741401201b03772566c8184bf1536f914b74d34529c18474471f71e2b334e8177195370a20b536fa6d9cfaea0a0be0ae0c41cb2c154b48b4c06ddbdf5c1fc18dd35a9534c0d00e4705237881
          0x3979066a25325842a41e4805db02101e0bc0c501c0a20246784ac5859706c1e0036f106d46d295c6d61f4ee667c20ed8e1f906816c1f101af18cbcbbe8f08fe9524b041249655acd40c255868649a0bcccc83cf240b20aea09589c89d07443c20d43165c1812512800d96f97123a06296e16f06941910485a96d85e335c198520512d341a024948bf314682b2d5abead509e8e6b2c8d210590720fa1482c82e82b830a702711ac3a589a301000fc2921042943401070fa0ee0f814210ee65c25c6f108eacd6412b6eb3cb4cf0407809241cf06ca20ac39aafa508448508583c107d0a60c4164176035dcd3c5999e1c15415d240185cb93d1d54a876b0202abf3024333301a78b9707d3aaa7908007e14907c08214a077083940ec2e310882f80d21121421641f4854865f54877f05ee0360a40b572e0bc0340c57550a20396784ca363a2597056cd603704af9a2eb05c5e2b34b3e07809304ccbf05b04e48cbcd145f4a71b5c61030ba8bb01616585fc160666b1cd2f147259a59359f5b362a01b20903c0330490d10c47cd65120b20d20e41f42905908305d08782801907f53b0b50a20bd0c10c243731b08b69908128309017d37b4c16d7184602cedcecd65970544ac4e45d85de4a4b36036092ccc494bae078f9ab40aee41304cf1839a16c3489ae41c7059c5a1b9dba43200b0b2e0a4433592b13917617900d9292cdaca2da9252ebbe681e019868904c1332fc138e68d210590690720fa1482c84182e843c1400c83fa9daa405a85e05106306634c9e40b60483fe040845b00560575a706178c3870b60e42058)
        (chunk 4684 0x46c0fe2d81022d70ee0f7109f89f49f220c2061fe1f25481dc5461f01f6307444320dcb32110120b452ca10c155ab0421dce0cde198d884c85085806dbb86449fcea52298d61144fc5244b453452ddd45191357a5c8888383f2cc2cd01e5da5d441e41f41d24b20924d25320b2111c91a4221b85245266329643a219106e5221b21844ac4e44e859a1981aa1a64944a0ba818c41308241d084e8e16a90c42c348de4396d7482805a90291b1dbc4744b30b352152b4610614120b40b440ec858a70a1c18c1559aca74d15d54554a14c39f5963564dbb454c52c56859c5d5d3521099401948e8b35c19c20052360b63b658b65f6825902b380e3a70c67c67e68059859ad82ee60905a05a2ba90760c60aa412d74f2205b07c828426396cd6ca2b2441641a188e2618218486e6f805c06006288c6ec1869c8389fcc22034cf8cfc0ac0b4820b882d9b0505072d944844858b217a02f20f46457b5ff43160b8288f28f40355a550d91180b80c11b9705b01698416435631c0688513e5c1e1e49e50cd0cb0c98ce0cf2192201e5818017171a01a143043d3cc03002e0e036ddc67c67e594596bb216cd8207659c59eba8496f180aa5a45a6090412b160fe0c7070ff6d5842242442642c852a02a16042fa631030453add2038539074308302b20e5cb98bd8c0344311a0830930d31131530865867868466864c88c8c0685b2f82f337c85e0bac17318a619e28688610513a3be58671e52840680130c7950a338c60bc8bb9c78836a3694ae36b7910fa77333e1076c70fc6ee0b60f835478c65e2ab4b134229d75532480e72e
          0x14816b0aad7405605b0acbd0be6e5cd98178bdb05c18a7941441aad2a60645d54838cac0b58e0e9a108345a09f2cf260f0f2866865864c6706790ccf2c0b80c4f18328339eb8da44243a42a4340686285e05205a9712fa8513f839733c01a3aaa6501c930486665f64f180d7730c1d81da1ec5aa5ad09c5be2105b01fa5965b82025b20365b620b09e1481dc55acbc9530a241d0a442842cc080aafcc090cccc069e2e5c548eaa69e9e61e61ea1e2ad9ac3b16991d0124825f999441587355f45909c280232932a0ec2cb1d11cb2df2e247401b66b2de0d220984f62662a62b62e5b65a66513544df19117516715a14d0492100f37e669d0f10561440f55ab38e4e313d35813113712b13412e600c25565586866840bcccc530fcc0b40ae2cb30b343d8b54b583b03b5e88120b421345968aed2ea16c07e96f88403196a2be82aad312590488096c96e2de03f8e6bf310788296d92880d87704d85242632f109b358d2184baca5892b99994ebaab1cb1909fb768ba8b3b55b027f3082df2e22b401b6ee4bb6ac59162f6316336343ae14b66b19117516715a15321121221421641f48a48b5fe01e12d13e14512b84b3a874d1551573b715935d46202202601c5e54e69eddc9f41e62aa1e229e1e82a27868be0440460383c3c21187460dc3b03b5e8a0d0b30b88ad0dac120b45678ad5ab01559ad8e98ed8ddf9884484a124d10990a10b0ba8b38c880db7720fa14a5e245245aff31a4239d700f0108a589689f0a28ad0aa8a980e3a68958121d08a79d28a8883972c24013814015163a359d1a3407f08207b8773046a))
      (chunk 9372 (chunk 4688 0xd833e14c34482c83483ca4ddcd89c72907ca521946440d820c41d978e60c9a19c0e45c8b980d1cd61a45a45b85c1094f1021c236199392392692987b16a96b434078530d12e081d0b60c066a2d80c18626512d90bd83366b86320b2101050a286441f65e0c403605959262a17581181c81e2d155355c74d03c14513e38681f12b05e05714f06015145f6041641a41e4201810c464c5ca84686683eb24c550660722902a210e08e11606c07e1062eb01a06828c29e08b0cc07b02303d03f0380acab8b5027c2b4256a459dba56b4f21fc8240204386518e0670613d7051917558332806c63353a66c70b665e78c36e62766b1c41c4fe610ca24101484484884c850854858cad21522922e1282904b44f843c33cb54b5a18445c30444c645d56160bc8e9806dbb98c58c2164344311a091b9708786796a96b242a43245245af308b86088985205a89689f05e42c00db7742cc06af82f90adc30051062af63664171e286506742fa40d16956310d51755076f96e91021e5ab0bc0cb58b2107d21521922922c06dbb9cb845c30444c0782902d44b44fa165799eb82f13d42885f03161697b1b3216d094084070092176170e906006405dc62c635198a20e88e800a809d80c38c4a32a321d0014013871862e64604613a60242e70281833a418a0271903a0177185181222fe5c85ca8be8405ce30c31c3142ee285e45e917c5f408cea807008840843b98851841651659709d4886b5632131fb1eb1e0a4a5d31a8b38ba8c88ad0a58a68958a31941f85785405977378705549072e7554f40612ac05705e1f01a83e90a90c06c
          0x5081602d62f25669b070e71a708f9a83e9d698eccc0c21100bc06c07e0b21060860720ae07a068d4b0f303f0f42de8662d21162e810272211e905c9188e345a42382205c4204e3c230543c1d31c6a0f8c1844041840845846216a19a159d00c50c30c70c28bb8c09408e08f4622bc2bd3911803a43a218919018d1771a148d82d8ed96103d8b5614ccb21d42d8b6218872c8188310a9079e30b660cd9441740fc16419cb6d1fc41426c92d979dc92a5eb0ab4184aacd0c15cd09998a61e4810c06c0f4b2a0e0b381fcb497923926929c3787b16a96b42999606296e16f23b16c060c310e596d90496cc3a1586383309b66a1a410580d68266b72020b21086467858a8725916295b503341f01b81e1751670598730550562d155c2d45a85a96a213e07f15a14d30f12b14b14614815845f87106060ee903e0812012599956568dd444b59644fc4c0f4383e6b52bba050550572d105e7ad3850c1a25be19e5ad0a665816c18048e49a4a70da5c61830dc3e18872de30cc0cc44202f51e04fc525bb603a194288824a3c3119a86919ac82c8348416499c1659674b2107cec00cc0f016419c20c189a21a65a94159ba815d6a0528175eb509456180aa8af0b614298707b06796a96b42999605b0601239269298689700a9c361414b2d80c18621cb78c2d90bd8338634781058650a220986428f0c466a1a466b20b20d21086a5b459229d29e3451756ed80e3c413f14967059759d08d03303c86b74d81f15a0565a8602ce2d0dd2c4c59083e5deb5a2ea790322106fe4120102d3210e84484a8462dc2e4f285ca40cf4b743)
        (chunk 4684 0x6776828ddc3220c60582ea75e2aa2bc2d806ee762a699ab2093e3810288310d2b334e7a28808881117190550561cd2ce2d18632cd1cf1d11d31d449960e49a61d61f62012d88513e14514e1682f110873e15b64e2c319105912b73f82e5458310e08d39e8a200bedc6415415a204750b38b455e95ed9460cdf70b286445d472472872c73997e216128049c215f1531c9459c4b52fa21052ccc0cd8f58555f4c16a21852054451853c4ad8229a2902e03002b850c52dc2de0b52db0bc0a40a2100ab1031065a2de42b28300b302703061cdf2296a6ef5a16a25aa98a7818a178144585c8b99150156204181bae20a04ceec170c8815c16c70aa8af142987168b9abca0a98a5a9bba685a896aa629e06285e051120a46f10550564931841852d11d429c28765129d75516c1c91cb1cd1ce3e257b52852406217515b6f96eb6ea1691723f0fefb6036de4fb85970841c83a0be6bebbc3bba1599a73d143f087db31733c71986366b7dc0c20cc87d1c91ca1cb1cd1ce84a7f22c941457e02d0371916ba0192cb0330340125717e859303803972514d1752c345f4d24be81614813f74c14b14612b600fe0c85a45a8c0e09259c5a20ac3a859459a078f070c6cd6fb803639239439639a39cdc6dcf05cdcd02c5e4322fecdeeaa818a8885209404130782411049fa09959960e8c250e5c2987b16ac3116c431c1996cc3bc06b2f882c3b43e538642b34d838738d3844ad4a74eb3a74c766606108805e25627266b25005a6ed80e03905724a5885902e901b5d87cd7602091a420b20c21041f87b03608345e45f03408e08a6a
          0xdf20587e0967c1048823230592e08bac164d8209305ba609f04188a82fb7041541598818799385a0645be60b8fe1d0016e6084411d382e49047460b92c10128259705fee097dc10a482927047520c19c18968990492ce2d11d184a0332ca2cd03c6518530cf2d501201b1c91cb7007cd40e0ca0ce0850c90c670e6a58818656957180d505b509295cafb912c39e3a809292efb701a1dac36e5d12ee8032c5623351300c4dd43385cc3263405d00902067868464c282c82da0c9fc0cc0cb372070558951912f259f66b1d31d47db64c0480ec61280d1ce5d11f1280c1545d60b967d9ac73c74074474c751f6cad993524c12222a246248d80291858f80f08eecfb0fa1b75ec8d883d0a0c3fc3e4a885e45f43ee24c3e012cb19e943c03c514e2403ccd6584453a29f616b96a87f87b8783d282782502a1f81f90818830771118a18c43a42e3e304f04b05404a1231c31e8728587ca09e0960a80942507906616dbbc5e8d685f0382a969169c4703f831bedb8d328b35bee06896f8e48e50e58e68e742507620a28cabb867816b770b3b5d40b165c32809380212b48209111459859e4f711afb87c0e483a8dd2df2c3e347461299460cd9ae14cb54b5872472872c734738304f395dc355f2c59da55a0a058b1599a73d1444c4598bc464733c71904804988a80d8850c20cc2d327b6121d465166b7dc1c91ca1cb1cd1ce59f84a4bd3bb3af57a57754c1752d56ff14b15515319116712d6d565f57815a74d3d604c7457484196021106669cf451125c639e3a03a23a43a63a8e330fa09009311456c822c98c42598c9a4f)))))⟩

def graph2 := build lookup 1997 (Bridge.pairBad 4 dom extra bodyF)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok2 : Unsat (Bridge.pairBad 4 dom extra bodyF) :=
  certify script2 graph2 (by decide +kernel) (by decide +kernel)

def script3 : Script := ⟨12,9,2911,0xccc66468f4e8a7493a69d473e0c987a632750fa881cdee70738a7586d6a1d510a755d00e42720b90dc8122f9175c7d2628b22b295f0afa46c6eab76d13289a45a24c89cc4e727513ac9d84c2487a43482e41620a92f11d290925ca4551c890580da44d6b6b5e5af94c5bc25306f014bca0252e6e491f91828c34643fd1fe73de46a12466b33579ac11e48f08bd21f91dc9528d9467228d1770329f24fbaac75622ba95b8ae856d2b995c9b9a5712b637d9be8df58d246963451a38d0c6817fec005dba4a16e9620211908a32718e8c646297c0bb85b2462e31318d8c7c6423231929c2bb79daaec054eaa795c8b37567aa21512edb76e3b35d9d12878baaf9e30ae555fabf161ab035732a85544a84542bb4dda911788b446de711378984465da2f02565ab31e00f015433baddd512c892c4ad5d4a9f53fc455d911118884451d92f447a2ab0ddeeef877abbe5deca8154e2a6e23f122763d26692d495b00526a91f490a49dcdee5d736a44dcbee55729c2ce16ae67732b98e162931730,
  (chunk 12644 (chunk 6324 0xb0241204659e4205a24bb5664bc4be22c96c92a9aa9549eb72d284a10feafa2becb82f6aa43f95feaf641c3e2aaadc2a4c22021c29adcab22425066a6d060f50b44ae0b3ca04b392879c18e58351f055760d78c1ac6abe90a43fabda9ab083b3b710fc0fb3d441841a41b0a9a9f2279e83357c76288483157a7607a86c763273232a260a02c1406827ab0502a0d7841b04b03a95afd581263582af601000e01324626121025d1f5eb5e95e602602001d1a86a0d0dc1a1c83641069c60da341a038364a04558b66c04205620566e05425820217a32d3ad7ad32a7202021c2e02f2aa6aaa02ea92a999e9825af9911b0591ea84a11bc1238824750484609c54138e8271f069fe09b241a8682c430588a0b11c160a836a767633a41d6636b22c95275e625025c0c93ca0843aa1e63040cd32352d38f65d56a17a33f6d22323e75535515556d56d76136d809224094484128154e8c18c203a9604b122b0aa9da9e1f61f51065163b6375755725e557668c68f6d009669230d20128158fc130a8261704c3209afc1b2b825e706c320cff41b0d83325069ee0cd4c19aa8335706d681844a2d56d50148592a4ebcc1447543cc1802f6cb8456d9845c5f2a705ec6704b8bda1411ed20b1ec19f096b105a360b4741ad883515051520a2ac17ce8288d069ea0b3dc17e582fcd05f9e0d82d81d8154ad7e0b28eac3a57a1060cd8975b1c1f5b2411410c0d0f60bd8cf8be16865830cd061a20d6ac1ad68315d06d420c1fc1ac88888861d54a049d19f1ec10341046de08ddc11bc8350306a52bfabfc3cc5d84a85e02f4448444559cc1ad9834eb06b92085f410c38218906baa4562bc1d61d74c57c85849338326906d0e0cc7c1a858324306a220da441b458368906c860d71c153f82a81055060954412a9825550647a0acb41b47825dd06cb20c5841a7682a51069f2094141a7d8318f063220c64c1ad7836a306a120d4641a8d8225f069fa0d56c1aae8228d0452a08a641aaf8356106ac60d714100382009040700380740402545c101a835a70405e0d6dc10018207c0740801608054100b8201906b9608014100d8350506a020d3cc1a78834ef069d2080041
    0xbe641b4f82ebb05e4a0d4941b838221903820d02d58b72221703771f0255690756bd6baf9a09b02209902b67503456bfec94162b16e401484304181841ac19442ee3c1a81441a415c190180985ed7fd9282c02202908608340b026821885dc788282602882102bd9ddadc1ec0abe697803835cd6ad71c17a21420a184b20d624103502f03402e0330b6830406e0db0410148368106e26e36bfedbc07006e309555a25ad60d61d74dae5c4d9705ed60457dc555f57659349055ea225c656e222dabcc324000a240dc1d514c39ea54da0e20ea247b8351d06b9c3e241eb16d283e5064f51062a6ee2ee0e42004ea40784404385385304aa4b89ac50f91020f81010f6f57097116536516c37021ea944a2b06cdadeae12e1ec02e16b02b9ed5c40c072b6840406c2f40a80b00b54094013f92d93b13b4d9e7565563a80d52d60d74d9b5bd15bd8c580560573dab9cc80e56d1409b180d96a9dbdc3595015016a8016c27f16ba5b55c27622b0b836710548e0a5bc14bc8297b06adaad6c76c6cb5aadcb5cb62aaaaacee8ee46015881573dabd9b00a5b000d81505edc0880db0d928eac8128ae9b4db5cb36b7a02b102b4bae7b57014b60b8301b02ab2e0bd101b25920b6198690fb823402152601c0c22262244021ea702a82b03d6359755ad60d74dbd0941e856057385edbe5c015bd8f58e58c0809409cc88216a9b1d5555596b1db9dd1dc9dc16b9faa6aa5b4bb57ac1ac3ae8ae9b4db5c920014ac05273d3986583b7eb7fa9400ea9701058cafb335275f4b1811152e10f31415553a15a2ad5edec052a7e62ac22a62df6be244962c5d4a80700857cd7b2c5ac5073cfacaac9102ae7b57ac1ac3ae9101014ac0aa5527920b7b583986989b0658a912af600e010332ad04e64ee0edcd8c25a4d61d745ae5bcd9e14055a16a5b996915b9671408eab3affb25b29b49ae8b2201ca912b7b0eaa7b3c28075b01b246721a38281021a022cea5eb74b78b756ebad273873a7394165b05c4a0b8b4171882dd906a0e0d43c1aac8359004b6ed4cb6ef4cd4ce05204826b320d66c1acf835a106af00900a00a4255d013d5d812042d3a622d2a64026aba027ab)
  (chunk 6324 0x2c856e2e625c5022e55be3ce5ce33e5d2486660d63d645d80b9c095d9d59d7fd928cf4050b20975da3e68b90bb8bb528088110558f76110e3dd65376354f66376556d56b7523271c5f6bfab2a646d9e79a794444341f568d974f54e3cf4cc8888748356958e0dc07021f03ec9d02417af9b75888b7575375343e43de93e2fd75c3e16ad75b75f11552b03c2f56ca7414ad9c1b41452741a6d483d9a08501988701b85b3e111b3311203a03b0d62564d015569754f9b74d01022aceac9116a66c0eb1dafd93a049e86cb82f5f36e905906704bae96e9ee9acf6eaaa981000facc9d71e82cc4465e5c108475e641184781212c1c41b13b3dab404eab6ab504cba9aa704004703e0460421d54d7506856745e468067f67668c08468e08c08e34ca0ca415a75af35f043b3d05c55305d552090888369906045936a99824233a41aca038b0318718311703703b18603318203a115b331d53807358e2c806e07622e30694c06694a07494366622a33a30425c4acfe0d7559add081754e58ad89d4ed4f592a93db12c6dd15d1c8bac7d1590032a9603009590062b2206010672a6ec0ae76afebaaa64591232a9ac5c83cf4dd6dc844b8adea8ea90e645a4a05224b65116e7cd8dbaee78eedd0cb72ae2adc782ae6cc067c76ae82d89d1a464ef560efd59d949de8ee852da16aab4064165b63b765c3b433e187560d93d53d4dd5fd755ce597d9494058ad8a589db110848b93413593512a9caa767ab9bb296b5aa4b18b626b791991818dcb06c9ac96c8ea9aa6aafebaad89114a008409a09ad22a46122645c8923414b08372573554d5855d4a4edd4b1acf4b1cd6ad6d31ac20d6ec1b91b92b99ab4aa6a9c0bd645124123b31b93679609b9664420ced62762367f72354d074c12f9b7315cd72972f72a3acfacfd9100cd9140d00d83d8157f08b56281b05e88a88901a088819d9a0c63f835e50594ab159459399342d8a562d7759901ddaf81d01fd99affd70303aff2cc0e5bf82b81057060accc15ce8358b725726f42eb96636a5042f410455380de0a40da0a20d242ceaceeb86e4abbc109d7010de5de62c3d0ec1150e9104f5083c1c178482f0b06b520
    0xb070379d047d20d65c11f382da4942daa95152d79b77f1ead608cfc120e835951137a687d7a8da4942daa9549532aa7a0b3d41aa6835de7a88740eb860d83c4425044324e8583e8362106afa0de8de924cddf24e45af68366622222807a07416be60d5041bd0b33bad11103a11303c0f5ef06a760d5ed7724cddf2cc1ea583de78c0a4d8b20bf8970bd8e43f8362906a960d89c144583625042f60d88c1acabb7ae04305fe4376010f53960d60377b7960a55940a379979b79d79379023017a22b42ceecc6f0810aca01242f44804644d9d55ebd08263d0027bae59458c05e8930918cab5aca34c9c7b27bc89e6991ba89e52f234a1978161361160377b6356300a42c80a225d79378f79430c31265178a5e556b78d6545acc419ecec148108144126db6f0a79aad45d995e459e81f55b55a8209a29941a197919f8c9c7b5ab559910609de0639e2b309e41441d57c0ce0a42c80a225d78265178a5e510b56b78956965578d6db1053d107d6605ace8d28130d341402d5d5e15e1d9d05e82659502808ab59e7052067b2a051b6db3a34a04c34d050196ad06aeaf0ace848c13049c1403d98db4d9d82104b28aa9aa8b3b189b2e0bdaaa18619fb311f3119042b6ab6c2164954d54b53553961361160d77b65c17b55355153377d55441b67633f77e3f43ef6623e62320856d56d8707e6ceec92a947dc2f6cc44641084801245d9959e88a81f08c02086b33bb6bbcb09b0803aaa660964d65003d64f03c1b67d06c72c4ec3abb6ed9941c85935bad825d46eeecbead88409d89e49e893ad419c7ab4b24bb5755aed991b189d9399bba3633c93cb3cc754b302359d04f4a0d6fc1ab89dd9db0758169d6bc41f77376f5695fd6502c825c2e42eb66010e33e1703c61783cd52cbecbaad5f36baed3ad7aafaedc84202021e0319209b02e2ee02f2a72aa603aaaadba02d929932a92a7c9cc9d0f58a589d4ed75d9a2cc553325550019af8304d50af9b2232381b81c926bfabebb5bb6b2fb2eab6aebb4eb5eb3421008703326c0b82700bb67a6beb16b142725980395f00375f338c0706b7a093dc164e812bb50bd7cdbadba60f5695fd6484175943d15da))⟩

def graph3 := build lookup 1997 (Bridge.missing 4 dom extra bodyF singles pairs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem ok3 : Unsat (Bridge.missing 4 dom extra bodyF singles pairs) :=
  certify script3 graph3 (by decide +kernel) (by decide +kernel)

theorem result : Chamber C20 := by
  apply Bridge.chamber C20 (fun _a _q _r => 1) 4 dom extra bodyF singles pairs
    bounds20 _ _ ok0 ok1 ok2 ok3
  · intro v hv
    unfold C20 at hv
    simp only [dom, Form.holds, Term.eval]
    omega
  · intro v
    simp only [extra, Term.eval]

end Family20

end Finch

theorem OMA.solution : type_of% @OMA.S_mo_470827.main := by
  exact Finch.solve
    Finch.Family0.result Finch.Family1.result Finch.Family2.result
    Finch.Family3.result Finch.Family4.result Finch.Family5.result
    Finch.Family6.result Finch.Family7.result Finch.Family8.result
    Finch.Family9.result Finch.Family10.result Finch.Family11.result
    Finch.Family12.result Finch.Family13.result Finch.Family14.result
    Finch.Family15.result Finch.Family16.result Finch.Family17.result
    Finch.Family18.result Finch.Family19.result Finch.Family20.result

