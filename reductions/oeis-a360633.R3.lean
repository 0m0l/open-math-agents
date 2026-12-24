import OMAStatements.S_oeis_a360633

-- Reduction oeis-a360633.R3 of A360633: Square array A(n, k), n, k > 0, read by antidiagonals upwards; A(n, k) = A360613(2*n-1) * A360613(2*k).
-- Credit: @Valdemar1703

/-!
# A single finite algorithm for Sigrist's product table

Start both sets at {1}. Process x = 2, 3, ... in numerical order.
If x is already a product, skip it. Otherwise prefer the side with
fewer labels, left in a tie. Give x to that side unless x*d = a*b
with a already there and b,d on the other side, both at most x/2.
Only in this exceptional case give x to the other side.

The two open bounds compare the number of labels below z on one
side with the number below 2*z on the other. The strict comparison
in H1 accounts for the tie rule. Each instance concerns just one
finite run, with no validity, extension or coverage assumptions.

* The unconditional certificate theorem shows that the algorithm
  through any cutoff comes from a pair of sets with unique products
  covering all positive integers. A label v on a side either acts
  by multiplication on that side or has a witness left by an earlier
  transfer. If two multipliers share a divisor, cancelling their gcd
  leaves two labels on their side, by uniqueness of the opposite
  factors. This proves that transfers preserve the short witnesses.
* In main suppose a product m is missed. Use the certificate up to
  2*m. When the next greedy term is x, every smaller compatible
  label of its side is in place. The rank bounds then force every
  opposite label z ≤ m with 2*z ≤ x to be in place as well. If x
  reached 2*m this would supply both factors of m. Below that cutoff
  it rules out mixed products and forces the exact same label choice
  as in the numerical construction. An infinite sequence of distinct
  labels on one side below 2*m is impossible.

This uses the active generators of @diptobiswas, the extension idea
and prefix lemmas of @pankovpv (#156351), and the frozen witnesses
of @damred (#297520). See also @minimumnz (#159740), @ddanila on
primes, and @wzwzwz9394 on count comparisons. Unlike the tests in
#324962 for arbitrary finite pairs obeying a prime policy, these
bounds concern only the specified recursion, including at composites.
-/

namespace OMA.R_oeis_a360633_R3
open OMA.S_oeis_a360633

def H1 : Prop :=
  let Block (x : ℕ) (S T : Finset ℕ) : Prop :=
    ∃ a ∈ S, ∃ b ∈ T, ∃ d ∈ T, 2*b ≤ x ∧ 2*d ≤ x ∧ x*d=a*b
  let tick (x : ℕ) (S T : Finset ℕ) : Finset ℕ × Finset ℕ :=
    if ∃ u ∈ S, ∃ v ∈ T, x=u*v then (S,T)
    else if Block x S T then (S,insert x T) else (insert x S,T)
  let step (P : Finset ℕ × Finset ℕ) (x : ℕ) : Finset ℕ × Finset ℕ :=
    if P.1.card ≤ P.2.card then tick x P.1 P.2 else (tick x P.2 P.1).swap
  let sweep (n : ℕ) : Finset ℕ × Finset ℕ :=
    (List.range' 2 (n-2)).foldl step ({1},{1})
  ∀ z : ℕ, 2≤z → (sweep z).2.card < (sweep (2*z)).1.card

def H2 : Prop :=
  let Block (x : ℕ) (S T : Finset ℕ) : Prop :=
    ∃ a ∈ S, ∃ b ∈ T, ∃ d ∈ T, 2*b ≤ x ∧ 2*d ≤ x ∧ x*d=a*b
  let tick (x : ℕ) (S T : Finset ℕ) : Finset ℕ × Finset ℕ :=
    if ∃ u ∈ S, ∃ v ∈ T, x=u*v then (S,T)
    else if Block x S T then (S,insert x T) else (insert x S,T)
  let step (P : Finset ℕ × Finset ℕ) (x : ℕ) : Finset ℕ × Finset ℕ :=
    if P.1.card ≤ P.2.card then tick x P.1 P.2 else (tick x P.2 P.1).swap
  let sweep (n : ℕ) : Finset ℕ × Finset ℕ :=
    (List.range' 2 (n-2)).foldl step ({1},{1})
  ∀ z : ℕ, 2≤z → (sweep z).1.card ≤ (sweep (2*z)).2.card

open scoped Classical

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 7000 in
theorem certificate :
  let Direct (U V : Set ℕ) : Prop :=
    1 ∈ U ∧ 1 ∈ V ∧ (∀ u ∈ U, 0 < u) ∧ (∀ v ∈ V, 0 < v) ∧
    (∀ m : ℕ, 0 < m → ∃ u ∈ U, ∃ v ∈ V, m = u*v) ∧
    ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ d ∈ V, a*b = c*d → a=c ∧ b=d
  let below (U : Set ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).filter (· ∈ U)
  let Block (x : ℕ) (S T : Finset ℕ) : Prop :=
    ∃ a ∈ S, ∃ b ∈ T, ∃ d ∈ T, 2*b ≤ x ∧ 2*d ≤ x ∧ x*d=a*b
  let Follows (U V : Set ℕ) (n : ℕ) : Prop :=
    ∀ x : ℕ, 2 ≤ x → x < n →
      ((below U x).card ≤ (below V x).card → x ∈ V → Block x (below U x) (below V x)) ∧
      ((below V x).card < (below U x).card → x ∈ U → Block x (below V x) (below U x))
  let tick (x : ℕ) (S T : Finset ℕ) : Finset ℕ × Finset ℕ :=
    if ∃ u ∈ S, ∃ v ∈ T, x=u*v then (S,T)
    else if Block x S T then (S,insert x T) else (insert x S,T)
  let step (P : Finset ℕ × Finset ℕ) (x : ℕ) : Finset ℕ × Finset ℕ :=
    if P.1.card ≤ P.2.card then tick x P.1 P.2 else (tick x P.2 P.1).swap
  let sweep (n : ℕ) : Finset ℕ × Finset ℕ :=
    (List.range' 2 (n-2)).foldl step ({1},{1})
  ∀ n : ℕ, 2≤n → ∃ U V : Set ℕ, Direct U V ∧ Follows U V n ∧
      ∀ x : ℕ, 2≤x → x≤n → sweep x = (below U x,below V x) := by
  intro Direct below Block Follows tick step sweep
  /- A multiplier or a witness g*e on the opposite side below the cutoff. -/
  let Ready (U V : Set ℕ) (n : ℕ) : Prop :=
    ∀ v ∈ U, (∀ a ∈ U, v*a ∈ U) ∨
      ∃ g w e : ℕ, 2 ≤ g ∧ w ∈ U ∧ e ∈ U ∧ v = g*w ∧ g*e ∈ V ∧ g*e < n
  have rev {U V : Set ℕ} (h : Direct U V) : Direct V U := by
    obtain ⟨hl,hr,A,B,tot,inj⟩ := h
    refine ⟨hr,hl,B,A,?_,?_⟩
    · intro m pos
      obtain ⟨u,hu,v,hv,eq⟩ := tot m pos
      exact ⟨v,hv,u,hu,eq.trans (mul_comm _ _)⟩
    · intro a ha b hb c hc d hd eq
      exact (inj _ hb _ ha _ hd _ hc
        ((mul_comm _ _).trans (eq.trans (mul_comm _ _)))).symm

  have only_one {U V : Set ℕ} {x : ℕ} (h : Direct U V) (hu : x ∈ U) (hv : x ∈ V) : x=1 :=
    (h.2.2.2.2.2 _ hu _ h.2.1 _ h.1 _ hv (by simp)).1

  have strip {U V : Set ℕ} {x y : ℕ} (h : Direct U V) (push : ∀ a ∈ U, x*a ∈ U)
      (hv : x*y ∈ U) : y ∈ U := by
    obtain ⟨a,ha,b,hb,e⟩ :=
      h.2.2.2.2.1 y (Nat.pos_of_mul_pos_left (h.2.2.1 _ hv))
    have u := h.2.2.2.2.2 _ (push a ha) _ hb _ hv _ h.2.1 (by rw [mul_one,e,mul_assoc])
    simpa [e,u.2] using ha

  /- Two multipliers of the same side have their coprime quotients on that
  side. Compare the opposite factors of (x/g)*b and (b/g)*x. -/
  have cancel {U V : Set ℕ} {x b : ℕ} (h : Direct U V) (px : ∀ a ∈ U, x*a ∈ U)
      (pb : ∀ a ∈ U, b*a ∈ U) (hx : 0 < x) (hb : 0 < b) (bad : ¬x.Coprime b) :
      ∃ g w e : ℕ, 2 ≤ g ∧ w ∈ U ∧ e ∈ U ∧ b=g*w ∧ x=g*e := by
    obtain ⟨e,w,co,X,Y⟩ := Nat.exists_coprime x b
    let g := Nat.gcd x b
    have lg : 2 ≤ g := by
      have gp : 0<g := Nat.gcd_pos_of_pos_left b hx
      have ne : g ≠ 1 := bad
      omega
    have xe : x = g*e := X.trans (mul_comm _ _)
    have bw : b = g*w := Y.trans (mul_comm _ _)
    have ep : 0<e := Nat.pos_of_mul_pos_left (xe ▸ hx : 0<g*e)
    have wp : 0<w := Nat.pos_of_mul_pos_left (bw ▸ hb : 0<g*w)
    obtain ⟨a,ha,c,hc,f⟩ := h.2.2.2.2.1 w wp
    obtain ⟨d,hd,j,hj,k⟩ := h.2.2.2.2.1 e ep
    have eq : x*a*c=b*d*j := by rw [mul_assoc,mul_assoc,← f,← k,xe,bw]; ring
    have cj := (h.2.2.2.2.2 _ (px _ ha) _ hc _ (pb _ hd) _ hj eq).2
    subst j
    have cd1 : c ∣ 1 := co.gcd_eq_one ▸ Nat.dvd_gcd ⟨d,k.trans (mul_comm _ _)⟩
      ⟨a,f.trans (mul_comm _ _)⟩
    have ce := Nat.eq_one_of_dvd_one cd1
    rw [ce,mul_one] at f k
    exact ⟨g,w,e,lg,f.symm ▸ ha,k.symm ▸ hd,bw,xe⟩

  /- Transfer a multiplier x from V to U. -/
  let grow (U : Set ℕ) (x : ℕ) : Set ℕ := {v | ∃ u ∈ U, ∃ i : ℕ, v=u*x^i}
  let trim (V : Set ℕ) (x : ℕ) : Set ℕ := {v | v ∈ V ∧ ¬x ∣ v}

  have into_grow {U : Set ℕ} {a x : ℕ} (hu : a ∈ U) : a ∈ grow U x := ⟨a,hu,0,by simp⟩

  have into_trim {U : Set ℕ} {a x : ℕ} (hu : a ∈ U) (hp : 0<a) (lt : a<x) : a ∈ trim U x :=
    ⟨hu,fun d => lt.not_ge (Nat.le_of_dvd hp d)⟩

  have pow_closed {U : Set ℕ} {x a : ℕ} (push : ∀ a ∈ U, x*a ∈ U) (hv : a ∈ U) (i : ℕ) :
      x^i*a ∈ U := by
    induction i with
    | zero => simpa
    | succ k ih => rw [pow_succ', mul_assoc]; exact push _ ih

  have ray_eq {x a b : ℕ} {i j : ℕ} (xp : 0<x) (na : ¬ x ∣ a) (nb : ¬ x ∣ b)
      (e : x^i*a = x^j*b) : i=j ∧ a=b := by
    have cmp {r s u v : ℕ} (nu : ¬x ∣ u) (f : x^r*u = x^s*v) : s ≤ r := by
      by_contra! h
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ s by omega)
      apply nu
      refine ⟨x^k*v,Nat.eq_of_mul_eq_mul_left (pow_pos xp r) ?_⟩
      rw [f,hk,pow_add,pow_succ]; ring
    have ij := (cmp nb e.symm).antisymm (cmp na e)
    exact ⟨ij,Nat.eq_of_mul_eq_mul_left (pow_pos xp j) (ij ▸ e)⟩

  have ray {U V : Set ℕ} {x y : ℕ} (h : Direct U V) (push : ∀ a ∈ U, x*a ∈ U) (hx : 2 ≤ x)
      (hv : y ∈ U) : ∃ i : ℕ, ∃ b ∈ trim U x, y = x^i*b := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      by_cases v : x ∣ y
      · obtain ⟨z,rfl⟩ := v
        have zp := Nat.pos_of_mul_pos_left (h.2.2.1 _ hv)
        have lt : z < x*z := by simpa using Nat.mul_lt_mul_of_pos_right (show 1<x by omega) zp
        obtain ⟨k,r,hr,eq⟩ := ih z lt (strip h push hv)
        exact ⟨k+1,r,hr,by rw [pow_succ',eq,mul_assoc]⟩
      · exact ⟨0,y,⟨hv,v⟩,by simp⟩

  have move {U V : Set ℕ} {x : ℕ} (h : Direct U V) (push : ∀ b ∈ V, x*b ∈ V) (hx : 2 ≤ x) :
      Direct (grow U x) (trim V x) := by
    have xp : 0<x := by omega
    refine ⟨into_grow h.1,into_trim h.2.1 (by decide) hx,?_,fun v k => h.2.2.2.1 v k.1,?_,?_⟩
    · rintro _ ⟨a,ha,i,rfl⟩
      exact Nat.mul_pos (h.2.2.1 a ha) (pow_pos xp i)
    · intro m hm
      obtain ⟨u,hu,v,hv,rfl⟩ := h.2.2.2.2.1 m hm
      obtain ⟨i,b,hb,rfl⟩ := ray (rev h) push hx hv
      exact ⟨u*x^i,⟨u,hu,i,rfl⟩,b,hb,(mul_assoc _ _ _).symm⟩
    · rintro _ ⟨a,ha,i,rfl⟩ b hb _ ⟨c,hc,j,rfl⟩ d hd eq
      rw [mul_assoc,mul_assoc] at eq
      have e := h.2.2.2.2.2 _ ha _ (pow_closed push hb.1 i) _ hc _ (pow_closed push hd.1 j) eq
      have r := ray_eq xp hb.2 hd.2 e.2
      exact ⟨by rw [e.1,r.1],r.2⟩

  have more {U V : Set ℕ} {x : ℕ} (r : Ready U V x) : Ready U V (x+1) := by
    intro v hv
    rcases r _ hv with live|⟨g,w,e,lg,hw,he,f,t,l⟩
    · exact Or.inl live
    · exact Or.inr ⟨g,w,e,lg,hw,he,f,t,by omega⟩

  have after_grow {U V : Set ℕ} {x : ℕ} (r : Ready U V x) (h : Direct U V) :
      Ready (grow U x) (trim V x) (x+1) := by
    rintro _ ⟨u,hu,i,rfl⟩
    rcases r _ hu with live|⟨g,w,e,lg,hw,he,rfl,t,l⟩
    · left
      rintro _ ⟨a,ha,j,rfl⟩
      exact ⟨u*a,live _ ha,i+j,by rw [pow_add]; ring⟩
    · exact Or.inr ⟨g,w*x^i,e,lg,⟨w,hw,i,rfl⟩,into_grow he,mul_assoc _ _ _,
        into_trim t (h.2.2.2.1 _ t) l,by omega⟩

  have two_mul_le {g w : ℕ} (ge : 2 ≤ g) : 2*w ≤ g*w :=
    Nat.mul_le_mul_right w ge

  /- A remaining multiplier v sharing a factor with x gets a new witness x. -/
  have after_trim {U V : Set ℕ} {x : ℕ} (r : Ready V U x) (h : Direct U V) (push : ∀ b ∈ V, x*b ∈ V) (hx : 2≤x) :
      Ready (trim V x) (grow U x) (x+1) := by
    intro v hv
    have small {g w : ℕ} (f : v=g*w) (hw : w∈V) : w ∈ trim V x :=
      ⟨hw,fun d => hv.2 (f.symm ▸ dvd_mul_of_dvd_right d g)⟩
    rcases r _ hv.1 with live|⟨g,w,e,lg,hw,he,f,t,l⟩
    · by_cases cop : x.Coprime v
      · exact Or.inl (fun _ a => ⟨live _ a.1,fun d => a.2 (cop.dvd_of_dvd_mul_left d)⟩)
      obtain ⟨g,w,e,lg,hw,he,f,s⟩ := cancel (rev h) push live (by omega) (h.2.2.2.1 _ hv.1) cop
      have le : 2*e ≤ g*e := two_mul_le lg
      have ins : x ∈ grow U x := ⟨1,h.1,1,by simp⟩
      exact Or.inr ⟨g,w,e,lg,small f hw,into_trim he (h.2.2.2.1 _ he) (by omega),
        f,by rwa [← s],by omega⟩
    · have le : 2*e ≤ g*e := two_mul_le lg
      exact Or.inr ⟨g,w,e,lg,small f hw,into_trim he (h.2.2.2.1 _ he) (by omega),
        f,into_grow t,by omega⟩

  have mem_below {U : Set ℕ} {a n : ℕ} : a ∈ below U n ↔ a<n ∧ a∈U := by simp [below]

  have grow_below {U V : Set ℕ} {x : ℕ} (h : Direct U V) (y : ℕ) (le : y ≤ x) :
      below (grow U x) y = below U y := by
    ext a
    rw [mem_below,mem_below]
    refine ⟨?_,fun z => ⟨z.1,into_grow z.2⟩⟩
    rintro ⟨lt,u,hu,i,rfl⟩
    cases i with
    | zero => exact ⟨lt,by simpa⟩
    | succ i =>
      have xp : x ∣ u*x^(i+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      have pos := Nat.mul_pos (h.2.2.1 _ hu) (pow_pos (show 0<x by omega) (i+1))
      have := Nat.le_of_dvd pos xp
      omega

  have trim_below {U V : Set ℕ} {x : ℕ} (h : Direct U V) (y : ℕ) (le : y ≤ x) :
      below (trim U x) y = below U y := by
    ext a
    rw [mem_below,mem_below]
    exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,into_trim z.2 (h.2.2.1 _ z.2) (z.1.trans_le le)⟩⟩

  /- The exception to assigning x to the preferred side is a collision
  using two opposite factors at most x/2. -/

  /- Here U is the preferred side. -/
  have choose {U V : Set ℕ} {x : ℕ} (h : Direct U V) (r : Ready U V x) (q : Ready V U x) (hx : 2≤x) :
      ∃ S T : Set ℕ, Direct S T ∧ Ready S T (x+1) ∧ Ready T S (x+1) ∧
        (∀ y ≤ x, below S y = below U y ∧ below T y = below V y) ∧
        (x ∈ T → Block x (below S x) (below T x)) := by
    by_cases live : ∀ b ∈ V, x*b ∈ V
    · refine ⟨grow U x,trim V x,move h live hx,after_grow r h,after_trim q h live hx,
        fun y le => ⟨grow_below h y le,trim_below (rev h) y le⟩,?_⟩
      exact fun k => (k.2 dvd_rfl).elim
    refine ⟨U,V,h,(more r),(more q),fun _ _ => ⟨rfl,rfl⟩,?_⟩
    intro v
    obtain ⟨g,w,e,lg,hw,he,f,t,l⟩ := (q x v).resolve_left live
    have lw : 2*w ≤ x := f.symm ▸ two_mul_le lg
    have le : 2*e ≤ g*e := two_mul_le lg
    exact ⟨g*e,mem_below.mpr ⟨l,t⟩,w,mem_below.mpr ⟨by omega,hw⟩,e,
      mem_below.mpr ⟨by omega,he⟩,lw,by omega,by rw [f]; ring⟩

  have restrict {U V : Set ℕ} {x : ℕ} {S T : Set ℕ} (f : Follows U V x)
      (keep : ∀ y ≤ x, below S y = below U y ∧ below T y = below V y) :
      Follows S T x := by
    intro y pos lt
    obtain ⟨a,b⟩ := keep y lt.le
    rw [a,b]
    have sub {A B : Set ℕ} (e : below A (y+1)=below B (y+1)) (h : y∈A) : y∈B :=
      (mem_below.mp (e ▸ (mem_below.mpr ⟨by omega,h⟩ : y ∈ below A (y+1)))).2
    obtain ⟨a',b'⟩ := keep (y+1) lt
    exact ⟨fun le h => (f y pos lt).1 le (sub b' h),fun le h => (f y pos lt).2 le (sub a' h)⟩

  /- Future transfers preserve every earlier decision. -/
  have finite_extension (n : ℕ) (hn : 2 ≤ n) :
      ∃ U V : Set ℕ, Direct U V ∧ Ready U V n ∧ Ready V U n ∧ Follows U V n := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨{1}, Set.Ioi 0,?_,?_,?_,fun x h l => by omega⟩
      · refine ⟨rfl,Nat.zero_lt_one,?_,fun _ h => h,?_,?_⟩
        · rintro a (rfl : a=1)
          decide
        · exact fun m hm => ⟨1,rfl,m,hm,by simp⟩
        · rintro a (rfl : a=1) b _ c (rfl : c=1) d _ e
          exact ⟨rfl,by simpa using e⟩
      · rintro u (rfl : u=1)
        exact Or.inl (fun _ h => by simpa)
      · exact fun _ h => Or.inl (fun _ g => Nat.mul_pos h g)
    | succ x hx ih =>
      obtain ⟨U,V,h,r,q,f⟩ := ih
      rcases le_or_gt (below U x).card (below V x).card with pick|pick
      · obtain ⟨S,T,d,s,t,k,z⟩ := choose h r q hx
        refine ⟨S,T,d,s,t,?_⟩
        intro y p l
        rcases (show y ≤ x by omega).eq_or_lt with rfl|lt
        · have := k y le_rfl
          exact ⟨fun _ => z,fun h => by rw [this.1,this.2] at h; omega⟩
        · exact (restrict f k) y p lt
      · obtain ⟨T,S,d,t,s,k,z⟩ := choose (rev h) q r hx
        refine ⟨S,T,(rev d),s,t,?_⟩
        intro y p l
        rcases (show y ≤ x by omega).eq_or_lt with rfl|lt
        · have := k y le_rfl
          exact ⟨fun h => by rw [this.1,this.2] at h; omega,fun _ => z⟩
        · exact (restrict f (fun i l => (k i l).symm)) y p lt

  have below_succ_in {U : Set ℕ} {x : ℕ} (ha : x∈U) : below U (x+1) = insert x (below U x) := by
    ext a
    simp only [mem_below,Finset.mem_insert]
    by_cases e : a=x
    · subst a; simp [ha]
    · simp [e,show a<x+1 ↔ a<x by omega]

  have below_succ_out {U : Set ℕ} {x : ℕ} (ha : x∉U) : below U (x+1) = below U x := by
    ext a
    simp only [mem_below]
    by_cases e : a=x
    · subst a; simp [ha]
    · rw [show a<x+1 ↔ a<x by omega]

  /- Coverage and uniqueness make the local witness criterion deterministic. -/
  have tick_spec {U V : Set ℕ} {x : ℕ} (h : Direct U V) (hx : 2≤x)
      (f : x∈V → Block x (below U x) (below V x)) :
      tick x (below U x) (below V x) = (below U (x+1),below V (x+1)) := by
    unfold tick
    split
    · rename_i grid
      obtain ⟨a,ha,b,hb,e⟩ := grid
      obtain ⟨la,hu⟩ := mem_below.mp ha
      obtain ⟨lb,hv⟩ := mem_below.mp hb
      have outU : x∉U := fun k => la.ne
        (h.2.2.2.2.2 _ hu _ hv _ k _ h.2.1 (by rw [mul_one,e])).1
      have outV : x∉V := fun k => lb.ne
        (h.2.2.2.2.2 _ hu _ hv _ h.1 _ k (by rw [one_mul,e])).2
      rw [below_succ_out outU,below_succ_out outV]
    · rename_i fresh
      by_cases inU : x∈U
      · have outV : x∉V := fun k => (show x ≠ 1 by omega) (only_one h inU k)
        have free : ¬Block x (below U x) (below V x) := by
          rintro ⟨a,ha,b,hb,d,hd,_,_,e⟩
          exact (mem_below.mp ha).1.ne
            (h.2.2.2.2.2 _ (mem_below.mp ha).2 _ (mem_below.mp hb).2 _ inU _
              (mem_below.mp hd).2 e.symm).1
        rw [if_neg free,below_succ_in inU,below_succ_out outV]
      · have inV : x∈V := by
          obtain ⟨a,ha,b,hb,e⟩ := h.2.2.2.2.1 x (by omega)
          have la : a ≤ x := e.symm ▸ Nat.le_mul_of_pos_right _ (h.2.2.2.1 _ hb)
          have lb : b ≤ x := e.symm ▸ Nat.le_mul_of_pos_left _ (h.2.2.1 _ ha)
          rcases la.eq_or_lt with rfl|a'
          · exact (inU ha).elim
          rcases lb.eq_or_lt with rfl|b'
          · exact hb
          exact (fresh ⟨a,mem_below.mpr ⟨a',ha⟩,b,mem_below.mpr ⟨b',hb⟩,e⟩).elim
        rw [if_pos (f inV),below_succ_out inU,below_succ_in inV]

  have sweep_succ {x : ℕ} (hx : 2≤x) : sweep (x+1) = step (sweep x) x := by
    unfold sweep
    rw [show x+1-2 = x-2+1 by omega,List.range'_1_concat,List.foldl_append]
    simp [show 2+(x-2)=x by omega]

  have below_two {U : Set ℕ} (one : 1∈U) (pos : ∀u∈U,0<u) : below U 2 = {1} := by
    ext a
    rw [mem_below,Finset.mem_singleton]
    exact ⟨fun z => by have := pos a z.2; omega,by rintro rfl; exact ⟨by decide,one⟩⟩

  have sweep_at {U V : Set ℕ} {n x : ℕ} (h : Direct U V) (f : Follows U V n) (lo : 2≤x) (hi : x≤n) :
      sweep x = (below U x,below V x) := by
    induction x, lo using Nat.le_induction with
    | base =>
      rw [below_two h.1 h.2.2.1,below_two h.2.1 h.2.2.2.1]
      rfl
    | succ x hx ih =>
      rw [sweep_succ hx,ih (by omega)]
      unfold step
      simp only
      rcases le_or_gt (below U x).card (below V x).card with pick|pick
      · rw [if_pos pick]
        exact tick_spec h hx ((f x hx hi).1 pick)
      · rw [if_neg pick.not_ge,tick_spec (rev h) hx ((f x hx hi).2 pick)]
        rfl
  intro n hn
  obtain ⟨U,V,h,_,_,f⟩ := finite_extension n hn
  exact ⟨U,V,h,f,fun _ => sweep_at h f⟩

-- Credit: @pankovpv
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156351
-- Prefix calculus and the two exact collision tests, copied from R1.
lemma prefixList_length (n : ℕ) : (prefixList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

lemma getD_append_left (l : List ℕ) (x i : ℕ) (hi : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_last (l : List ℕ) (x : ℕ) :
    (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_prefixList_append_last (t x : ℕ) :
    (prefixList t ++ [x]).getD t 0 = x := by
  have h := getD_append_last (prefixList t) x
  rwa [prefixList_length] at h

lemma getD_prefixList_append_left (t x i : ℕ) (hi : i < t) :
    (prefixList t ++ [x]).getD i 0 = (prefixList t).getD i 0 :=
  getD_append_left (prefixList t) x i (by rw [prefixList_length]; exact hi)

lemma prefixList_getD_succ (n i : ℕ) (hi : i < n) :
    (prefixList (n + 1)).getD i 0 = (prefixList n).getD i 0 := by
  change (prefixList n ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}]).getD i 0 =
    (prefixList n).getD i 0
  exact getD_prefixList_append_left n _ i hi

lemma prefixList_getD_mono {n m i : ℕ} (hi : i < n) (hnm : n ≤ m) :
    (prefixList m).getD i 0 = (prefixList n).getD i 0 := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    rw [prefixList_getD_succ k i (lt_of_lt_of_le hi hnk), ih]

lemma a360613_succ_eq (t : ℕ) :
    a360613 (t + 1) = sInf {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])} := by
  change (prefixList t ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])}]).getD t 0 = _
  exact getD_prefixList_append_last t _

lemma prefixList_getD_eq_a360613 {t i : ℕ} (hi : i < t) :
    (prefixList t).getD i 0 = a360613 (i + 1) := by
  rw [prefixList_getD_mono (n := i + 1) (m := t) (by omega) (by omega)]
  unfold a360613
  simp

lemma getD_le_foldr_max (l : List ℕ) (i : ℕ) :
    l.getD i 0 ≤ l.foldr max 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp [List.foldr]
    | succ k =>
      simp only [List.getD_cons_succ, List.foldr_cons]
      exact le_trans (ih k) (le_max_right a (tl.foldr max 0))

lemma exists_good_append (l : List ℕ) (hl : good l) (hpos : ∀ k : ℕ, k < l.length → 0 < l.getD k 0) :
    ∃ m : ℕ, 0 < m ∧ good (l ++ [m]) := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (l.foldr max 0 + 1)
  have hndvd : ∀ k : ℕ, k < l.length → ¬ p ∣ l.getD k 0 := by
    intro k hk hdvd
    have h1 : 0 < l.getD k 0 := hpos k hk
    have h2 : l.getD k 0 < p := lt_of_le_of_lt (getD_le_foldr_max l k) (by omega)
    exact absurd (Nat.le_of_dvd h1 hdvd) (not_le_of_gt h2)
  have hnotmul : ∀ a b c : ℕ, a < l.length → b < l.length → c < l.length →
      p * l.getD a 0 ≠ l.getD b 0 * l.getD c 0 := by
    intro a b c _ hb hc heq
    have hdvd : p ∣ l.getD b 0 * l.getD c 0 := ⟨l.getD a 0, heq.symm⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hndvd b hb h1
    · exact hndvd c hc h2
  refine ⟨p, hp.pos, ?_⟩
  intro i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
  simp only [List.length_append, List.length_singleton] at hi hj hi' hj'
  by_cases hit : i = l.length
  · subst hit
    have hne_j : j < l.length := by omega
    by_cases hit' : i' = l.length
    · subst hit'
      have hne_j' : j' < l.length := by omega
      rw [getD_append_last, getD_append_left l p j hne_j,
        getD_append_left l p j' hne_j'] at heq
      have hjj' : l.getD j 0 = l.getD j' 0 := Nat.eq_of_mul_eq_mul_left hp.pos heq
      have h0lt : 0 < l.length := by omega
      have h0mul : l.getD 0 0 * l.getD j 0 = l.getD 0 0 * l.getD j' 0 := by rw [hjj']
      have hres := hl 0 j 0 j' h0lt hne_j h0lt hne_j' (by omega) hoj (by omega) hoj' h0mul
      exact ⟨rfl, hres.2⟩
    · have hi'lt : i' < l.length := by omega
      have hj'lt : j' < l.length := by omega
      rw [getD_append_last, getD_append_left l p j hne_j,
        getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
      exact False.elim (hnotmul j i' j' hne_j hi'lt hj'lt heq)
  · have hilt : i < l.length := by omega
    by_cases hjt : j = l.length
    · subst hjt
      by_cases hjt' : j' = l.length
      · subst hjt'
        have hi'lt : i' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_last,
          getD_append_left l p i' hi'lt] at heq
        have hii' : l.getD i 0 = l.getD i' 0 := Nat.eq_of_mul_eq_mul_right hp.pos heq
        by_cases hl1 : 1 < l.length
        · have h1mul : l.getD i 0 * l.getD 1 0 = l.getD i' 0 * l.getD 1 0 := by rw [hii']
          have hres := hl i 1 i' 1 hilt hl1 hi'lt hl1 hei (by omega) hei' (by omega) h1mul
          exact ⟨hres.1, rfl⟩
        · exact ⟨by omega, rfl⟩
      · have hj'lt : j' < l.length := by omega
        have hi'lt : i' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_last,
          getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
        rw [Nat.mul_comm] at heq
        exact False.elim (hnotmul i i' j' hilt hi'lt hj'lt heq)
    · have hjlt : j < l.length := by omega
      by_cases hit' : i' = l.length
      · subst hit'
        have hj'lt : j' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
          getD_append_last, getD_append_left l p j' hj'lt] at heq
        exact False.elim (hnotmul j' i j hj'lt hilt hjlt heq.symm)
      · have hi'lt : i' < l.length := by omega
        by_cases hjt' : j' = l.length
        · subst hjt'
          rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
            getD_append_left l p i' hi'lt, getD_append_last] at heq
          rw [Nat.mul_comm (l.getD i' 0) p] at heq
          exact False.elim (hnotmul i' i j hi'lt hilt hjlt heq.symm)
        · have hj'lt : j' < l.length := by omega
          rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
            getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
          exact hl i j i' j' hilt hjlt hi'lt hj'lt hei hoj hei' hoj' heq

lemma prefixList_good_and_pos (n : ℕ) :
    good (prefixList n) ∧ ∀ k : ℕ, k < n → 0 < (prefixList n).getD k 0 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j i' j' hi; simp [prefixList] at hi
    · intro k hk; omega
  | succ n ih =>
    obtain ⟨hgood, hpos⟩ := ih
    have hne : {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}.Nonempty :=
      exists_good_append (prefixList n) hgood (by simpa [prefixList_length] using hpos)
    have hmem : sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])} ∈
        {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])} := Nat.sInf_mem hne
    refine ⟨hmem.2, ?_⟩
    intro k hk
    by_cases hkn : k < n
    · rw [prefixList_getD_succ n k hkn]
      exact hpos k hkn
    · have hkeq : k = n := by omega
      rw [hkeq]
      change 0 < (prefixList n ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}]).getD n 0
      rw [getD_prefixList_append_last]
      exact hmem.1

lemma prefixList_good (n : ℕ) : good (prefixList n) :=
  (prefixList_good_and_pos n).1

lemma prefixList_pos (n k : ℕ) (hk : k < n) : 0 < (prefixList n).getD k 0 :=
  (prefixList_good_and_pos n).2 k hk

lemma a360613_succ_mem (t : ℕ) :
    0 < a360613 (t + 1) ∧ good (prefixList t ++ [a360613 (t + 1)]) := by
  have hne : {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])}.Nonempty :=
    exists_good_append (prefixList t) (prefixList_good t)
      (by simpa [prefixList_length] using prefixList_pos t)
  rw [a360613_succ_eq]
  exact Nat.sInf_mem hne

lemma a360613_succ_le (t m : ℕ) (hm : 0 < m) (hg : good (prefixList t ++ [m])) :
    a360613 (t + 1) ≤ m := by
  rw [a360613_succ_eq]
  exact Nat.sInf_le ⟨hm, hg⟩

lemma prefixList_one : prefixList 1 = [1] := by
  have h1 : good (prefixList 0 ++ [1]) := by
    intro i j i' j' hi hj _ _ _ hoj
    simp [prefixList] at hj
    omega
  have hne : {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])}.Nonempty := ⟨1, Nat.zero_lt_one, h1⟩
  have hle : sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} ≤ 1 :=
    Nat.sInf_le ⟨Nat.zero_lt_one, h1⟩
  have hpos : 0 < sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} := (Nat.sInf_mem hne).1
  have heq : sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} = 1 := by omega
  change prefixList 0 ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])}] = [1]
  rw [heq]
  rfl

lemma prefixList_two : prefixList 2 = [1, 1] := by
  have h1 : good (prefixList 1 ++ [1]) := by
    rw [prefixList_one]
    intro i j i' j' hi hj hi' hj' hei hoj hei' hoj' _
    simp at hi hj hi' hj'
    omega
  have hne : {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])}.Nonempty := ⟨1, Nat.zero_lt_one, h1⟩
  have hle : sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} ≤ 1 :=
    Nat.sInf_le ⟨Nat.zero_lt_one, h1⟩
  have hpos : 0 < sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} := (Nat.sInf_mem hne).1
  have heq : sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} = 1 := by omega
  change prefixList 1 ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])}] = [1, 1]
  rw [heq, prefixList_one]
  rfl

lemma prefixList_getD_zero {t : ℕ} (ht : 2 ≤ t) : (prefixList t).getD 0 0 = 1 := by
  rw [prefixList_getD_mono (n := 2) (m := t) (by omega) ht, prefixList_two]
  rfl

lemma prefixList_getD_one {t : ℕ} (ht : 2 ≤ t) : (prefixList t).getD 1 0 = 1 := by
  rw [prefixList_getD_mono (n := 2) (m := t) (by omega) ht, prefixList_two]
  rfl

lemma good_append_even_iff {t m : ℕ} (ht : 2 ≤ t) (hte : t % 2 = 0) (hm : 0 < m) :
    good (prefixList t ++ [m]) ↔
      ∀ i j j' : ℕ, i < t → j < t → j' < t →
        i % 2 = 0 → j % 2 = 1 → j' % 2 = 1 →
        m * (prefixList t).getD j 0 ≠ (prefixList t).getD i 0 * (prefixList t).getD j' 0 := by
  constructor
  · intro hg i j j' hi hj hj' hei hoj hoj' heq
    have hlen : (prefixList t ++ [m]).length = t + 1 := by simp [prefixList_length]
    have hmul : (prefixList t ++ [m]).getD t 0 * (prefixList t ++ [m]).getD j 0 =
        (prefixList t ++ [m]).getD i 0 * (prefixList t ++ [m]).getD j' 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t m j hj,
        getD_prefixList_append_left t m i hi,
        getD_prefixList_append_left t m j' hj', heq]
    have hres := hg t j i j' (by omega) (by omega) (by omega) (by omega)
      hte hoj hei hoj' hmul
    omega
  · intro hno i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
    simp only [List.length_append, List.length_singleton, prefixList_length] at hi hj hi' hj'
    have hjlt : j < t := by omega
    have hj'lt : j' < t := by omega
    by_cases hit : i = t
    · by_cases hit' : i' = t
      · rw [hit, hit', getD_prefixList_append_last,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        have hjj' : (prefixList t).getD j 0 = (prefixList t).getD j' 0 :=
          Nat.eq_of_mul_eq_mul_left hm heq
        have hres := prefixList_good t 0 j 0 j'
          (by rw [prefixList_length]; omega) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; omega) (by rw [prefixList_length]; exact hj'lt)
          (by omega) hoj (by omega) hoj' (by rw [hjj'])
        exact ⟨by omega, hres.2⟩
      · have hi'lt : i' < t := by omega
        rw [hit, getD_prefixList_append_last,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i' j j' hi'lt hjlt hj'lt hei' hoj hoj' heq)
    · have hilt : i < t := by omega
      by_cases hit' : i' = t
      · rw [hit', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i j' j hilt hj'lt hjlt hei hoj' hoj heq.symm)
      · have hi'lt : i' < t := by omega
        rw [getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact prefixList_good t i j i' j'
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; exact hj'lt)
          hei hoj hei' hoj' heq

lemma good_append_odd_iff {t m : ℕ} (ht : 2 ≤ t) (hto : t % 2 = 1) (hm : 0 < m) :
    good (prefixList t ++ [m]) ↔
      ∀ i i' j : ℕ, i < t → i' < t → j < t →
        i % 2 = 0 → i' % 2 = 0 → j % 2 = 1 →
        (prefixList t).getD i 0 * m ≠ (prefixList t).getD i' 0 * (prefixList t).getD j 0 := by
  constructor
  · intro hg i i' j hi hi' hj hei hei' hoj heq
    have hlen : (prefixList t ++ [m]).length = t + 1 := by simp [prefixList_length]
    have hmul : (prefixList t ++ [m]).getD i 0 * (prefixList t ++ [m]).getD t 0 =
        (prefixList t ++ [m]).getD i' 0 * (prefixList t ++ [m]).getD j 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t m i hi,
        getD_prefixList_append_left t m i' hi',
        getD_prefixList_append_left t m j hj, heq]
    have hres := hg i t i' j (by omega) (by omega) (by omega) (by omega)
      hei hto hei' hoj hmul
    omega
  · intro hno i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
    simp only [List.length_append, List.length_singleton, prefixList_length] at hi hj hi' hj'
    have hilt : i < t := by omega
    have hi'lt : i' < t := by omega
    by_cases hjt : j = t
    · by_cases hjt' : j' = t
      · rw [hjt, hjt', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m i' hi'lt] at heq
        have hii' : (prefixList t).getD i 0 = (prefixList t).getD i' 0 :=
          Nat.eq_of_mul_eq_mul_right hm heq
        have hres := prefixList_good t i 1 i' 1
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; omega)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; omega)
          hei (by omega) hei' (by omega) (by rw [hii'])
        exact ⟨hres.1, by omega⟩
      · have hj'lt : j' < t := by omega
        rw [hjt, getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i i' j' hilt hi'lt hj'lt hei hei' hoj' heq)
    · have hjlt : j < t := by omega
      by_cases hjt' : j' = t
      · rw [hjt', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt] at heq
        exact False.elim (hno i' i j hi'lt hilt hjlt hei' hei hoj heq.symm)
      · have hj'lt : j' < t := by omega
        rw [getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact prefixList_good t i j i' j'
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; exact hj'lt)
          hei hoj hei' hoj' heq

open Finset
-- Credit: @Valdemar1703
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/324962
-- Chronological occupation and the two cardinality comparisons.
theorem val_pos (i : ℕ) : 0 < a360613 (i + 1) :=
  (a360613_succ_mem i).1

private theorem first_two (i : ℕ) (u : i < 2) : a360613 (i + 1) = 1 := by
  rw [← prefixList_getD_eq_a360613 u]
  interval_cases i
  · exact prefixList_getD_zero le_rfl
  · exact prefixList_getD_one le_rfl

private theorem val_inj {i j : ℕ} (same : i % 2 = j % 2)
    (e : a360613 (i + 1) = a360613 (j + 1)) : i = j := by
  let t := i + j + 2
  have a : i < t := by omega
  have b : j < t := by omega
  rw [← prefixList_getD_eq_a360613 a, ← prefixList_getD_eq_a360613 b] at e
  have h := prefixList_good t
  unfold good at h
  rw [prefixList_length] at h
  by_cases k : i % 2 = 0
  · exact (h i 1 j 1 a (by omega) b (by omega) k rfl (by omega) rfl (by rw [e])).1
  · exact (h 0 i 0 j (by omega) a (by omega) b rfl (by omega) rfl (by omega) (by rw [e])).2

private theorem count_idx (t d : ℕ) (hd : d < 2) :
    ((range t).filter fun j => j % 2 = d).card = (t + 1 - d) / 2 := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [range_add_one]
    by_cases c : t % 2 = d <;> simp [Finset.filter_insert, c, ih] <;> omega

private theorem count_low {i d : ℕ} (u : Finset ℕ) (hd : d < 2)
    (h : ∀ j < i, j % 2 = d → a360613 (j + 1) ∈ u) :
    (i + 1 - d) / 2 ≤ u.card := by
  rw [← count_idx i d hd]
  refine Finset.card_le_card_of_injOn (fun j => a360613 (j + 1)) ?_ ?_
  · intro j hj
    obtain ⟨b, e⟩ := mem_filter.mp hj
    exact h j (mem_range.mp b) e
  · intro j hj k hk e
    exact val_inj ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) e

private theorem count_high {i d : ℕ} (u : Finset ℕ) (hd : d < 2)
    (h : ∀ a ∈ u, ∃ j < i, j % 2 = d ∧ a360613 (j + 1) = a) :
    u.card ≤ (i + 1 - d) / 2 := by
  rw [← count_idx i d hd]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
    (f := fun j => a360613 (j + 1)))
  intro a ha
  obtain ⟨j, b, e, v⟩ := h a ha
  exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr b, e⟩, v⟩

/-- Each slot exhausts smaller compatible labels on its own axis. -/
theorem occupy {t : ℕ} (L : ℕ → Set ℕ)
    (hl : ∀ j < t, a360613 (j + 1) ∈ L (j % 2))
    (inj : ∀ a ∈ L 0, ∀ b ∈ L 1, ∀ c ∈ L 0, ∀ e ∈ L 1,
      a * b = c * e → a = c ∧ b = e)
    {i u : ℕ} (hi : i ≤ t) (hu : 0 < u)
    (mem : u ∈ L (i % 2)) (small : u < a360613 (i + 1)) :
    ∃ j < i, j % 2 = i % 2 ∧ a360613 (j + 1) = u := by
  have two : 2 ≤ i := by
    by_contra! h
    rw [first_two i h] at small
    omega
  have prev {j d : ℕ} (b : j < i) (e : j % 2 = d) : a360613 (j + 1) ∈ L d :=
    e ▸ hl j (b.trans_le hi)
  by_contra miss
  refine small.not_ge (a360613_succ_le i u hu ?_)
  by_cases even : i % 2 = 0
  · rw [even] at mem
    apply (good_append_even_iff two even hu).2
    intro x y z hx hy hz ex ey ez eq
    rw [prefixList_getD_eq_a360613 hx, prefixList_getD_eq_a360613 hy,
      prefixList_getD_eq_a360613 hz] at eq
    have e := inj _ mem _ (prev hy ey) _ (prev hx ex) _ (prev hz ez) eq
    exact miss ⟨x, hx, ex.trans even.symm, e.1.symm⟩
  · have odd : i % 2 = 1 := by omega
    rw [odd] at mem
    apply (good_append_odd_iff two odd hu).2
    intro x y z hx hy hz ex ey ez eq
    rw [prefixList_getD_eq_a360613 hx, prefixList_getD_eq_a360613 hy,
      prefixList_getD_eq_a360613 hz] at eq
    have e := inj _ (prev hx ex) _ mem _ (prev hy ey) _ (prev hz ez) eq
    exact miss ⟨z, hz, ez.trans odd.symm, e.2.symm⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360633.main := by
  let Direct (U V : Set ℕ) : Prop :=
    1 ∈ U ∧ 1 ∈ V ∧ (∀ u ∈ U, 0 < u) ∧ (∀ v ∈ V, 0 < v) ∧
    (∀ m : ℕ, 0 < m → ∃ u ∈ U, ∃ v ∈ V, m = u*v) ∧
    ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ d ∈ V, a*b = c*d → a=c ∧ b=d
  let below (U : Set ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).filter (· ∈ U)
  let Block (x : ℕ) (S T : Finset ℕ) : Prop :=
    ∃ a ∈ S, ∃ b ∈ T, ∃ d ∈ T, 2*b ≤ x ∧ 2*d ≤ x ∧ x*d=a*b
  let Follows (U V : Set ℕ) (n : ℕ) : Prop :=
    ∀ x : ℕ, 2 ≤ x → x < n →
      ((below U x).card ≤ (below V x).card → x ∈ V → Block x (below U x) (below V x)) ∧
      ((below V x).card < (below U x).card → x ∈ U → Block x (below V x) (below U x))
  let tick (x : ℕ) (S T : Finset ℕ) : Finset ℕ × Finset ℕ :=
    if ∃ u ∈ S, ∃ v ∈ T, x=u*v then (S,T)
    else if Block x S T then (S,insert x T) else (insert x S,T)
  let step (P : Finset ℕ × Finset ℕ) (x : ℕ) : Finset ℕ × Finset ℕ :=
    if P.1.card ≤ P.2.card then tick x P.1 P.2 else (tick x P.2 P.1).swap
  let sweep (n : ℕ) : Finset ℕ × Finset ℕ :=
    (List.range' 2 (n-2)).foldl step ({1},{1})
  intro left right
  change ∀ z : ℕ, 2≤z → (sweep z).2.card < (sweep (2*z)).1.card at left
  change ∀ z : ℕ, 2≤z → (sweep z).1.card ≤ (sweep (2*z)).2.card at right
  have rev {U V : Set ℕ} (h : Direct U V) : Direct V U := by
    obtain ⟨hl,hr,A,B,tot,inj⟩ := h
    refine ⟨hr,hl,B,A,?_,?_⟩
    · intro m pos
      obtain ⟨u,hu,v,hv,eq⟩ := tot m pos
      exact ⟨v,hv,u,hu,eq.trans (mul_comm _ _)⟩
    · intro a ha b hb c hc d hd eq
      exact (inj _ hb _ ha _ hd _ hc
        ((mul_comm _ _).trans (eq.trans (mul_comm _ _)))).symm

  have mem_below {U : Set ℕ} {a n : ℕ} : a ∈ below U n ↔ a<n ∧ a∈U := by simp [below]

  let Seen (t d a : ℕ) : Prop :=
    ∃ j < t, j%2 = d ∧ a360613 (j+1) = a

  have initial_one {t d : ℕ} (ht : 2≤t) (hd : d<2) : Seen t d 1 :=
    ⟨d,by omega,Nat.mod_eq_of_lt hd,first_two d hd⟩

  have grid_cell {t d a b : ℕ} (hd : d<2) (ha : Seen t d a) (hb : Seen t (1-d) b) :
      ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ A n k = a*b := by
    obtain ⟨i,_,ei,rfl⟩ := ha
    obtain ⟨j,_,ej,rfl⟩ := hb
    unfold A
    by_cases e : d=0
    · exact ⟨i/2+1,j/2+1,by omega,by omega,by
        rw [show 2*(i/2+1)-1=i+1 by omega, show 2*(j/2+1)=j+1 by omega]⟩
    · exact ⟨j/2+1,i/2+1,by omega,by omega,by
        rw [show 2*(j/2+1)-1=j+1 by omega, show 2*(i/2+1)=i+1 by omega,mul_comm]⟩

  have greedy_free {t d a b y : ℕ} (ht : 2≤t) (et : t%2=d) (ha : Seen t d a) (hb : Seen t (1-d) b)
      (hy : Seen t (1-d) y) : a360613 (t+1)*y ≠ a*b := by
    obtain ⟨i,hi,ei,rfl⟩ := ha
    obtain ⟨j,hj,ej,rfl⟩ := hb
    obtain ⟨k,hk,ek,rfl⟩ := hy
    intro eq
    have g := a360613_succ_mem t
    rw [← prefixList_getD_eq_a360613 hi,← prefixList_getD_eq_a360613 hj,
      ← prefixList_getD_eq_a360613 hk] at eq
    by_cases e : d=0
    · exact (good_append_even_iff ht (by omega) g.1).mp g.2 i k j hi hk hj
        (by omega) (by omega) (by omega) eq
    · exact (good_append_odd_iff ht (by omega) g.1).mp g.2 k j i hk hj hi
        (by omega) (by omega) (by omega) ((mul_comm _ _).trans (eq.trans (mul_comm _ _)))

  /- If z has yet to appear, all earlier labels of its side are smaller. -/
  have prior_count {L : ℕ → Set ℕ} {t d z : ℕ} (h : Direct (L 0) (L 1))
      (hl : ∀j<t, a360613 (j+1) ∈ L (j%2)) (hd : d<2)
      (hz : z ∈ L d) (zp : 0<z) (absent : ¬Seen t d z) :
      (t+1-d)/2 ≤ (below (L d) z).card := by
    apply count_low _ hd
    intro i hi ei
    refine mem_below.mpr ⟨?_,ei ▸ hl i hi⟩
    by_contra! big
    apply absent
    rcases big.eq_or_lt with e|lt
    · exact ⟨i,hi,ei,e.symm⟩
    obtain ⟨j,hj,ej,f⟩ := occupy L hl h.2.2.2.2.2 hi.le zp (ei.symm ▸ hz) lt
    exact ⟨j,hj.trans hi,ej.trans ei,f⟩

  /- The current parity is d and the other parity is 1-d. -/
  have place_label {L : ℕ → Set ℕ} {t d m : ℕ} (ht : 2≤t) (et : t%2=d) (h : Direct (L 0) (L 1))
      (p : Direct (L d) (L (1-d))) (hl : ∀j<t, a360613 (j+1) ∈ L (j%2))
      (rank : ∀ z : ℕ, 2≤z → z ≤ m →
        (below (L (1-d)) z).card + (1-d) ≤ (below (L d) (2*z)).card)
      (rule : ∀ x : ℕ, 2≤x → x<2*m →
        (below (L d) x).card + d ≤ (below (L (1-d)) x).card →
        x ∈ L (1-d) → Block x (below (L d) x) (below (L (1-d)) x))
      (mp : 0 < m) (absent : ¬∃ n k : ℕ, 0<n ∧ 0<k ∧ A n k = m) :
      a360613 (t+1) ∈ L d ∧ a360613 (t+1) < 2*m := by
    let x := a360613 (t+1)
    have xp : 0<x := val_pos t
    have hd : d<2 := by omega
    have hc : 1-d<2 := by omega
    have curr : ∀a∈L d, a<x → Seen t d a := by
      intro a ha lt
      obtain ⟨i,hi,ei,fi⟩ := occupy L hl h.2.2.2.2.2 le_rfl (p.2.2.1 _ ha)
        (et.symm ▸ ha) lt
      exact ⟨i,hi,ei.trans et,fi⟩
    have bound : ∀w≤x, (below (L d) w).card ≤ (t+1-d)/2 := by
      intro w le
      exact count_high _ hd (fun _ k => curr _ (mem_below.mp k).2 ((mem_below.mp k).1.trans_le le))
    /- The comparison at z forces both potential collision partners into the prefix. -/
    have opp : ∀z∈L (1-d), z ≤ m → 2*z≤x → Seen t (1-d) z := by
      intro z hz small le
      have zp := p.2.2.2.1 z hz
      by_contra miss
      have ge : 2≤z := by
        by_contra! l
        exact miss ((show 1=z by omega) ▸ initial_one ht hc)
      have low := prior_count h hl hc hz zp miss
      have high := bound (2*z) le
      have := rank z ge small
      omega
    have lt : x<2*m := by
      by_contra! big
      obtain ⟨a,ha,b,hb,e⟩ := p.2.2.2.2.1 m mp
      have la : a ≤ m := e.symm ▸ Nat.le_mul_of_pos_right _ (p.2.2.2.1 _ hb)
      have lb : b ≤ m := e.symm ▸ Nat.le_mul_of_pos_left _ (p.2.2.1 _ ha)
      exact absent (e.symm ▸ grid_cell hd (curr a ha (by omega)) (opp b hb lb (by omega)))
    refine ⟨?_,lt⟩
    change x ∈ L d
    by_contra out
    have ge : 2≤x := by
      by_contra! b
      exact out ((show 1=x by omega) ▸ p.1)
    have free : ∀a b y, Seen t d a → Seen t (1-d) b → Seen t (1-d) y → x*y ≠ a*b :=
      fun _ _ _ => greedy_free ht et
    have one := initial_one ht hc
    obtain ⟨a,ha,b,hb,e⟩ := p.2.2.2.2.1 x xp
    have ap := p.2.2.1 _ ha
    have bp := p.2.2.2.1 _ hb
    have la : a<x := lt_of_le_of_ne (e.symm ▸ Nat.le_mul_of_pos_right a bp) (fun u => out (u ▸ ha))
    have seenA := curr a ha la
    have ns : ¬Seen t (1-d) b := fun sb => free a b 1 seenA sb one (by rw [mul_one,e])
    /- A mixed product would be an existing cell. Only a pure opposite label remains. -/
    have ax : a=1 := by
      by_contra ne
      have le : 2*b ≤ x := e.symm ▸ Nat.mul_le_mul_right b (by omega : 2≤a)
      exact ns (opp b hb (by omega) le)
    rw [ax,one_mul] at e
    have low := prior_count h hl hc hb bp ns
    rw [← e] at low hb
    have high := bound x le_rfl
    obtain ⟨r,hr,s,hs,w,hw,l,k,f⟩ := rule x ge lt (by omega) hb
    exact free r s w (curr _ (mem_below.mp hr).2 (mem_below.mp hr).1)
      (opp _ (mem_below.mp hs).2 (by omega) l) (opp _ (mem_below.mp hw).2 (by omega) k) f
  intro m mp
  by_contra absent
  obtain ⟨U,V,h,f,eq⟩ := certificate (2*m) (by omega)
  change Direct U V at h
  change Follows U V (2*m) at f
  change ∀ x : ℕ, 2≤x → x≤2*m → sweep x = (below U x,below V x) at eq
  let L : ℕ → Set ℕ := fun i => if i=0 then U else V
  have fit : ∀ t : ℕ, a360613 (t+1) ∈ L (t%2) ∧ a360613 (t+1) < 2*m := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases small : t<2
      · rw [first_two t small]
        refine ⟨?_,by omega⟩
        unfold L
        split
        · exact h.1
        · exact h.2.1
      have hl : ∀j<t, a360613 (j+1) ∈ L (j%2) := fun j u => (ih j u).1
      by_cases et : t%2=0
      · rw [et]
        refine place_label (L:=L) (by omega) et h h hl ?_ ?_ mp absent
        · intro z hz lo
          have b := left z hz
          rw [eq z hz (by omega),eq (2*z) (by omega) (by omega)] at b
          exact b
        · intro x hx l
          exact (f x hx l).1
      · have ot : t%2=1 := by omega
        rw [ot]
        refine place_label (L:=L) (by omega) ot h (rev h) hl ?_ ?_ mp absent
        · intro z hz lo
          have b := right z hz
          rw [eq z hz (by omega),eq (2*z) (by omega) (by omega)] at b
          exact b
        · intro x hx l
          exact (f x hx l).2
  /- Already 2*m+1 distinct left labels in a range of size 2*m. -/
  have larger := count_low (i:=4*m+2) (d:=0) (Finset.range (2*m)) (by decide)
    (fun j _ _ => mem_range.mpr (fit j).2)
  rw [card_range] at larger
  omega

end OMA.R_oeis_a360633_R3
