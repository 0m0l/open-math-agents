import OMAReductions.R_oeis_a401895_R1_H3_R1_H1_R1

-- Reduction oeis-a401895.R1.H3.R1.H1.R1.H3.R1 of step oeis-a401895.R1.H3.R1.H1.R1.H3
-- Credit: @minimumnz

namespace OMA.R_oeis_a401895_R1_H3_R1_H1_R1_H3_R1


/-!
# The eight remaining decimal heads

Adapted from the parent block algebra and my two related proofs
(receipts 90478 and 90546). The new sharper and prime_limit lemmas
control the first overflow by the number of prime factors of R+1
with multiplicity. They need no length cutoff.

For sets representing [0,R) uniquely but missing R, let m be the
smallest positive element of the set without 1. Every full block
before the last aligns by the argument in align. For a representation
of R+1, the second summand is in a full block. If the first summand
is in a full block too, it must start the block since otherwise its
predecessor represents R with the same second summand. In the last
block the only possibility is the block start paired with m. In
particular m divides R+1 whenever there is such a representation.
Dropping the last block costs at most one pair and contracting by m
preserves the missing-sum property, proving the strict bound by induction.

With X and Y the full six-digit blocks, put T = 2574 X + 2331 Y.
Reading the product at both ends forces the count c at R+1 to satisfy

    1999998 c < 1000 (2000000000 - T)
    2000000000 - T < 8905 + 2000 c

unless some later diagonal exceeds 500000 pairs (the first inequality
always holds). The logarithmic bound forces that exceptional case to
start at R at least 2^250000. For small deficits the opposite-end
congruence reduces the possibilities to two heads, then six explicit
block pairs. Tables use the inverse 571 of 2331 modulo 1000.
-/
open Finset OMA.R_oeis_a401895_R1_H3_R1_H1_R1

section


variable {r m : ℕ} {A D : ℕ → Prop}
  (a0 : A 0) (d0 : D 0)
  (cover : ∀ n < r, ∃ a b, A a ∧ D b ∧ a+b=n)
  (uniq : ∀ a b c d : ℕ, A a → D b → A c → D d → a+b=c+d → a+b < r → a=c)
  (ml : 2 ≤ m) (dm : D m) (small : ∀ i < m, A i)

/- Completed blocks are either contained in the first set or disjoint
from it. The second set can occupy only their initial positions. -/
include a0 d0 cover uniq ml dm small in
lemma align (k : ℕ) (h : m*k+m < r) (s : ℕ) (hs : s < m) :
    (A (m*k+s) ↔ A (m*k)) ∧ (D (m*k+s) → s=0) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases z : k=0
    · subst k
      simp only [mul_zero,zero_add]
      refine ⟨iff_of_true (small s hs) a0,?_⟩
      intro e
      exact (uniq _ _ _ _ (small s hs) d0 a0 e (by omega) (by omega))
    have pm : 0 < m := by omega
    have mk : m ≤ m*k := Nat.le_mul_of_pos_right _ (by omega)
    have prev (w : ℕ) (hw : w < m*k) :
        (A w ↔ A (m*(w/m))) ∧ (D w → w%m=0) := by
      have lt := (Nat.div_lt_iff_lt_mul pm).mpr (show w<k*m by rwa [mul_comm])
      have e := Nat.mul_le_mul_left m (show w/m+1 ≤ k from lt)
      rw [mul_add,mul_one] at e
      have p := ih _ lt (by omega) (w%m) (Nat.mod_lt _ pm)
      rwa [Nat.div_add_mod] at p
    have dmul (w) (hw : w ≤ m*k) (dw : D w) : ∃ j, w = m*j := by
      rcases lt_or_eq_of_le hw with lt|e
      · exact Nat.dvd_of_mod_eq_zero ((prev w lt).2 dw)
      · exact ⟨k,e⟩
    have earlier (a b : ℕ) (aa : A a) (db : D b) (e : a+b = m*k+s) (bp : 0 < b)
        (bu : b ≤ m*k) : ¬A (m*k) := by
      obtain ⟨j,rfl⟩ := dmul b bu db
      have jl : j ≤ k := Nat.le_of_mul_le_mul_left bu pm
      have jp : 0 < j := Nat.pos_of_mul_pos_left bp
      have de : m*(k-j) + m*j = m*k := by rw [←mul_add,Nat.sub_add_cancel jl]
      have eq : a = m*(k-j)+s := by omega
      have u : k-j < k := by omega
      have l := Nat.mul_le_mul_left m (show k-j+1≤k from u)
      rw [mul_add,mul_one] at l
      have az := (ih _ u (by omega) s hs).1.mp (eq ▸ aa)
      intro ax
      have := uniq _ _ _ _ az db ax d0 (by omega) (by omega)
      omega
    by_cases ak : A (m*k)
    · have only (a b : ℕ) (aa : A a) (db : D b) (e : a+b = m*k+s) : b=0 := by
        by_contra! nz
        by_cases bu : b ≤ m*k
        · exact earlier a b aa db e (by omega) bu ak
        have t := small (m*k+m-b) (by omega)
        have := uniq _ _ _ _ ak dm t db (by omega) h
        omega
      obtain ⟨a,b,aa,db,e⟩ := cover (m*k+s) (by omega)
      have := only a b aa db e
      have az : a = m*k+s := by omega
      exact ⟨iff_of_true (az ▸ aa) ak,fun f => by have := only 0 _ a0 f (by omega);omega⟩
    obtain ⟨a,b,aa,db,e⟩ := cover (m*k) (by omega)
    have bp : 0 < b := by
      by_contra! t
      exact ak ((show a = m*k by omega) ▸ aa)
    obtain ⟨j,rfl⟩ := dmul b (by omega) db
    have jl : j ≤ k := Nat.le_of_mul_le_mul_left (by omega : m*j ≤ m*k) pm
    have jp : 0 < j := Nat.pos_of_mul_pos_left bp
    have de : m*(k-j) + m*j = m*k := by rw [←mul_add,Nat.sub_add_cancel jl]
    have eq : a = m*(k-j) := by omega
    have u : k-j < k := by omega
    have l := Nat.mul_le_mul_left m (show k-j+1≤k from u)
    rw [mul_add,mul_one] at l
    have az := (ih _ u (by omega) s hs).1.mpr (eq ▸ aa)
    constructor
    · refine iff_of_false ?_ ak
      intro ax
      have := uniq _ _ _ _ az db ax d0 (by omega) (by omega)
      omega
    · intro f
      have := uniq _ _ _ _ az db a0 f (by omega) (by omega)
      omega

end

section

open Finset

lemma contract (A D : ℕ → Prop) (r m L : ℕ) (a0 : A 0) (d0 : D 0)
    (cover : ∀ n < r, ∃ a b, A a ∧ D b ∧ a+b=n)
    (uniq : ∀ a b c d : ℕ, A a → D b → A c → D d → a+b=c+d → a+b < r → a=c)
    (ml : 2 ≤ m) (dm : D m) (small : ∀ i < m, A i)
    (ind : ∀ (p : ℕ) (E F : ℕ → Prop), 2*p < r → E 0 → F 0 →
      (∀ n < p, ∃ a b, E a ∧ F b ∧ a+b=n) →
      (∀ a b c d : ℕ, E a → F b → E c → F d → a+b=c+d → a+b < p → a=c) →
      ∀ (S : Finset (ℕ×ℕ)) (t : ℕ),
      (∀ z ∈ S, z.1 < p ∧ z.2 < p ∧ E z.1 ∧ F z.2 ∧ z.1+z.2=t) → S.card ≤ L)
    (rp : 0 < r) (S : Finset (ℕ×ℕ)) (t : ℕ)
    (valid : ∀ z ∈ S, z.1 < r ∧ z.2 < r ∧ A z.1 ∧ D z.2 ∧ z.1+z.2=t) :
    S.card ≤ L+2 := by
  let p := (r-1)/m
  have pm : 0 < m := by omega
  have lo : m*p < r := by have := Nat.mul_div_le (r-1) m;unfold p;omega
  have up : r ≤ m*p+m := by
    have := Nat.mod_lt (r-1) pm
    have := Nat.mod_add_div (r-1) m
    unfold p;omega
  have blk (w : ℕ) (hw : w < m*p) :
      (A w ↔ A (m*(w/m))) ∧ (D w → w%m=0) := by
    have lt := (Nat.div_lt_iff_lt_mul pm).mpr (show w<p*m by rwa [mul_comm])
    have e := Nat.mul_le_mul_left m (show w/m+1 ≤ p from lt)
    rw [mul_add,mul_one] at e
    have q := align a0 d0 cover uniq ml dm small (w/m) (by omega) (w%m) (Nat.mod_lt _ pm)
    rwa [Nat.div_add_mod] at q
  have red : ∀ n < p, ∃ a b, A (m*a) ∧ D (m*b) ∧ a+b=n := by
    intro n hn
    have lt := Nat.mul_lt_mul_of_pos_left hn pm
    obtain ⟨a,b,aa,db,e⟩ := cover _ (lt.trans lo)
    obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero ((blk b (by omega)).2 db)
    have jn : j ≤ n := Nat.le_of_mul_le_mul_left (by omega : m*j ≤ m*n) pm
    have h : m*(n-j)+m*j=m*n := by rw [←mul_add,Nat.sub_add_cancel jn]
    exact ⟨n-j,j,by rwa [show m*(n-j)=a by omega],db,Nat.sub_add_cancel jn⟩
  have un (a b c d : ℕ) (x : A (m*a)) (y : D (m*b)) (z : A (m*c)) (w : D (m*d))
      (e : a+b=c+d) (lt : a+b<p) : a=c := by
    apply Nat.eq_of_mul_eq_mul_left pm
    exact uniq _ _ _ _ x y z w (by rw [←mul_add,←mul_add,e])
      (by rw [←mul_add]; exact (Nat.mul_lt_mul_of_pos_left lt pm).trans lo)
  have sep (u v : ℕ) (du : D u) (dv : D v) (vu : v < u) (ur : u < r) : v+m ≤ u := by
    by_contra! h
    have := uniq _ _ _ _ (small (u-v) (by omega)) dv a0 du (by omega) (by omega)
    omega
  let U := S.filter fun z => m*p ≤ z.1
  let V := S.filter fun z => m*p ≤ z.2
  let W := S.filter fun z => z.1 < m*p ∧ z.2 < m*p
  have one (s : Finset (ℕ×ℕ)) (sub : s ⊆ S)
      (cl : ∀ u ∈ s, ∀ v ∈ s, u.2 < v.2+m) : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨_,ur,_,ud,ue⟩ := valid _ (sub hu)
    obtain ⟨_,vr,_,vd,ve⟩ := valid _ (sub hv)
    rcases lt_trichotomy u.2 v.2 with h|h|h
    · exact (not_lt.mpr (sep _ _ vd ud h vr) (cl v hv u hu)).elim
    · exact Prod.ext (by omega) h
    · exact (not_lt.mpr (sep _ _ ud vd h ur) (cl u hu v hv)).elim
  have uc : U.card ≤ 1 := by
    apply one U (filter_subset _ _)
    intro u hu v hv
    obtain ⟨su,lu⟩ := mem_filter.mp hu
    obtain ⟨sv,lv⟩ := mem_filter.mp hv
    have := valid _ su
    have := valid _ sv
    omega
  have vc : V.card ≤ 1 := by
    apply one V (filter_subset _ _)
    intro u hu v hv
    have := valid _ (mem_filter.mp hu).1
    have := (mem_filter.mp hv).2
    omega
  let f := fun z : ℕ×ℕ => (z.1/m,z.2/m)
  have lifted (z) (hz : z ∈ W) : m*(z.2/m) = z.2 := by
    obtain ⟨sz,_,bz⟩ := mem_filter.mp hz
    have eq := (blk _ bz).2 (valid _ sz).2.2.2.1
    have := Nat.mod_add_div z.2 m
    omega
  have wc : W.card ≤ L := by
    have inj : Set.InjOn f W := by
      intro u hu v hv e
      have a := lifted u hu
      have b := lifted v hv
      have c : u.2/m = v.2/m := congrArg Prod.snd e
      rw [c,b] at a
      have := valid _ (mem_filter.mp hu).1
      have := valid _ (mem_filter.mp hv).1
      exact Prod.ext (by omega) (by omega)
    rw [←card_image_of_injOn inj]
    apply ind p (fun i => A (m*i)) (fun i => D (m*i))
      ((Nat.mul_le_mul_right p ml).trans_lt lo) (by simpa) (by simpa) red un _ (t/m)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨sw,aw,bw⟩ := mem_filter.mp hw
    obtain ⟨_,_,aa,dd,e⟩ := valid _ sw
    dsimp only [f]
    rw [lifted w hw]
    refine ⟨(Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm]),
      (Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm]),(blk _ aw).1.mp aa,dd,?_⟩
    rw [←e]
    conv_rhs => rw [←lifted w hw]
    rw [Nat.add_mul_div_left _ _ pm]
  have sub : S ⊆ W ∪ U ∪ V := by
    intro z h
    simp only [W,U,V,mem_union,mem_filter,h,true_and]
    omega
  have := card_le_card sub
  have := card_union_le W U
  have := card_union_le (W ∪ U) V
  omega

end

section

open Finset

lemma logarithmic (d : ℕ) (r : ℕ) (A D : ℕ → Prop) (sz : r < 2^d)
    (a0 : A 0) (d0 : D 0)
    (cover : ∀ n < r, ∃ a b, A a ∧ D b ∧ a+b=n)
    (uniq : ∀ a b c e : ℕ, A a → D b → A c → D e → a+b=c+e → a+b < r → a=c)
    (S : Finset (ℕ×ℕ)) (t : ℕ)
    (valid : ∀ z ∈ S, z.1 < r ∧ z.2 < r ∧ A z.1 ∧ D z.2 ∧ z.1+z.2=t) :
    S.card ≤ 2*d := by
  classical
  induction d generalizing r A D S t with
  | zero =>
    rw [pow_zero] at sz
    have emp : S=∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by have := valid z hz;omega
    simp [emp]
  | succ d ih =>
    rw [pow_succ] at sz
    have orient (E F : ℕ → Prop) (e0 : E 0) (f0 : F 0) (lead : 1 < r → E 1)
        (all : ∀ n < r, ∃ a b, E a ∧ F b ∧ a+b=n)
        (one : ∀ a b c e : ℕ, E a → F b → E c → F e → a+b=c+e → a+b < r → a=c)
        (W : Finset (ℕ×ℕ))
        (good : ∀ z ∈ W, z.1 < r ∧ z.2 < r ∧ E z.1 ∧ F z.2 ∧ z.1+z.2=t) :
        W.card ≤ 2*(d+1) := by
      by_cases some : ∃ m, 0 < m ∧ m < r ∧ F m
      · let m := Nat.find some
        obtain ⟨pm,mr,fm⟩ := Nat.find_spec some
        change 0 < m at pm
        change m < r at mr
        change F m at fm
        have ml : 2 ≤ m := by
          by_contra! h
          have em : E m := (show 1=m by omega) ▸ lead (by omega)
          have := one _ _ _ _ em f0 e0 fm (by omega) (by omega)
          omega
        have sm : ∀ i < m, E i := by
          intro i hi
          obtain ⟨a,b,ea,fb,ab⟩ := all i (by omega)
          have z : b=0 := by
            by_contra! nz
            have mb : m ≤ b := Nat.find_min' some ⟨by omega,by omega,fb⟩
            omega
          rwa [show i=a by omega]
        rw [mul_add,mul_one]
        exact contract E F r m (2*d) e0 f0 all one ml fm sm
          (fun p P Q h => ih p P Q (by omega)) (by omega) W t good
      have w : ∀ z ∈ W, z.2=0 ∧ z.1=t := by
        intro z hz
        obtain ⟨_,b,_,ff,e⟩ := good z hz
        have : z.2=0 := by
          by_contra! h
          exact some ⟨_,by omega,b,ff⟩
        omega
      have : W.card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        have := w u hu
        have := w v hv
        exact Prod.ext (by omega) (by omega)
      omega
    by_cases h : 1 < r → A 1
    · exact orient _ _ a0 d0 h cover uniq S valid
    push Not at h
    have q : D 1 := by
      obtain ⟨a,b,ea,db,ab⟩ := cover 1 h.1
      have : a ≠ 1 := fun u => h.2 (u ▸ ea)
      rwa [show 1=b by omega]
    let e := (Equiv.prodComm ℕ ℕ).toEmbedding
    rw [←card_map (f:=e)]
    refine orient D A d0 a0 (fun _ => q) ?_ ?_ _ ?_
    · intro n hn
      obtain ⟨a,b,ea,db,ab⟩ := cover n hn
      exact ⟨b,a,db,ea,by omega⟩
    · intro a b c f da ab dc af eq lt
      have := uniq b a f c ab da af dc (by omega) (by omega)
      omega
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      obtain ⟨u,v,w,y,h⟩ := valid p hp
      exact ⟨v,u,y,w,(Nat.add_comm _ _).trans h⟩

end

lemma inadequate (n m u v P T : ℕ) (hp : 0<P) (a : n < (u+1)*P) (b : m < (v+1)*P)
    (h : 3*(u+1)*(v+1)+3 ≤ 2*T^2) : 3*n*m+2 ≠ 2*(T*P)^2 := by
  have le := Nat.mul_le_mul a.le b.le
  have t := Nat.mul_le_mul_right (P^2) h
  have pos : 1 ≤ P^2 := by exact Nat.one_le_pow _ _ hp
  intro e
  linarith only [e,le,t,pos]


section

open Finset

lemma sharper (A D : ℕ → Prop) (r m : ℕ) (a0 : A 0) (d0 : D 0)
    (cover : ∀ n < r, ∃ a b, A a ∧ D b ∧ a+b=n)
    (uniq : ∀ a b c d : ℕ, A a → D b → A c → D d → a+b=c+d → a+b < r → a=c)
    (ml : 2 ≤ m) (dm : D m) (small : ∀ i < m, A i)

    (hole : ∀ i j, i < r → j < r → A i → D j → i+j ≠ r)
    (ind : ∀ (p : ℕ) (E F : ℕ → Prop), p < r → 0 < p → E 0 → F 0 →
      (∀ n < p, ∃ a b, E a ∧ F b ∧ a+b=n) →
      (∀ a b c d : ℕ, E a → F b → E c → F d → a+b=c+d → a+b < p → a=c) →
      (∀ i j, i < p → j < p → E i → F j → i+j ≠ p) →
      ∀ S : Finset (ℕ×ℕ),
      (∀ z ∈ S, z.1 < p ∧ z.2 < p ∧ E z.1 ∧ F z.2 ∧ z.1+z.2=p+1) →
      S.card < (p+1).primeFactorsList.length)
    (mr : m < r) (S : Finset (ℕ×ℕ))
    (valid : ∀ z ∈ S, z.1 < r ∧ z.2 < r ∧ A z.1 ∧ D z.2 ∧ z.1+z.2=r+1) :
    S.card < (r+1).primeFactorsList.length := by
  have rp : 0 < r := by omega
  have nontriv (n : ℕ) (hn : 1 < n) : 0 < n.primeFactorsList.length := by
    have h := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    by_contra! z
    rw [List.length_eq_zero_iff.mp (by omega : n.primeFactorsList.length = 0)] at h
    simp at h
    omega
  by_cases emp : S = ∅
  · rw [emp,card_empty]; exact nontriv _ (by omega)
  let p := (r-1)/m
  have pm : 0 < m := by omega
  have lo : m*p < r := by have := Nat.mul_div_le (r-1) m;unfold p;omega
  have up : r ≤ m*p+m := by
    have := Nat.mod_lt (r-1) pm
    have := Nat.mod_add_div (r-1) m
    unfold p;omega
  have blk (w : ℕ) (hw : w < m*p) :
      (A w ↔ A (m*(w/m))) ∧ (D w → w%m=0) := by
    have lt := (Nat.div_lt_iff_lt_mul pm).mpr (show w<p*m by rwa [mul_comm])
    have e := Nat.mul_le_mul_left m (show w/m+1 ≤ p from lt)
    rw [mul_add,mul_one] at e
    have q := align a0 d0 cover uniq ml dm small (w/m) (by omega) (w%m) (Nat.mod_lt _ pm)
    rwa [Nat.div_add_mod] at q
  have red : ∀ n < p, ∃ a b, A (m*a) ∧ D (m*b) ∧ a+b=n := by
    intro n hn
    have lt := Nat.mul_lt_mul_of_pos_left hn pm
    obtain ⟨a,b,aa,db,e⟩ := cover _ (lt.trans lo)
    obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero ((blk b (by omega)).2 db)
    have jn : j ≤ n := Nat.le_of_mul_le_mul_left (by omega : m*j ≤ m*n) pm
    have h : m*(n-j)+m*j=m*n := by rw [←mul_add,Nat.sub_add_cancel jn]
    exact ⟨n-j,j,by rwa [show m*(n-j)=a by omega],db,Nat.sub_add_cancel jn⟩
  have un (a b c d : ℕ) (x : A (m*a)) (y : D (m*b)) (z : A (m*c)) (w : D (m*d))
      (e : a+b=c+d) (lt : a+b<p) : a=c := by
    apply Nat.eq_of_mul_eq_mul_left pm
    exact uniq _ _ _ _ x y z w (by rw [←mul_add,←mul_add,e])
      (by rw [←mul_add]; exact (Nat.mul_lt_mul_of_pos_left lt pm).trans lo)
  have sep (u v : ℕ) (du : D u) (dv : D v) (vu : v < u) (ur : u < r) : v+m ≤ u := by
    by_contra! h
    have := uniq _ _ _ _ (small (u-v) (by omega)) dv a0 du (by omega) (by omega)
    omega

  have pp : 0 < p := (Nat.le_div_iff_mul_le pm).mpr (by change 1*m ≤ r-1;rw [one_mul];omega)
  have early (z) (hz : z ∈ S) : z.2 < m*p := by
    obtain ⟨ar,br,aa,db,e⟩ := valid _ hz
    by_contra! h
    by_cases u : z.1 < m
    · exact hole (z.1-1) z.2 (by omega) br (small _ (by omega)) db (by omega)
    have eq : z.1-m+m=z.1 := by omega
    have := uniq _ _ _ _ (small (z.1-m) (by omega)) dm aa d0 (by omega) (by omega)
    omega
  have mult (z) (hz : z ∈ S) : m*(z.2/m) = z.2 := by
    have eq := (blk _ (early z hz)).2 (valid _ hz).2.2.2.1
    have := Nat.mod_add_div z.2 m
    omega
  have split : r+1=m*(p+1) := by
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨ar,br,aa,db,e⟩ := valid _ hz
    have bz := mult z hz
    have mb : m ≤ z.2 := by
      by_contra! h
      have := sep _ _ db d0 (by omega) br
      omega
    by_cases late : m*p ≤ z.1
    · by_cases h : m < z.2
      · have := sep _ _ db dm h br
        omega
      rw [mul_add,mul_one]
      by_contra! ne
      have aa1 : A (m*p+1) := (show z.1=m*p+1 by omega) ▸ aa
      obtain ⟨a,b,ax,dx,ab⟩ := cover _ lo
      by_cases bb : b=0
      · exact hole _ _ (by omega) mr ax dm (by omega)
      have ex : ∃ j, b = m*j := by
        by_cases big : b=m*p
        · exact ⟨p,big⟩
        exact Nat.dvd_of_mod_eq_zero ((blk _ (by omega : b < m*p)).2 dx)
      obtain ⟨j,rfl⟩ := ex
      have jl : j ≤ p := Nat.le_of_mul_le_mul_left (by omega : m*j ≤ m*p) pm
      have jp : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
      have de : m*(p-j) + m*j = m*p := by rw [←mul_add,Nat.sub_add_cancel jl]
      have l := Nat.mul_le_mul_left m (show p-j+1 ≤ p by omega)
      rw [mul_add,mul_one] at l
      have eq : a = m*(p-j) := by omega
      have a1 := (align a0 d0 cover uniq ml dm small (p-j) (by omega) 1 (by omega)).1.mpr (eq ▸ ax)
      have := uniq _ _ _ _ a1 dx aa1 d0 (by omega) (by omega)
      omega
    have non : z.1%m=0 := by
      by_contra! h
      have lt := (Nat.div_lt_iff_lt_mul pm).mpr (show z.1 < p*m by rw [mul_comm];omega)
      have b := Nat.mul_le_mul_left m (show z.1/m+1 ≤ p from lt)
      rw [mul_add,mul_one] at b
      have q := align a0 d0 cover uniq ml dm small (z.1/m) (by omega) (z.1%m-1)
        (by have := Nat.mod_lt z.1 pm;omega)
      have a := q.1.mpr ((blk _ (by omega : z.1 < m*p)).1.mp aa)
      have := Nat.div_add_mod z.1 m
      exact hole _ _ (by omega) br a db (by omega)
    have eq : m*(z.1/m+z.2/m) = r+1 := by
      rw [mul_add,bz]
      have := Nat.div_add_mod z.1 m
      omega
    have h : p < z.1/m+z.2/m := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    have k : z.1/m+z.2/m < p+2 := by
      by_contra! h
      have b := Nat.mul_le_mul_left m h
      rw [mul_add,mul_two] at b
      omega
    rw [show z.1/m+z.2/m=p+1 by omega] at eq
    exact eq.symm
  have missed (i j : ℕ) (hi : i < p) (hj : j < p) (ai : A (m*i)) (dj : D (m*j))
      (sum : i+j=p) : False := by
    have a := Nat.mul_le_mul_left m (show i+1 ≤ p from hi)
    have b := Nat.mul_lt_mul_of_pos_left hj pm
    have e := congrArg (m*·) sum
    rw [mul_add] at e
    rw [mul_add,mul_one] at split a
    have q := align a0 d0 cover uniq ml dm small i (by omega) (m-1) (by omega)
    exact hole _ _ (by omega) (by omega) (q.1.mpr ai) dj (by omega)
  let U := S.filter fun z => m*p ≤ z.1
  let V := S.filter fun z => m*p ≤ z.2
  let W := S.filter fun z => z.1 < m*p ∧ z.2 < m*p
  have one (s : Finset (ℕ×ℕ)) (sub : s ⊆ S)
      (cl : ∀ u ∈ s, ∀ v ∈ s, u.2 < v.2+m) : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨_,ur,_,ud,ue⟩ := valid _ (sub hu)
    obtain ⟨_,vr,_,vd,ve⟩ := valid _ (sub hv)
    rcases lt_trichotomy u.2 v.2 with h|h|h
    · exact (not_lt.mpr (sep _ _ vd ud h vr) (cl v hv u hu)).elim
    · exact Prod.ext (by omega) h
    · exact (not_lt.mpr (sep _ _ ud vd h ur) (cl u hu v hv)).elim
  have uc : U.card ≤ 1 := by
    apply one U (filter_subset _ _)
    intro u hu v hv
    obtain ⟨su,lu⟩ := mem_filter.mp hu
    obtain ⟨sv,lv⟩ := mem_filter.mp hv
    have := valid _ su
    have := valid _ sv
    omega

  let f := fun z : ℕ×ℕ => (z.1/m,z.2/m)
  have lifted (z) (hz : z ∈ W) : m*(z.2/m) = z.2 := mult z (mem_filter.mp hz).1
  have wc : W.card < (p+1).primeFactorsList.length := by
    have inj : Set.InjOn f W := by
      intro u hu v hv e
      have a := lifted u hu
      have b := lifted v hv
      have c : u.2/m = v.2/m := congrArg Prod.snd e
      rw [c,b] at a
      have := valid _ (mem_filter.mp hu).1
      have := valid _ (mem_filter.mp hv).1
      exact Prod.ext (by omega) (by omega)
    rw [←card_image_of_injOn inj]

    apply ind p (fun i => A (m*i)) (fun i => D (m*i))
      (by have := Nat.mul_le_mul_right p ml;omega) pp (by simpa) (by simpa) red un missed
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨sw,aw,bw⟩ := mem_filter.mp hw
    obtain ⟨_,_,aa,dd,e⟩ := valid _ sw
    dsimp only [f]
    rw [lifted w hw]
    refine ⟨(Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm]),
      (Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm]),(blk _ aw).1.mp aa,dd,?_⟩
    have h := congrArg (fun t => t/m) (e.trans split)
    conv_lhs at h => rw [←lifted w hw]
    rw [Nat.add_mul_div_left _ _ pm, Nat.mul_div_cancel_left _ pm] at h
    exact h
  have sub : S ⊆ W ∪ U := by
    intro z h
    have := early z h
    simp only [W,U,mem_union,mem_filter,h,true_and]
    omega
  have := card_le_card sub
  have := card_union_le W U
  rw [split,(Nat.perm_primeFactorsList_mul pm.ne' (by omega : p+1≠0)).length_eq,List.length_append]
  have := nontriv m ml
  omega

lemma prime_limit (r : ℕ) (A D : ℕ → Prop) (rp : 0 < r)
    (a0 : A 0) (d0 : D 0)
    (cover : ∀ n < r, ∃ a b, A a ∧ D b ∧ a+b=n)
    (uniq : ∀ a b c e : ℕ, A a → D b → A c → D e → a+b=c+e → a+b < r → a=c)
    (hole : ∀ i j, i < r → j < r → A i → D j → i+j ≠ r)
    (S : Finset (ℕ×ℕ))
    (valid : ∀ z ∈ S, z.1 < r ∧ z.2 < r ∧ A z.1 ∧ D z.2 ∧ z.1+z.2=r+1) :
    S.card < (r+1).primeFactorsList.length := by
  classical
  induction r using Nat.strong_induction_on generalizing A D S with
  | h r ih =>
    have orient (E F : ℕ → Prop) (e0 : E 0) (f0 : F 0) (lead : 1 < r → E 1)
        (all : ∀ n < r, ∃ a b, E a ∧ F b ∧ a+b=n)
        (one : ∀ a b c e : ℕ, E a → F b → E c → F e → a+b=c+e → a+b < r → a=c)
        (miss : ∀ i j, i < r → j < r → E i → F j → i+j ≠ r)
        (W : Finset (ℕ×ℕ))
        (good : ∀ z ∈ W, z.1 < r ∧ z.2 < r ∧ E z.1 ∧ F z.2 ∧ z.1+z.2=r+1) :
        W.card < (r+1).primeFactorsList.length := by
      by_cases some : ∃ m, 0 < m ∧ m < r ∧ F m
      · let m := Nat.find some
        obtain ⟨pm,mr,fm⟩ := Nat.find_spec some
        change 0 < m at pm
        change m < r at mr
        change F m at fm
        have ml : 2 ≤ m := by
          by_contra! h
          have em : E m := (show 1=m by omega) ▸ lead (by omega)
          have := one _ _ _ _ em f0 e0 fm (by omega) (by omega)
          omega
        have sm : ∀ i < m, E i := by
          intro i hi
          obtain ⟨a,b,ea,fb,ab⟩ := all i (by omega)
          have z : b=0 := by
            by_contra! nz
            have mb : m ≤ b := Nat.find_min' some ⟨by omega,by omega,fb⟩
            omega
          rwa [show i=a by omega]

        exact sharper E F r m e0 f0 all one ml fm sm miss (fun p P Q h => ih p h P Q) mr W good
      have emp : W=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨ar,br,_,fb,e⟩ := good _ hz
        exact some ⟨_,by omega,br,fb⟩
      rw [emp,card_empty]
      have h := Nat.prod_primeFactorsList (show r+1 ≠ 0 by omega)
      by_contra! z
      rw [List.length_eq_zero_iff.mp (by omega : (r+1).primeFactorsList.length = 0)] at h
      simp at h
      omega
    by_cases h : 1 < r → A 1
    · exact orient _ _ a0 d0 h cover uniq hole S valid
    push Not at h
    have q : D 1 := by
      obtain ⟨a,b,ea,db,ab⟩ := cover 1 h.1
      have : a ≠ 1 := fun u => h.2 (u ▸ ea)
      rwa [show 1=b by omega]
    let e := (Equiv.prodComm ℕ ℕ).toEmbedding
    rw [←card_map (f:=e)]
    refine orient D A d0 a0 (fun _ => q) ?_ ?_ ?_ _ ?_
    · intro n hn
      obtain ⟨a,b,ea,db,ab⟩ := cover n hn
      exact ⟨b,a,db,ea,by omega⟩
    · intro a b c f da ab dc af eq lt
      have := uniq b a f c ab da af dc (by omega) (by omega)
      omega
    · intro i j u v a b e
      exact hole j i v u b a (by omega)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      obtain ⟨u,v,w,y,h⟩ := valid p hp
      exact ⟨v,u,y,w,(Nat.add_comm _ _).trans h⟩

end

section



set_option maxHeartbeats 2000000 in
lemma table4 : ∀ i : Fin 1000,
    let u := i.val
    let v := (246*u+699)%1000
    let X := 4000 + (u%10)*100 + (u/10%10)*10 + u/100
    let Y := 852000 + (v%10)*100 + (v/10%10)*10 + v/100
    2574*X+2331*Y ≤ 2000000000 →
    1999989095 ≤ 2574*X+2331*Y →
    (X=4576 ∧ Y=852947) ∨
    (X=4573 ∧ Y=852949) ∨
    (X=4577 ∧ Y=852943) := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma table774 : ∀ i : Fin 1000,
    let u := i.val
    let v := (246*u+726)%1000
    let X := 774000 + (u%10)*100 + (u/10%10)*10 + u/100
    let Y := 2000 + (v%10)*100 + (v/10%10)*10 + v/100
    2574*X+2331*Y ≤ 2000000000 →
    1999989095 ≤ 2574*X+2331*Y →
    (X=774576 ∧ Y=2677) ∨
    (X=774573 ∧ Y=2679) ∨
    (X=774577 ∧ Y=2673) := by decide +kernel

end

section


lemma six (s : List ℕ) (len : s.length = 6) (sm : ∀ d ∈ s,d<10) :
    ∃ a b c u : ℕ, a<10 ∧ b<10 ∧ c<10 ∧ u<1000 ∧
    Nat.ofDigits 10 (s.take 1).reverse = a ∧
    Nat.ofDigits 10 (s.take 2).reverse = 10*a+b ∧
    Nat.ofDigits 10 (s.take 3).reverse = 100*a+10*b+c ∧
    Nat.ofDigits 10 s = a+10*b+100*c+1000*u ∧
    Nat.ofDigits 10 s.reverse = 100000*a+10000*b+1000*c+(u%10)*100+(u/10%10)*10+u/100 ∧
    Nat.ofDigits 10 s.reverse < 100000*a+10000*b+1000*c+1000 := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ : ∃ a b c d e f, s=[a,b,c,d,e,f] := by
    obtain ⟨a,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    obtain ⟨b,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    obtain ⟨c,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    obtain ⟨d,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    obtain ⟨e,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    obtain ⟨f,s,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by intro h; simp [h] at len)
    simp only [List.length_cons] at len
    have h : s=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,b,c,d,e,f,by rw [h]⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at sm
  refine ⟨a,b,c,d+10*e+100*f,sm.1,sm.2.1,sm.2.2.1,by omega,?_⟩
  norm_num [Nat.ofDigits_cons]
  omega

set_option maxHeartbeats 3000000 in
lemma screen (x y : List ℕ) (k : ℕ) (hx : x.length = 6) (hy : y.length = 6)
    (sx : ∀ d ∈ x,d<10) (sy : ∀ d ∈ y,d<10)
    (heads : (k,Nat.ofDigits 10 (x.take k).reverse,Nat.ofDigits 10 (y.take k).reverse) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)))
    {H : ℤ} (_casesH : H=0 ∨ H=1)
    (lo : (1000000:ℤ) ∣ 2574*(Nat.ofDigits 10 x : ℕ)+2331*(Nat.ofDigits 10 y : ℕ)+2*(1-H))
    (hi : 2574*(Nat.ofDigits 10 x.reverse : ℕ)+2331*(Nat.ofDigits 10 y.reverse : ℕ) ≤ if H=0 then (2000000000:ℤ) else 2000) :
    let X := Nat.ofDigits 10 x.reverse
    let Y := Nat.ofDigits 10 y.reverse
    H=0 ∧ (1998100000 < 2574*X+2331*Y →
      ((X/1000=4 ∧ Y/1000=852) ∨ (X/1000=774 ∧ Y/1000=2)) ∧
      (1999989095 ≤ 2574*X+2331*Y →
       (X,Y) ∈ ([(4576,852947),(4573,852949),(4577,852943),(774576,2677),(774573,2679),(774577,2673)] : List (ℕ×ℕ)))) := by
  dsimp only
  obtain ⟨a,b,c,u,ha,hb,hc,hu,l1,l2,l3,l,e,xu⟩ := six x hx sx
  obtain ⟨d,f,g,v,hd,hf,hg,hv,r1,r2,r3,r,w,yu⟩ := six y hy sy
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at heads
  have xl : 100000*a+10000*b+1000*c ≤ Nat.ofDigits 10 x.reverse := by omega
  have yl : 100000*d+10000*f+1000*g ≤ Nat.ofDigits 10 y.reverse := by omega
  have hs : (a=2 ∧ d=0) ∨ (a=4 ∧ d=2) ∨ (a=7 ∧ b=2 ∧ d=0 ∧ f=0) ∨
      (a=7 ∧ b=4 ∧ d=0 ∧ f=2) ∨ (a=0 ∧ b=0 ∧ c=2 ∧ d=8 ∧ f=5 ∧ g=0) ∨
      (a=0 ∧ b=0 ∧ c=4 ∧ d=8 ∧ f=5 ∧ g=2) ∨ (a=7 ∧ b=7 ∧ c=2 ∧ d=0 ∧ f=0 ∧ g=0) ∨
      (a=7 ∧ b=7 ∧ c=4 ∧ d=0 ∧ f=0 ∧ g=2) := by
    clear l r e w lo hi xu yu xl yl hx hy sx sy
    rcases heads with ⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩|⟨rfl,h,i⟩
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; omega
  clear heads l1 l2 l3 r1 r2 r3
  have h : H=0 := by
    clear e w l r lo
    split_ifs at hi <;> omega
  rw [if_pos h] at hi
  refine ⟨h,fun near => ?_⟩
  obtain ⟨q,hq⟩ := lo
  rw [l,r,h] at hq
  push_cast at hq
  have bad : a=7 → b=4 → d=0 → f=2 → False := by
    intro aa bb dd ff
    clear hs e w hi xl yl l r
    have cc : c=9 := by omega
    have gg : g=9 := by omega
    have z : (1000:ℤ) ∣ 2574*947+2331*920+2 := by
      refine ⟨1000*q-2574*u-2331*v,?_⟩
      omega
    exact (by decide : ¬ (1000:ℤ) ∣ 2574*947+2331*920+2) z
  have t : (a=0 ∧ b=0 ∧ c=4 ∧ d=8 ∧ f=5 ∧ g=2) ∨
      (a=7 ∧ b=7 ∧ c=4 ∧ d=0 ∧ f=0 ∧ g=2) := by
    clear e w l r hq hi xl yl
    rcases hs with aa|aa|aa|aa|aa|aa|aa|aa
    · omega
    · omega
    · omega
    · exact (bad aa.1 aa.2.1 aa.2.2.1 aa.2.2.2).elim
    · omega
    · exact Or.inl aa
    · omega
    · exact Or.inr aa
  clear hs bad
  refine ⟨?_,fun close => ?_⟩
  · clear e w l r hq
    rcases t with t|t
    · left;omega
    · right;omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases t with t|t
  · have mod : v=(246*u+699)%1000 := by
      have z : (246*(u:ℤ)+699)%1000=v := by
        have eq : 246*(u:ℤ)+699=v+1000*(1470*(u:ℤ)+1331*v+932-571*q) := by omega
        rw [eq, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact_mod_cast z.symm
    have bd := table4 ⟨u,hu⟩
    dsimp only at bd
    rw [←mod] at bd
    clear l r hq
    obtain ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ := bd (by omega) (by omega)
    · left;constructor <;> omega
    · right;left;constructor <;> omega
    · right;right;left;constructor <;> omega
  · have mod : v=(246*u+726)%1000 := by
      have z : (246*(u:ℤ)+726)%1000=v := by
        have eq : 246*(u:ℤ)+726=v+1000*(1470*(u:ℤ)+1331*v+968-571*q) := by omega
        rw [eq, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact_mod_cast z.symm
    have bd := table774 ⟨u,hu⟩
    dsimp only at bd
    rw [←mod] at bd
    clear l r hq
    right;right;right
    obtain ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ := bd (by omega) (by omega)
    · left;constructor <;> omega
    · right;left;constructor <;> omega
    · right;right;constructor <;> omega

end

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 8192 in
lemma obstruction (s : List ℕ) (R k : ℕ)
    (small : ∀ d ∈ s, d < 10) (rp : 0 < R) (rr : 6*(R+1) ≤ s.length)
    (pure : ∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000))
    (heads : (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)))
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length)) :
    let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
    let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
    let T := 2574*X+2331*Y
    let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
    c < (R+1).primeFactorsList.length ∧ 1000*T+1999998*c < 2000000000000 ∧
    ((2^250000 ≤ R ∧ ∃ t, R+1 < t ∧ 500000 < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card) ∨ 1999991095 < T+2000*c) ∧
    (1998100000 < T → ((X/1000=4 ∧ Y/1000=852) ∨ (X/1000=774 ∧ Y/1000=2)) ∧ (1999989095 ≤ T → (X,Y) ∈ ([(4576,852947),(4573,852949),(4577,852943),(774576,2677),(774573,2679),(774577,2673)] : List (ℕ×ℕ)))) := by


  let diag (r k : ℕ) := ((range r ×ˢ range r).filter fun p : ℕ × ℕ => p.1+p.2=k)

  let conv (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) := ∑ p ∈ diag r k, a p.1 * b p.2

  let support (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) :=
    (diag r k).filter fun p => a p.1 = 1 ∧ b p.2 = 1

  have mem_sup {r k : ℕ} {a b : ℕ → ℤ} {p : ℕ × ℕ} :
      p ∈ support r a b k ↔ ((p.1 < r ∧ p.2 < r) ∧ p.1+p.2=k) ∧ a p.1=1 ∧ b p.2=1 := by
    simp only [support,diag,mem_filter,mem_product,mem_range]

  have count {r : ℕ} {a b : ℕ → ℤ}
      (ha : ∀ i < r, a i=0 ∨ a i=1) (hb : ∀ i < r, b i=0 ∨ b i=1) (k : ℕ) :
      conv r a b k = (support r a b k).card := by
    unfold conv support
    rw [←sum_boole]
    refine sum_congr rfl fun p hp => ?_
    have h := mem_product.mp (mem_filter.mp hp).1
    rcases ha _ (mem_range.mp h.1) with hx|hx <;>
      rcases hb _ (mem_range.mp h.2) with hy|hy <;> simp [hx,hy]

  have limit (d : ℕ) {r : ℕ} {a b : ℕ → ℤ}
      (ha : ∀ i < r, a i=0 ∨ a i=1) (hb : ∀ i < r, b i=0 ∨ b i=1)
      (a0 : a 0=1) (b0 : b 0=1)
      (ones : ∀ k < r, conv r a b k = 1) (size : r < 2^d)
      (t : ℕ) : (support r a b t).card ≤ 2*d := by
    have one (i : ℕ) (hi : i < r) : (support r a b i).card = 1 := by
      have o := ones i hi
      rw [count ha hb] at o
      exact_mod_cast o
    apply logarithmic d r (fun i => a i=1) (fun i => b i=1) size a0 b0
    · intro n hn
      obtain ⟨p,hp⟩ := card_pos.mp (by rw [one n hn];decide : 0 < (support r a b n).card)
      obtain ⟨⟨_,e⟩,aa,bb⟩ := mem_sup.mp hp
      exact ⟨_,_,aa,bb,e⟩
    · intro i j l m ai bj al bm e lt
      have card := card_le_one.mp (one (i+j) lt).le
      have o := card (i,j) (mem_sup.mpr ⟨⟨⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩,ai,bj⟩)
        (l,m) (mem_sup.mpr ⟨⟨⟨by dsimp;omega,by dsimp;omega⟩,e.symm⟩,al,bm⟩)
      exact (Prod.mk.inj o).1
    · intro p hp
      obtain ⟨⟨⟨u,v⟩,e⟩,aa,bb⟩ := mem_sup.mp hp
      exact ⟨u,v,aa,bb,e⟩
  have firstLimit {r : ℕ} {a b : ℕ → ℤ}
      (ha : ∀ i < r, a i=0 ∨ a i=1) (hb : ∀ i < r, b i=0 ∨ b i=1)
      (a0 : a 0=1) (b0 : b 0=1)
      (ones : ∀ k < r, conv r a b k = 1) (rp : 0 < r) (zero : conv r a b r=0) :
      (support r a b (r+1)).card < (r+1).primeFactorsList.length := by
    have one (i : ℕ) (hi : i < r) : (support r a b i).card = 1 := by
      have o := ones i hi
      rw [count ha hb] at o
      exact_mod_cast o
    apply prime_limit r (fun i => a i=1) (fun i => b i=1) rp a0 b0
    · intro n hn
      obtain ⟨p,hp⟩ := card_pos.mp (by rw [one n hn];decide : 0 < (support r a b n).card)
      obtain ⟨⟨_,e⟩,aa,bb⟩ := mem_sup.mp hp
      exact ⟨_,_,aa,bb,e⟩
    · intro i j l m ai bj al bm e lt
      have card := card_le_one.mp (one (i+j) lt).le
      have o := card (i,j) (mem_sup.mpr ⟨⟨⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩,ai,bj⟩)
        (l,m) (mem_sup.mpr ⟨⟨⟨by dsimp;omega,by dsimp;omega⟩,e.symm⟩,al,bm⟩)
      exact (Prod.mk.inj o).1
    · intro i j hi hj ai bj e
      have h : (i,j) ∈ support r a b r := mem_sup.mpr ⟨⟨⟨hi,hj⟩,e⟩,ai,bj⟩
      rw [count ha hb] at zero
      have := card_pos.mpr ⟨_,h⟩
      omega
    · intro p hp
      obtain ⟨⟨⟨u,v⟩,e⟩,aa,bb⟩ := mem_sup.mp hp
      exact ⟨u,v,aa,bb,e⟩



  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*(1000000 : ℤ)^(r-1-i)

  -- Adapt the fiberwise product identity from arithmetic_port of the parent.
  have reversed_product (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), conv r a b k * (1000000 : ℤ)^(2*r-k)) =
        (1000000 : ℤ)^2 * upper r a * upper r b := by
    let S := range r ×ˢ range r
    have fib := sum_fiberwise_of_maps_to (s:=S) (t:=range (2*r+1))
      (g:=fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [S, mem_product, mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*(1000000 : ℤ)^(2*r-(p.1+p.2)))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ S.filter (fun p : ℕ×ℕ => p.1+p.2=k),
        a p.1*b p.2*(1000000 : ℤ)^(2*r-(p.1+p.2)) := by
          apply sum_congr rfl
          intro k hk
          dsimp only [conv,diag]
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ S, a p.1*b p.2*(1000000 : ℤ)^(2*r-(p.1+p.2)) := fib
      _ = _ := by
        simp only [S, sum_product, upper, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have iBound := mem_range.mp hi
        have jBound := mem_range.mp hj
        rw [show 2*r-(j+i) = 2+(r-1-j)+(r-1-i) by omega, pow_add, pow_add]
        ring

  have geometric (r : ℕ) : ((1000000 : ℤ)-1)* (∑ i ∈ range r, (1000000 : ℤ)^i) = (1000000 : ℤ)^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring


  have upper_est {r : ℕ} {a : ℕ → ℤ} (ha : ∀ i < r, a i=0 ∨ a i=1) :
      999999 * upper r a ≤ (1000000 : ℤ)^r - 1 := by
    have h : upper r a ≤ ∑ k ∈ range r, (1000000 : ℤ)^k := by
      rw [←sum_range_reflect (fun k => (1000000 : ℤ)^k) r]
      apply sum_le_sum
      intro i hi
      rcases ha _ (mem_range.mp hi) with t|t <;> rw [t] <;> simp
    linarith only [geometric r,h]



  have closeSharp {r : ℕ} {a b : ℕ → ℤ} (rp : 0 < r) (c : ℕ)
      (ones : ∀ k < r, conv r a b k = 1) (zero : conv r a b r = 0)
      (nxt : conv r a b (r+1) ≤ c) (cap : ∀ t > r+1, conv r a b t ≤ 500000) :
      3*1000000*(777000*upper r a)*(858000*upper r b) + (1999999-2*(c:ℤ))*(1000000:ℤ)^r ≤
          2*1000000*((1000000:ℤ)^r)^2 := by
    have sums : (∑ k ∈ range r, conv r a b k * (1000000 : ℤ)^(2*r-k)) =
        ((1000000 : ℤ)^r*(1000000 : ℤ)) * (∑ k ∈ range r, (1000000 : ℤ)^k) := by
      rw [← sum_range_reflect (fun k => (1000000 : ℤ)^k) r, mul_sum]
      apply sum_congr rfl
      intro k hk
      have : k<r := mem_range.mp hk
      rw [ones k this,one_mul,show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
    have tail : (∑ k ∈ range (r-1), conv r a b (r+2+k) * (1000000 : ℤ)^(2*r-(r+2+k))) ≤
        500000 * ∑ k ∈ range (r-1), (1000000 : ℤ)^k := by
      rw [←sum_range_reflect (fun k => (1000000 : ℤ)^k) (r-1),mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [show 2*r-(r+2+k) = r-1-1-k by omega]
      have := cap (r+2+k) (by omega)
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have eq := reversed_product r a b
    rw [show 2*r+1=r+2+(r-1) by omega,sum_range_add,sum_range_succ,sum_range_succ,sums,
      zero,zero_mul,add_zero,show 2*r-(r+1)=r-1 by omega] at eq
    have z := mul_le_mul_of_nonneg_right nxt (show 0 ≤ (1000000 : ℤ)^(r-1) by positivity)
    have g := geometric (r-1)
    have w : (1000000 : ℤ)^r = (1000000 : ℤ)^(r-1)*(1000000 : ℤ) := by rw [←pow_succ,Nat.sub_add_cancel rp]
    have h := congrArg (fun v : ℤ => (1000000 : ℤ)^r*v) (geometric r)
    change (1000000 : ℤ)^r*(((1000000 : ℤ)-1)* ∑ k ∈ range r, (1000000 : ℤ)^k) = (1000000 : ℤ)^r*((1000000 : ℤ)^r-1) at h

    have w' := congrArg (fun t : ℤ => (c:ℤ)*t) w
    linarith only [eq,tail,z,g,w,w',h,show 0 ≤ (c:ℤ)*1000000^(r-1) by positivity]

  have finalSharp (W P Q X Y : ℤ) (c : ℕ) (wp : 1000000 ≤ W)
      (core : 3*1000000*P*Q + (1999999-2*(c:ℤ))*W ≤ 2*1000000*W^2)
      (up : 10000000*P ≤ 7770008*W) (uq : 10000000*Q ≤ 8580009*W)
      (lx : 0 ≤ X) (ly : 0 ≤ Y)
      (gap : 2574*X+2331*Y ≤ 1999991095-2000*(c:ℤ)) :
      3*(1000000*P+X+1)*(1000000*Q+Y+1)+3 ≤ 2*(1000000*W)^2 := by
    have s : X+1 + (Y+1) ≤ 860000 := by omega
    have small : 3*(X+1)*(Y+1)+3 ≤ 600000*W := by
      linarith only [sq_nonneg (X-Y),wp,
        mul_self_le_mul_self (by omega : 0 ≤ X+1+(Y+1)) s]
    linarith only [core,wp,mul_le_mul_of_nonneg_right up (by omega : 0 ≤ Y+1),
      mul_le_mul_of_nonneg_right uq (by omega : 0 ≤ X+1),
      mul_le_mul_of_nonneg_right gap (by omega : 0 ≤ W),
      mul_le_mul_of_nonneg_right s (by omega : 0 ≤ W),small,
      mul_le_mul_of_nonneg_right ly (by omega : 0 ≤ W)]

  have finishSharp {r : ℕ} {a b : ℕ → ℤ} (rp : 0 < r) (c : ℕ) (nxt : conv r a b (r+1) ≤ c) (cap : ∀ t > r+1, conv r a b t ≤ 500000)
      (ha : ∀ i < r, a i=0 ∨ a i=1) (hb : ∀ i < r, b i=0 ∨ b i=1)
      (ones : ∀ k < r, conv r a b k = 1) (zero : conv r a b r = 0)
      (X Y : ℤ) (lx : 0 ≤ X) (ly : 0 ≤ Y)
      (g : 2574*X+2331*Y ≤ 1999991095-2000*(c:ℤ)) :
      3*(1000000*(777000*upper r a)+X+1)*(1000000*(858000*upper r b)+Y+1)+3 ≤
      2*((1000000:ℤ)^(r+1))^2 := by
    have wp : (1000000:ℤ) ≤ 1000000^r := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 1000000) rp
    rw [pow_succ' (1000000:ℤ) r]
    exact finalSharp _ _ _ X Y c wp (closeSharp rp c ones zero nxt cap)
      (by linarith [upper_est ha]) (by linarith [upper_est hb]) lx ly g



  have bot {r : ℕ} {a b : ℕ → ℤ} (rp : 0 < r) (c : ℕ)
      (ones : ∀ k < r, conv r a b k = 1) (zero : conv r a b r = 0)
      (nxt : conv r a b (r+1) = c) (pos : ∀ t, 0 ≤ conv r a b t) :
      let W := (1000000:ℤ)^r
      2*1000000^2*W^2 - 2*1000000^2*W + 1999998*c*W ≤
        3*1000000^2*(777000*upper r a)*(858000*upper r b) := by
    have sums : (∑ k ∈ range r, conv r a b k * (1000000 : ℤ)^(2*r-k)) =
        ((1000000 : ℤ)^r*(1000000 : ℤ)) * (∑ k ∈ range r, (1000000 : ℤ)^k) := by
      rw [← sum_range_reflect (fun k => (1000000 : ℤ)^k) r, mul_sum]
      apply sum_congr rfl
      intro k hk
      have : k<r := mem_range.mp hk
      rw [ones k this,one_mul,show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
    have tail : 0 ≤ (∑ k ∈ range (r-1), conv r a b (r+2+k) * (1000000 : ℤ)^(2*r-(r+2+k))) :=
      sum_nonneg fun i _ => mul_nonneg (pos _) (by positivity)
    have eq := reversed_product r a b
    rw [show 2*r+1=r+2+(r-1) by omega,sum_range_add,sum_range_succ,sum_range_succ,sums,
      zero,zero_mul,add_zero,show 2*r-(r+1)=r-1 by omega] at eq
    rw [nxt] at eq
    have w : (1000000 : ℤ)^r = (1000000 : ℤ)^(r-1)*(1000000 : ℤ) := by rw [←pow_succ,Nat.sub_add_cancel rp]
    have h := congrArg (fun v : ℤ => (1000000 : ℤ)^r*v) (geometric r)
    change (1000000 : ℤ)^r*(((1000000 : ℤ)-1)* ∑ k ∈ range r, (1000000 : ℤ)^k) = (1000000 : ℤ)^r*((1000000 : ℤ)^r-1) at h

    have w' := congrArg (fun t : ℤ => (c:ℤ)*t) w
    linarith only [eq,tail,w',h]

  have score_limit (W P Q X Y : ℤ) (c : ℕ) (wp : 0 < W)
      (core : 2*1000000^2*W^2 - 2*1000000^2*W + 1999998*c*W ≤ 3*1000000^2*P*Q)
      (up : 777*W ≤ 1000*P) (uq : 858*W ≤ 1000*Q)
      (lx : 0 ≤ X) (ly : 0 ≤ Y)
      (front : 3*(1000000*P+X)*(1000000*Q+Y) < 2*(1000000*W)^2) :
      1000*(2574*X+2331*Y)+1999998*c < 2000000000000 := by
    by_contra! h
    linarith only [core,front,mul_nonneg lx ly,mul_le_mul_of_nonneg_right up ly,
      mul_le_mul_of_nonneg_right uq lx,mul_le_mul_of_nonneg_right h wp.le]


  let val (s : List ℕ) : ℤ := ((Nat.ofDigits (10:ℕ) s : ℕ) : ℤ)

  let m := R+1
  let x := fun i => ((s.drop (6*i)).take 6).reverse
  let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
  let v := fun w : List ℕ => ((Nat.ofDigits (10:ℕ) w : ℕ) : ℤ)
  have size (r : ℕ) (hr : r ≤ m) : 6*r ≤ s.length := by dsimp [m] at hr; omega
  have len (i : ℕ) (h : i < m) : (x i).length = 6 ∧ (y i).length = 6 := by
    have length := size (i+1) (by omega)
    simp only [x,y,List.length_reverse,List.length_take,List.length_drop]
    omega
  have valid (i : ℕ) (_ : i < m) :
      (∀ d ∈ x i, d < 10) ∧ (∀ d ∈ y i, d < 10) := by
    constructor
    · intro d hd
      exact small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  have rev (z : List ℕ) (hz : z.length=6) (sz : ∀ d ∈ z,d < 10) :
      (v z=0 → v z.reverse=0) ∧ (v z=777000 → v z.reverse=777) ∧
      (v z=858000 → v z.reverse=858) := by
    obtain ⟨z0,z7,z8⟩ := reversed_block_values z hz sz
    dsimp only [v]
    exact ⟨fun h => z0 (by exact_mod_cast h) ▸ (by decide),
      fun h => z7 (by exact_mod_cast h) ▸ (by decide),
      fun h => z8 (by exact_mod_cast h) ▸ (by decide)⟩
  have pow_eq (r : ℕ) : (1000000:ℤ)^r = (10:ℤ)^(6*r) := by rw [pow_mul]; norm_num
  have front (r : ℕ) (hr : r ≤ m) :
      3*(∑ i ∈ range r, v (x i)*(1000000:ℤ)^(r-1-i))*
        (∑ i ∈ range r, v (y i)*(1000000:ℤ)^(r-1-i)) < 2*((1000000:ℤ)^r)^2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    dsimp only [v,x,y]
    rw [high_fold s r h,high_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).1
  have back (r : ℕ) (hr : r ≤ m) :
      (1000000:ℤ)^r ∣ 3*(∑ i ∈ range r, v (x i).reverse*(1000000:ℤ)^i)*
        (∑ i ∈ range r, v (y i).reverse*(1000000:ℤ)^i)+2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    simp only [v,x,y,List.reverse_reverse]
    rw [low_fold s r h,low_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).2
  have pu (i : ℕ) (hi : i<R) :
      (v (x i)=0 ∨ v (x i)=777000) ∧ (v (y i)=0 ∨ v (y i)=858000) := by
    dsimp only [x,y,v]
    exact_mod_cast pure i hi
  have hd : (k,Nat.ofDigits 10 ((x R).reverse.take k).reverse,
       Nat.ofDigits 10 ((y R).reverse.take k).reverse) ∈ ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)) := by
    simp only [x,y,List.reverse_reverse]
    exact heads
  have rp' := rp
  have reverseVals := rev
  have pure := pu
  have heads := hd
  have hval : ∀ s, val s = ((Nat.ofDigits (10:ℕ) s : ℕ) : ℤ) := fun _ => rfl
  have base : val (x 0)=777000 ∧ val (y 0)=858000 := by
    have b0 := back 1 (by omega)
    simp only [sum_range_one,pow_zero,mul_one,pow_one] at b0
    have xx := (reverseVals _ (len 0 (by omega)).1 (valid 0 (by omega)).1).1
    have yy := (reverseVals _ (len 0 (by omega)).2 (valid 0 (by omega)).2).1
    obtain ⟨x0,y0⟩ := pure 0 rp'
    rcases x0 with hx|hx
    · rw [xx hx,mul_zero,zero_mul,zero_add] at b0
      exact absurd b0 (by decide)
    rcases y0 with hy|hy
    · rw [yy hy,mul_zero,zero_add] at b0
      exact absurd b0 (by decide)
    exact ⟨hx,hy⟩
  let B : ℤ := 1000000
  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2
  let low (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^i

  let flag (z value : ℤ) : ℤ := if z=value then 1 else 0

  have upper_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      upper r x = c*upper r a := by
    dsimp only [upper]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have low_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      low r x = c*low r a := by
    dsimp only [low]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have upper_next (r : ℕ) (a : ℕ → ℤ) :
      upper (r+1) a=B*upper r a+a r := by
    dsimp only [upper]
    rw [sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show r-i=(r-1-i)+1 by omega,pow_succ]
    ring

  have low_next (r : ℕ) (a : ℕ → ℤ) :
      low (r+1) a=low r a+B^r*a r := by simp [low,sum_range_succ,mul_comm]

  have lower_lead (r : ℕ) (a : ℕ → ℤ) (hr : 0 < r) (ha : a 0=1)
      (hn : ∀ i < r,0 ≤ a i) : B^r ≤ B * upper r a := by
    have mem : 0 ∈ range r := mem_range.mpr hr
    have t := single_le_sum (s:=range r) (f:=fun i => a i*B^(r-1-i))
      (fun i hi => mul_nonneg (hn i (mem_range.mp hi)) (by positivity)) mem
    change a 0*B^(r-1-0) ≤ upper r a at t
    simp only [ha,one_mul,Nat.sub_zero] at t
    have e : r=(r-1)+1 := by omega
    calc B^r = B * B^(r-1) := by
           conv_lhs => rw [e,pow_succ]
           rw [mul_comm]
         _ ≤ B * upper r a := mul_le_mul_of_nonneg_left t (by norm_num [B])

  have flag_repr (x rx s t : ℤ) (hs : s≠0) (casesX : x=0 ∨ x=s)
      (zero : x=0 → rx=0) (full : x=s → rx=t) :
      x=s*flag x s ∧ rx=t*flag x s := by
    rcases casesX with h|h
    · have z := zero h
      rw [h,z]
      simp [flag,Ne.symm hs]
    · have z := full h
      rw [h,z]
      simp [flag]

  have pair_repr {x y rx ry : ℤ} (casesX : x=0 ∨ x=777000) (casesY : y=0 ∨ y=858000)
      (xz : x=0 → rx=0) (xf : x=777000 → rx=777)
      (yz : y=0 → ry=0) (yf : y=858000 → ry=858) :
      x=777000*flag x 777000 ∧ y=858000*flag y 858000 ∧
        rx=777*flag x 777000 ∧ ry=858*flag y 858000 := by
    obtain ⟨a,b⟩ := flag_repr x rx 777000 777 (by decide) casesX xz xf
    obtain ⟨c,d⟩ := flag_repr y ry 858000 858 (by decide) casesY yz yf
    exact ⟨a,c,b,d⟩

  have flag_range (x s : ℤ) : flag x s=0 ∨ flag x s=1 := by unfold flag; split <;> simp

  have initial_one (a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1) :
      ∀ k < 1, hf 1 a b k=1 := by
    intro k hk
    have : k=0 := by omega
    subst k
    have seteq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
    dsimp only [hf]
    rw [seteq,sum_singleton]
    simp [ha,hb]
  let X := fun i => val (x i)
  let Y := fun i => val (y i)
  let RX := fun i => val (x i).reverse
  let RY := fun i => val (y i).reverse
  let a := fun i => flag (X i) 777000
  let b := fun i => flag (Y i) 858000
  have a0 : a 0=1 := by simp [a,flag,X,base.1]
  have b0 : b 0=1 := by simp [b,flag,Y,base.2]
  have posa (i : ℕ) : 0 ≤ a i := by dsimp only [a,flag]; split <;> decide
  have posb (i : ℕ) : 0 ≤ b i := by dsimp only [b,flag]; split <;> decide
  have classifyEntry (i : ℕ) (hi : i < m) (px : X i=0 ∨ X i=777000) (py : Y i=0 ∨ Y i=858000) :
      X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i := by
    obtain ⟨hx,hy⟩ := len i hi
    obtain ⟨ax,ay⟩ := valid i hi
    obtain ⟨x0,x7,_⟩ := reverseVals (x i) hx ax
    obtain ⟨y0,_,y8⟩ := reverseVals (y i) hy ay
    change (X i=0 → RX i=0) at x0
    change (X i=777000 → RX i=777) at x7
    change (Y i=0 → RY i=0) at y0
    change (Y i=858000 → RY i=858) at y8
    exact pair_repr px py x0 x7 y0 y8
  have pat (i : ℕ) (hi : i<R) := classifyEntry i (by omega) (pure i hi).1 (pure i hi).2
  have step (r : ℕ) (rp : 0<r) (rs : r ≤ R) (ones : ∀ k<r, hf r a b k=1) :
      let H := hf r a b r
      (H=0 ∨ H=1) ∧ (B ∣ 2574*RX r+2331*RY r+2*(1-H)) ∧
      2574*X r+2331*Y r ≤ (if H=0 then 2000000000 else 2000) ∧
      (H+a r+b r=1 → ∀ k<r+1, hf (r+1) a b k=1) := by
    have pattern (i : ℕ) (hi : i<r) := pat i (hi.trans_le rs)
    have rm : r+1 ≤ R+1 := by omega
    have ux := upper_scale r X a 777000 (fun i hi => (pattern i hi).1)
    have vy := upper_scale r Y b 858000 (fun i hi => (pattern i hi).2.1)
    have lx := low_scale r RX a 777 (fun i hi => (pattern i hi).2.2.1)
    have ly := low_scale r RY b 858 (fun i hi => (pattern i hi).2.2.2)
    have high := front (r+1) rm
    change 3*upper (r+1) X*upper (r+1) Y < 2*(B^(r+1))^2 at high
    rw [upper_next,upper_next,ux,vy,pow_succ' B r] at high
    have lowHyp := back (r+1) rm
    change B^(r+1) ∣ 3*low (r+1) RX*low (r+1) RY+2 at lowHyp
    rw [low_next,low_next,lx,ly] at lowHyp
    have ledA := lower_lead r a rp a0 (fun i _ => posa i)
    have ledB := lower_lead r b rp b0 (fun i _ => posb i)
    have left : 777*B^r ≤ 1000*(777000*upper r a) := by
      norm_num only [B] at ledA ⊢
      linarith only [ledA]
    have right : 858*B^r ≤ 1000*(858000*upper r b) := by
      norm_num only [B] at ledB ⊢
      linarith only [ledB]
    have xpos : 0 ≤ X r := by rw [show X r = val (x r) by rfl, hval]; exact Int.natCast_nonneg _
    have ypos : 0 ≤ Y r := by rw [show Y r = val (y r) by rfl, hval]; exact Int.natCast_nonneg _
    obtain ⟨casesH, mod, bound, extend⟩ := arithmetic_port r a b (RX r) (RY r) (X r) (Y r)
      (777000*upper r a) (858000*upper r b) rp a0 b0 (fun i _ => posa i) (fun i _ => posb i)
      ones lowHyp rfl rfl xpos ypos left right high
    exact ⟨casesH,mod,bound,extend⟩
  have inv : ∀ r, 0 < r → r ≤ R → ∀ k < r, hf r a b k=1 := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro _ rs
      by_cases z : r=0
      · subst r;exact initial_one a b a0 b0
      obtain ⟨ch,hlo,hhi,ext⟩ := step r (by omega) (by omega) (ih (by omega) (by omega))
      obtain ⟨ex,ey,er,es⟩ := pat r rs
      have ax : a r=0 ∨ a r=1 := flag_range _ _
      have by' : b r=0 ∨ b r=1 := flag_range _ _
      apply ext
      rw [er,es] at hlo
      rw [ex,ey] at hhi
      rcases ch with h|h <;> rcases ax with ax|ax <;> rcases by' with by'|by' <;> rw [h,ax,by'] at hlo hhi ⊢ <;> norm_num [B] at hlo <;> norm_num at hhi <;> norm_num
  have old := inv R rp' le_rfl
  obtain ⟨ch,hl,hb,_⟩ := step R rp' le_rfl old
  obtain ⟨ll,lr⟩ := len R (by omega)
  obtain ⟨vl,vr⟩ := valid R (by omega)
  have g := screen (x R).reverse (y R).reverse k (by simpa using ll) (by simpa using lr)
    (by simpa using vl) (by simpa using vr) heads ch hl (by simp only [List.reverse_reverse];exact hb)
  simp only [List.reverse_reverse] at g
  have ha : ∀ i < R, a i=0 ∨ a i=1 := fun i _ => flag_range (X i) 777000
  have hb : ∀ i < R, b i=0 ∨ b i=1 := fun i _ => flag_range (Y i) 858000
  let c := (support R a b (R+1)).card
  have cn : conv R a b (R+1) = c := count ha hb _
  have first : c < (R+1).primeFactorsList.length := firstLimit ha hb a0 b0 old rp g.1
  have score : 1000*(2574*X R+2331*Y R)+1999998*c < 2000000000000 := by
    have hi := front (R+1) le_rfl
    change 3*upper (R+1) X*upper (R+1) Y < 2*((1000000:ℤ)^(R+1))^2 at hi
    rw [upper_next,upper_next,upper_scale R X a 777000 (fun i hi => (pat i hi).1),
      upper_scale R Y b 858000 (fun i hi => (pat i hi).2.1),pow_succ' (1000000:ℤ) R] at hi
    have bot' := bot rp c old g.1 cn (fun t => by rw [count ha hb];exact Int.natCast_nonneg _)
    have pa := lower_lead R a rp a0 (fun i _ => posa i)
    have pb := lower_lead R b rp b0 (fun i _ => posb i)
    unfold B at pa pb
    exact score_limit _ _ _ _ _ c (by positivity) bot' (by linarith only [pa]) (by linarith only [pb])
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) hi
  have ca (n : ℕ) : (n:ℤ)=777000 ↔ n=777000 := by omega
  have cb (n : ℕ) : (n:ℤ)=858000 ↔ n=858000 := by omega
  have fix (t : ℕ) : (support R a b t).card =
    ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card := by
    simp [support,diag,filter_filter,a,b,flag,X,Y,val,x,y,ca,cb]
  dsimp only
  rw [←fix (R+1)]
  refine ⟨first,?_,?_,g.2⟩
  · change 1000*(2574*Nat.ofDigits 10 (x R)+2331*Nat.ofDigits 10 (y R))+1999998*c < 2000000000000
    dsimp only [X,Y,val] at score
    exact_mod_cast score
  by_cases many : ∃ t, R+1 < t ∧ 500000 < (support R a b t).card
  · obtain ⟨t,ht,hb'⟩ := many
    left
    refine ⟨?_,t,ht,by rwa [←fix]⟩
    by_contra! size
    exact (not_le.mpr hb') (limit 250000 ha hb a0 b0 old size t)
  right
  by_contra! bad
  have gap : 2574*X R+2331*Y R ≤ 1999991095-2000*(c:ℤ) := by
    change 2574*Nat.ofDigits 10 (x R)+2331*Nat.ofDigits 10 (y R)+2000*c ≤ 1999991095 at bad
    dsimp only [X,Y,val]
    omega
  push Not at many
  have cap : ∀ t > R+1, conv R a b t ≤ 500000 := by
    intro t ht
    rw [count ha hb]
    exact_mod_cast many t ht
  have bound : 3*(upper (R+1) X+1)*(upper (R+1) Y+1)+3 ≤ 2*(B^(R+1))^2 := by
    rw [upper_next,upper_next,upper_scale R X a 777000 (fun i hi => (pat i hi).1),
      upper_scale R Y b 858000 (fun i hi => (pat i hi).2.1)]
    exact finishSharp rp c cn.le cap ha hb old g.1 _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) gap
  have hrev : 6*(R+1) ≤ s.reverse.length := by simpa using rr
  dsimp only [upper, X, Y, val, B] at bound
  simp only [x,y] at bound
  rw [high_fold s _ rr,high_fold s.reverse _ hrev,pow_eq] at bound
  let j := 6*(R+1)
  let P := 10^(s.length-j)
  have ax := (OMA.R_oeis_a401895_R1_H3_R1_H1_R1.ends s small j rr).2.2
  have ay := (OMA.R_oeis_a401895_R1_H3_R1_H1_R1.ends s.reverse
    (fun d h => small d (List.mem_reverse.mp h)) j hrev).2.2
  rw [List.reverse_reverse,List.length_reverse] at ay
  have eq : 10^j*P = (10:ℕ)^s.length := by
    unfold P
    rw [←pow_add,Nat.add_sub_of_le rr]
  apply inadequate _ _ _ _ P (10^j) (by unfold P;positivity) ax ay _ _
  · exact_mod_cast bound
  · rw [eq,←pow_mul,Nat.mul_comm s.length]
    exact product

/-- A large overflow two or more places beyond the missing sum. -/
def H1 : Prop := ∀ (s : List ℕ) (R k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < R → 6*(R+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)) →
    let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
    let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
    let T := 2574*X+2331*Y
    let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
    (c < (R+1).primeFactorsList.length ∧ 1000*T+1999998*c < 2000000000000 ∧
      T+2000*c ≤ 1999991095 ∧ 2^250000 ≤ R ∧ ∃ t, R+1 < t ∧ 500000 < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- At least 946 first overflow pairs, hence at least 947 prime factors. -/
def H2 : Prop := ∀ (s : List ℕ) (R k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < R → 6*(R+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)) →
    let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
    let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
    let T := 2574*X+2331*Y
    let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
    (c < (R+1).primeFactorsList.length ∧ 1000*T+1999998*c < 2000000000000 ∧
      1999991095 < T+2000*c ∧ T ≤ 1998100000 ∧ 946 ≤ c) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- The two close heads with an intermediate deficit. -/
def H3 : Prop := ∀ (s : List ℕ) (R k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < R → 6*(R+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)) →
    let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
    let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
    let T := 2574*X+2331*Y
    let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
    (c < (R+1).primeFactorsList.length ∧ 1000*T+1999998*c < 2000000000000 ∧
      1999991095 < T+2000*c ∧ 1998100000 < T ∧ T < 1999989095 ∧ 2 ≤ c ∧ ((X/1000=4 ∧ Y/1000=852) ∨ (X/1000=774 ∧ Y/1000=2))) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- Six small-deficit pairs with at most five first overflow pairs. -/
def H4 : Prop := ∀ (s : List ℕ) (R k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < R → 6*(R+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)) →
    let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
    let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
    let T := 2574*X+2331*Y
    let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
    (c < (R+1).primeFactorsList.length ∧ 1000*T+1999998*c < 2000000000000 ∧
      1999991095 < T+2000*c ∧ 1999989095 ≤ T ∧ c ≤ 5 ∧ (X,Y) ∈ ([(4576,852947),(4573,852949),(4577,852943),(774576,2677),(774573,2679),(774577,2673)] : List (ℕ×ℕ))) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a401895_R1_H3_R1_H1_R1.H3 := by
  intro h₁ h₂ h₃ h₄ s R k sm rp rr len res pre next4 pure heads prod
  obtain ⟨fac,lo,alt,sieve⟩ := obstruction s R k sm rp rr pure heads prod
  let X := Nat.ofDigits 10 (((s.drop (6*R)).take 6).reverse)
  let Y := Nat.ofDigits 10 (((s.reverse.drop (6*R)).take 6).reverse)
  let T := 2574*X+2331*Y
  let c := ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=R+1 ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card
  change 1000*T+1999998*c < 2000000000000 at lo
  by_cases gap : 1999991095 < T+2000*c
  · by_cases wide : T ≤ 1998100000
    · exact h₂ s R k sm rp rr len res pre next4 pure heads
        ⟨fac,lo,gap,wide,show 946 ≤ c by omega⟩ prod
    obtain ⟨near,list⟩ := sieve (lt_of_not_ge wide)
    by_cases small : 1999989095 ≤ T
    · exact h₄ s R k sm rp rr len res pre next4 pure heads
        ⟨fac,lo,gap,small,show c ≤ 5 by omega,list small⟩ prod
    exact h₃ s R k sm rp rr len res pre next4 pure heads
      ⟨fac,lo,gap,lt_of_not_ge wide,lt_of_not_ge small,show 2 ≤ c by omega,near⟩ prod
  exact h₁ s R k sm rp rr len res pre next4 pure heads
    ⟨fac,lo,le_of_not_gt gap,alt.resolve_right gap⟩ prod

end OMA.R_oeis_a401895_R1_H3_R1_H1_R1_H3_R1
