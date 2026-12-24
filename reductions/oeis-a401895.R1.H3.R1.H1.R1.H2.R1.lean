import OMAReductions.R_oeis_a401895_R1_H3_R1_H1_R1

-- Reduction oeis-a401895.R1.H3.R1.H1.R1.H2.R1 of step oeis-a401895.R1.H3.R1.H1.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a401895_R1_H3_R1_H1_R1_H2_R1


/-!
# A logarithmic bound for the overflow in six-digit block multiplication

This builds on my short-length solution (receipt 90478) and the parent
reduction. I reuse the block folds, port lemmas and prefix induction
from that reduction. The new ingredient is logarithmic, a bound on the
multiplicity of every sum beyond a uniquely tiled initial interval.

If two supports represent every integer below R exactly once, put the
one containing 1 first. Let m be the first positive member of the other.
It is at least 2. In every full m-block ending strictly before R, the
first support fills that block or misses it, and the second can only
meet the block at its start. If a block were first split at a positive
offset, the next boundary would have two representations. Discard the
last incomplete block on either side, costing at most two pairs per
diagonal. Divide by m and repeat. Thus R < 2^d gives at most 2d pairs
on any diagonal.

The three types of exceptional prefix leave different amounts of space
for this overflow. For each type the product forces both a very large
index of first departure and a diagonal after it with many representations.
The remaining hypotheses concern only those sparse structural obstructions.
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


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma obstruction (s : List ℕ) (R k d : ℕ) (tier : (k=1 ∧ d=79000) ∨ (k=2 ∧ d=7500) ∨ (k=3 ∧ d=457))
    (small : ∀ d ∈ s, d < 10) (rp : 0 < R) (rr : 6*(R+1) ≤ s.length)
    (pure : ∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000))
    (heads : (k,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)))
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length)) :
    2^d ≤ R ∧ ∃ t : ℕ, R < t ∧
      2*d < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card := by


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


  have limit {r : ℕ} {a b : ℕ → ℤ}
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
      rcases ha _ (mem_range.mp hi) with t|t <;> rw [t] <;> simp <;> positivity
    linarith only [geometric r,h]


  have close {r : ℕ} {a b : ℕ → ℤ}
      (ones : ∀ k < r, conv r a b k = 1) (zero : conv r a b r = 0)
      (cap : ∀ t > r, conv r a b t ≤ 2*(d:ℤ)) :
      3*1000000*(777000*upper r a)*(858000*upper r b) + (2000000-4*(d:ℤ))*(1000000:ℤ)^r ≤
          2*1000000*((1000000:ℤ)^r)^2 := by
    have sums : (∑ k ∈ range r, conv r a b k * (1000000 : ℤ)^(2*r-k)) =
        ((1000000 : ℤ)^r*(1000000 : ℤ)) * (∑ k ∈ range r, (1000000 : ℤ)^k) := by
      rw [← sum_range_reflect (fun k => (1000000 : ℤ)^k) r, mul_sum]
      apply sum_congr rfl
      intro k hk
      have : k<r := mem_range.mp hk
      rw [ones k this,one_mul,show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
    have tail : (∑ k ∈ range r, conv r a b (r+1+k) * (1000000:ℤ)^(2*r-(r+1+k))) ≤
        (2*(d:ℤ)) * ∑ k ∈ range r, (1000000:ℤ)^k := by
      rw [←sum_range_reflect (fun k => (1000000:ℤ)^k) r,mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [show 2*r-(r+1+k) = r-1-k by omega]
      exact mul_le_mul_of_nonneg_right (cap _ (by omega)) (by positivity)
    have eq := reversed_product r a b
    rw [show 2*r+1=r+1+r by omega,sum_range_add,sum_range_succ,sums,zero,zero_mul,add_zero] at eq
    have g := congrArg (fun v : ℤ => (d:ℤ)*v) (geometric r)
    have h := congrArg (fun v : ℤ => (1000000:ℤ)^r*v) (geometric r)
    skip
    linarith only [eq,tail,g,h,Int.natCast_nonneg d]



  let val (s : List ℕ) : ℤ := ((Nat.ofDigits (10:ℕ) s : ℕ) : ℤ)

  have firstFour (s : List ℕ) (hs : s.length = 6) (sm : ∀ d ∈ s, d < 10)
      (a b c : ℕ) (lo : s.take 3 = [a,b,c]) :
      ∃ d : ℕ, d < 10 ∧
        (10000:ℤ) ∣ val s - (a+10*b+100*c+1000*(d:ℤ)) ∧
        val s.reverse + 1 ≤ (1000*(a:ℤ)+100*b+10*c+d+1)*100 := by
    obtain ⟨d,u,e⟩ := List.exists_cons_of_ne_nil (show s.drop 3 ≠ [] by
      intro h;have := congrArg List.length h;simp [hs] at this)
    have dl := sm d (List.mem_of_mem_drop (i:=3) (by simp [e]))
    have de : s = [a,b,c,d] ++ u := by
      have t := List.take_append_drop 3 s
      rw [lo,e] at t
      exact t.symm
    have up := (ends s sm 4 (by omega)).2.2
    rw [hs] at up
    rw [de] at up ⊢
    refine ⟨d,dl,?_,?_⟩
    · unfold val
      rw [Nat.ofDigits_append]
      simp only [Nat.ofDigits_cons,Nat.ofDigits_nil,List.length_cons,List.length_nil]
      push_cast
      exact ⟨(Nat.ofDigits (10:ℤ) u),by ring⟩
    · have eq : Nat.ofDigits (10:ℕ) (List.take 4 ([a,b,c,d] ++ u)).reverse =
            (d+10*(c+10*(b+10*a)) : ℕ) := by
        change Nat.ofDigits 10 [d,c,b,a] = _
        simp [Nat.ofDigits_cons]
      rw [eq,show (10:ℕ)^(6-4)=100 by decide] at up
      unfold val
      omega

  let seedList : List (ℕ×ℕ×ℕ) :=
    [(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)]

  have gap (x y : List ℕ) (hx : x.length = 6) (hy : y.length = 6)
      (sx : ∀ d ∈ x,d<10) (sy : ∀ d ∈ y,d<10)
      (heads : (k,Nat.ofDigits 10 (x.take k).reverse,Nat.ofDigits 10 (y.take k).reverse) ∈ seedList)
      {H : ℤ} (casesH : H=0 ∨ H=1)
      (lo : (1000000:ℤ) ∣ 2574*val x+2331*val y+2*(1-H))
      (hi : 2574*val x.reverse+2331*val y.reverse ≤ if H=0 then 2000000000 else 2000) :
      H=0 ∧ 2574*(val x.reverse+1)+2331*(val y.reverse+1) ≤ 1999990000-4000*(d:ℤ) := by
    have dd := tier
    simp only [seedList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at heads
    have kl : k ≤ 3 := by omega
    have p := (ends x sx k (by omega)).2
    have q := (ends y sy k (by omega)).2
    rw [hx] at p
    rw [hy] at q
    unfold val at *
    rcases heads with ⟨rfl,l,r⟩|⟨rfl,l,r⟩|⟨rfl,l,r⟩|⟨rfl,l,r⟩|⟨rfl,l,r⟩|⟨rfl,l,r⟩ <;>
      rw [l] at p <;> rw [r] at q <;> norm_num at p q
    all_goals try solve | split_ifs at hi <;> omega
    have h : H=0 := by split_ifs at hi <;> omega
    have hx3 : (x.take 3).reverse = [1,7,7] :=
      Nat.ofDigits_inj_of_len_eq (by decide : 1<10) (by simp [hx])
        (fun _ ht => sx _ (List.mem_of_mem_take (List.mem_reverse.mp ht))) (by simp) l
    have hy3 : (y.take 3).reverse = [4,0,0] :=
      Nat.ofDigits_inj_of_len_eq (by decide : 1<10) (by simp [hy])
        (fun _ ht => sy _ (List.mem_of_mem_take (List.mem_reverse.mp ht))) (by simp) r
    obtain ⟨a,ha,la,ua⟩ := firstFour x hx sx 7 7 1 (by rw [←List.reverse_reverse (x.take 3),hx3];rfl)
    obtain ⟨b,hb,lb,ub⟩ := firstFour y hy sy 0 0 4 (by rw [←List.reverse_reverse (y.take 3),hy3];rfl)
    have c : (10000:ℤ) ∣ 2574*(177+1000*(a:ℤ))+2331*(400+1000*(b:ℤ))+2 := by
      obtain ⟨u,hu⟩ := la
      obtain ⟨v,hv⟩ := lb
      obtain ⟨w,hw⟩ := lo
      unfold val at *
      refine ⟨100*w-2574*u-2331*v,?_⟩
      omega
    have tab : ∀ i j : Fin 10,
        (10000:ℤ) ∣ 2574*(177+1000*(i.val:ℤ))+2331*(400+1000*(j.val:ℤ))+2 →
        2574*((7710+(i.val:ℤ)+1)*100)+2331*((40+(j.val:ℤ)+1)*100) ≤ 1998160000 := by decide
    have bd := tab ⟨a,ha⟩ ⟨b,hb⟩ c
    dsimp only at bd
    try unfold val at ua ub
    exact ⟨h,by omega⟩

  have final_gap (W P Q X Y : ℤ) (wp : 1000000 ≤ W)
      (core : 3*1000000*P*Q + (2000000-4*(d:ℤ))*W ≤ 2*1000000*W^2)
      (up : 1000000*P ≤ 777002*W) (uq : 1000000*Q ≤ 858002*W)
      (lx : 0 ≤ X) (ly : 0 ≤ Y)
      (gap : 2574*(X+1)+2331*(Y+1) ≤ 1999990000-4000*(d:ℤ)) :
      3*(1000000*P+X+1)*(1000000*Q+Y+1)+3 ≤ 2*(1000000*W)^2 := by
    have a : X+1 ≤ W := by omega
    have s : X+1 + (Y+1) ≤ 1000000 := by omega
    have small : Y+1 ≤ 1000000 := by omega
    linarith only [core,wp,mul_le_mul_of_nonneg_right up (by omega : 0 ≤ Y+1),
      mul_le_mul_of_nonneg_right uq (by omega : 0 ≤ X+1),
      mul_le_mul_of_nonneg_right gap (by omega : 0 ≤ W),
      mul_le_mul_of_nonneg_right s (by omega : 0 ≤ W),
      mul_le_mul a small (by omega) (by omega)]

  have upper_finish {r : ℕ} {a b : ℕ → ℤ} (rp : 0 < r) (cap : ∀ t > r, conv r a b t ≤ 2*(d:ℤ))
      (ha : ∀ i < r, a i=0 ∨ a i=1) (hb : ∀ i < r, b i=0 ∨ b i=1)
      (ones : ∀ k < r, conv r a b k = 1) (zero : conv r a b r = 0)
      (X Y : ℤ) (lx : 0 ≤ X) (ly : 0 ≤ Y)
      (g : 2574*(X+1)+2331*(Y+1) ≤ 1999990000-4000*(d:ℤ)) :
      3*(1000000*(777000*upper r a)+X+1)*(1000000*(858000*upper r b)+Y+1)+3 ≤
      2*((1000000:ℤ)^(r+1))^2 := by
    have wp : (1000000:ℤ) ≤ 1000000^r := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 1000000) rp
    rw [pow_succ' (1000000:ℤ) r]
    exact final_gap _ _ _ X Y wp (close ones zero cap)
      (by linarith [upper_est ha]) (by linarith [upper_est hb]) lx ly g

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
       Nat.ofDigits 10 ((y R).reverse.take k).reverse) ∈ seedList := by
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
  have g := gap (x R).reverse (y R).reverse (by simpa using ll) (by simpa using lr)
    (by simpa using vl) (by simpa using vr) heads ch hl (by simp only [List.reverse_reverse];exact hb)
  simp only [List.reverse_reverse] at g

  have ha : ∀ i < R, a i=0 ∨ a i=1 := fun i _ => flag_range (X i) 777000
  have hb : ∀ i < R, b i=0 ∨ b i=1 := fun i _ => flag_range (Y i) 858000
  have many : ∃ t, R < t ∧ 2*d < (support R a b t).card := by
    by_contra! h
    have cap : ∀ t > R, conv R a b t ≤ 2*(d:ℤ) := by
      intro t ht
      rw [count ha hb]
      exact_mod_cast h t ht
    have bound : 3*(upper (R+1) X+1)*(upper (R+1) Y+1)+3 ≤ 2*(B^(R+1))^2 := by
      rw [upper_next,upper_next,upper_scale R X a 777000 (fun i hi => (pat i hi).1),
        upper_scale R Y b 858000 (fun i hi => (pat i hi).2.1)]
      exact upper_finish rp' cap ha hb old g.1 _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) g.2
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

  obtain ⟨t,ht,hbig⟩ := many
  refine ⟨?_,t,ht,?_⟩
  · by_contra! size
    exact (not_le.mpr hbig) (limit ha hb a0 b0 old size t)
  · have ca (n : ℕ) : (n:ℤ)=777000 ↔ n=777000 := by omega
    have cb (n : ℕ) : (n:ℤ)=858000 ↔ n=858000 := by omega
    simpa [support,diag,filter_filter,a,b,flag,X,Y,val,x,y,ca,cb] using hbig

/-- The 1-digit departure case requires more than 158000 pairs. -/
def H1 : Prop := ∀ (s : List ℕ) (R : ℕ),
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
    (1,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take 1).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take 1).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    (2^79000 ≤ R ∧ ∃ t : ℕ, R < t ∧
      2*79000 < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- The 2-digit departure case requires more than 15000 pairs. -/
def H2 : Prop := ∀ (s : List ℕ) (R : ℕ),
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
    (2,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take 2).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take 2).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    (2^7500 ≤ R ∧ ∃ t : ℕ, R < t ∧
      2*7500 < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- The 3-digit departure case requires more than 914 pairs. -/
def H3 : Prop := ∀ (s : List ℕ) (R : ℕ),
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
    (3,Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take 3).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take 3).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    (2^457 ≤ R ∧ ∃ t : ℕ, R < t ∧
      2*457 < ((range R ×ˢ range R).filter fun p =>
        p.1+p.2=t ∧
        Nat.ofDigits 10 (((s.drop (6*p.1)).take 6).reverse) = 777000 ∧
        Nat.ofDigits 10 (((s.reverse.drop (6*p.2)).take 6).reverse) = 858000).card) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401895_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 s R k sm rp rr len res _ pre next4 pure heads prod
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at heads
    omega
  rcases cases with rfl|rfl|rfl
  · exact h1 s R sm rp rr len res pre next4 pure heads
      (obstruction s R 1 79000 (by decide) sm rp rr pure heads prod) prod
  · exact h2 s R sm rp rr len res pre next4 pure heads
      (obstruction s R 2 7500 (by decide) sm rp rr pure heads prod) prod
  · exact h3 s R sm rp rr len res pre next4 pure heads
      (obstruction s R 3 457 (by decide) sm rp rr pure heads prod) prod

end OMA.R_oeis_a401895_R1_H3_R1_H1_R1_H2_R1
