import OMAReductions.R_mse_4941096_R4

/-!
# A finite strip certificate for sparse examples

Repeat the 2W rows around both cuts ±a together with the two weak orders of
distances to and from the origin. Take the second occurrence so far out
that every new boundary distance exceeds every old one on the same side. Each nonzero interior
vertex has both an incoming and an outgoing descent, for the respective
orders. All tests below use only a finite interval, including its halo.
The set S describes a proper closed subset of the finite residue graph.

The rank data are important. Merely requiring crossings in both directions
allows two disjoint lanes pointing opposite ways. To see the interpretation
of the order tests, sort the distinct ranks on the two boundaries together.
The corresponding ranks are separated by a constant number of places.
Space those places widely enough to insert the interior ranks in order.
The resulting ranks agree on consecutive copies up to a positive shift,
so repeated descent on either arm must return to the finite core.
The entire core, including the origin, is retained and locally checked.
-/

namespace OMA.R_mse_4941096_R4_H3_R1
open Finset OMA.S_mse_4941096
open scoped Classical

def H1 : Prop := ∀ (W a b : ℤ) (out : ℤ → Finset ℤ) (f g : ℤ → ℕ),
  4 ≤ W → W < a → a+2*W < b →
  (∃ u ∈ Ico (-a) a, (out u).card < W ∧
    (∀ x ∈ Ico (-b) b, (out u).card ≤ (out x).card) ∧
    ∀ y ∈ out u, ∃ z ∈ out u, z ∈ out y) →
  (∀ v ∈ Ico (-b-W) (b+W), ∀ w ∈ out v, v-W ≤ w ∧ w ≤ v+W) →
  (∀ v ∈ Ico (-b) b, 3 ≤ (out v).card ∧ v ∉ out v ∧
    (∀ w ∈ out v, v ∉ out w) ∧ (out v).card = (second out v).card ∧
    (v ≠ 0 → (∃ w ∈ out v, f w < f v) ∧ (∃ w ∈ Icc (v-W) (v+W), v ∈ out w ∧ g w < g v))) →
  (∀ s ∈ ({-1,1} : Finset ℤ), ∀ i ∈ Ico (-W) W, out (s*b+i) = (out (s*a+i)).image (· + (s*b-s*a))) →
  (∀ s ∈ ({-1,1} : Finset ℤ), ∀ r ∈ ({f,g} : Set (ℤ → ℕ)), ∀ i ∈ Ico (-W) W, ∀ j ∈ Ico (-W) W,
    (r (s*a+i) ≤ r (s*a+j) ↔ r (s*b+i) ≤ r (s*b+j)) ∧ r (s*a+i) < r (s*b+j)) →
  ∃ S : Finset ℤ, S.Nonempty ∧ S ⊂ Ico a b ∧
    ∀ v ∈ S, ∀ w ∈ out v, a+(w-a)%(b-a) ∈ S

def H2 : Prop := ∀ (W a b : ℤ) (out : ℤ → Finset ℤ) (f g : ℤ → ℕ),
  4 ≤ W → W < a → a+2*W < b →
  (∃ u ∈ Ico (-a) a, (out u).card < W ∧
    (∀ x ∈ Ico (-b) b, (out u).card ≤ (out x).card) ∧
    ∀ y ∈ out u, ∃ z ∈ out u, z ∈ out y) →
  (∀ v ∈ Ico (-b-W) (b+W), ∀ w ∈ out v, v-W ≤ w ∧ w ≤ v+W) →
  (∀ v ∈ Ico (-b) b, 3 ≤ (out v).card ∧ v ∉ out v ∧
    (∀ w ∈ out v, v ∉ out w) ∧ (out v).card = (second out v).card ∧
    (v ≠ 0 → (∃ w ∈ out v, f w < f v) ∧ (∃ w ∈ Icc (v-W) (v+W), v ∈ out w ∧ g w < g v))) →
  (∀ s ∈ ({-1,1} : Finset ℤ), ∀ i ∈ Ico (-W) W, out (s*b+i) = (out (s*a+i)).image (· + (s*b-s*a))) →
  (∀ s ∈ ({-1,1} : Finset ℤ), ∀ r ∈ ({f,g} : Set (ℤ → ℕ)), ∀ i ∈ Ico (-W) W, ∀ j ∈ Ico (-W) W,
    (r (s*a+i) ≤ r (s*a+j) ↔ r (s*b+i) ≤ r (s*b+j)) ∧ r (s*a+i) < r (s*b+j)) →
  ¬ ∃ S : Finset ℤ, S.Nonempty ∧ S ⊂ Ico a b ∧
    ∀ v ∈ S, ∀ w ∈ out v, a+(w-a)%(b-a) ∈ S

lemma ranks (W : ℤ) (_hw : 0 ≤ W) (R : ℤ → ℤ → Prop)
    (con : ∀ x, Relation.ReflTransGen R 0 x)
    (width : ∀ x y, R x y → |y| ≤ |x| + W) :
    ∃ d : ℤ → ℕ, (∀ v, |v| ≤ d v * W) ∧
      ∀ v, v ≠ 0 → ∃ u, R u v ∧ d u < d v := by
  let path (v : ℤ) (n : ℕ) := ∃ p : ℕ → ℤ, p 0 = 0 ∧ p n = v ∧ ∀ i < n, R (p i) (p (i+1))
  have ex (v : ℤ) : ∃ n, path v n := by
    induction con v with
    | refl => exact ⟨0,fun _ => 0,rfl,rfl,by simp⟩
    | @tail b c _ e ih =>
      obtain ⟨n,p,h0,hn,hp⟩ := ih
      refine ⟨n+1,fun i => if i ≤ n then p i else c,by simpa,by simp,?_⟩
      intro i hi
      by_cases h : i = n
      · subst i; simpa [hn]
      · simpa [show i ≤ n by omega,show i+1 ≤ n by omega] using hp i (by omega)
  refine ⟨fun v => Nat.find (ex v),?_,?_⟩
  · intro v
    obtain ⟨p,h0,hn,hp⟩ := Nat.find_spec (ex v)
    have b (i : ℕ) (hi : i ≤ Nat.find (ex v)) : |p i| ≤ i * W := by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        have := width _ _ (hp i hi)
        have := ih (by omega)
        rw [Nat.cast_succ,add_mul,one_mul]
        omega
    simpa [hn] using b _ le_rfl
  · intro v hv
    obtain ⟨p,h0,hn,hp⟩ := Nat.find_spec (ex v)
    dsimp only
    generalize Nat.find (ex v) = n at hn hp ⊢
    cases n with
    | zero => exact False.elim (hv (hn.symm.trans h0))
    | succ n =>
      refine ⟨p n,hn ▸ hp n (by omega),Nat.lt_succ_of_le (Nat.find_min' (ex (p n)) ?_)⟩
      exact ⟨p,h0,rfl,fun i hi => hp i (by omega)⟩

theorem main : H1 → H2 → OMA.R_mse_4941096_R4.H3 := by
  intro h1 h2 out hg W hw width _ v hmin hcycle h3 hsmall
  obtain ⟨loop,no,conn,_,tight⟩ := hg
  obtain ⟨g,bg,dg⟩ := ranks W (by omega) (fun x y => y ∈ out x)
    (conn 0) (by intro x y h; have := width x y h; rw [abs_le]; have := le_abs_self x; have := neg_le_abs x; omega)
  have rev (x : ℤ) : Relation.ReflTransGen (fun u v => u ∈ out v) 0 x := by
    have aux {a b : ℤ} (h : Relation.ReflTransGen (fun i j => j ∈ out i) a b) :
        Relation.ReflTransGen (fun i j => i ∈ out j) b a := by
      induction h with
      | refl => exact .refl
      | tail _ e ih => exact .head e ih
    exact aux (conn x 0)
  obtain ⟨f,bf,df⟩ := ranks W (by omega) (fun x y => x ∈ out y)
    rev (by intro x y h; have := width y x h; rw [abs_le]; have := le_abs_self x; have := neg_le_abs x; omega)
  let w : ℤ := W
  let I := Ico (-w) w
  let D := Icc (-w) w
  let pos (n : ℕ) : ℤ := n + w + 1 + v.natAbs
  let signs : Finset ℤ := {-1,1}
  let bits (n : ℕ) (s : ↥signs) (i : ↥I) (d : ↥D) := decide (s.val*pos n+i.val+d.val ∈ out (s.val*pos n+i.val))
  let ord (r : ℤ → ℕ) (n : ℕ) (s : ↥signs) (i j : ↥I) := decide (r (s.val*pos n+i.val) ≤ r (s.val*pos n+j.val))
  let color (n : ℕ) := (bits n,ord f n,ord g n)
  obtain ⟨c,inf⟩ := Finite.exists_infinite_fiber color
  obtain ⟨n,hn⟩ := inf.nonempty
  let a := pos n
  let M := ∑ x ∈ Icc (-a-w) (a+w), (f x + g x)
  obtain ⟨m,hm,ml⟩ : ∃ m ∈ color ⁻¹' {c}, n + 2*W + M*W < m := by
    by_contra! he
    exact (Set.infinite_coe_iff.mp inf) ((Set.finite_Iic (n+2*W+M*W)).subset (fun m hm => he m hm))
  let b := pos m
  have eq : color n = color m := (show color n = c from hn).trans (show color m = c from hm).symm
  have be : bits n = bits m := congrArg Prod.fst eq
  have fe : ord f n = ord f m := congrArg (fun x => x.2.1) eq
  have ge : ord g n = ord g m := congrArg (fun x => x.2.2) eq
  have hw' : 4 ≤ w := by dsimp [w]; omega
  have gap : a+2*w < b := by dsimp [a,b,pos,w]; omega
  have wa : w < a := by dsimp [a,pos]; omega
  have core : ∃ u ∈ Ico (-a) a, (out u).card < w ∧
      (∀ x ∈ Ico (-b) b, (out u).card ≤ (out x).card) ∧
      ∀ y ∈ out u, ∃ z ∈ out u, z ∈ out y := by
    exact ⟨v,mem_Ico.mpr (by dsimp [a,pos]; omega),by dsimp [w]; omega,fun x _ => hmin x,hcycle⟩
  have wide : ∀ x ∈ Ico (-b-w) (b+w), ∀ y ∈ out x, x-w ≤ y ∧ y ≤ x+w :=
    fun x _ y hy => width x y hy
  have rows (x : ℤ) (_hx : x ∈ Ico (-b) b) :
      3 ≤ (out x).card ∧ x ∉ out x ∧ (∀ y ∈ out x, x ∉ out y) ∧
      (out x).card = (second out x).card ∧ (x ≠ 0 → (∃ y ∈ out x, f y < f x) ∧
      (∃ y ∈ Icc (x-w) (x+w), x ∈ out y ∧ g y < g x)) := by
    refine ⟨h3.trans (hmin x),loop _,no _,tight _,?_⟩
    intro hpos
    obtain ⟨y,hy,hg⟩ := dg x hpos
    have hy' : x ∈ out y := hy
    have hwid : y-w ≤ x ∧ x ≤ y+w := width y x hy'
    exact ⟨df x hpos,y,mem_Icc.mpr (by omega),hy',hg⟩
  have same (s : ℤ) (hs : s ∈ signs) (i : ℤ) (hi : i ∈ I) : out (s*b+i) = (out (s*a+i)).image (· + (s*b-s*a)) := by
    have mem (d : ℤ) (hd : d ∈ D) : s*a+i+d ∈ out (s*a+i) ↔ s*b+i+d ∈ out (s*b+i) := by
      have e := congrFun (congrFun (congrFun be ⟨s,hs⟩) ⟨i,hi⟩) ⟨d,hd⟩
      simpa only [bits,decide_eq_decide] using e
    ext y
    constructor
    · intro hy
      have hy' : s*b+i-w ≤ y ∧ y ≤ s*b+i+w := width _ _ hy
      have h := (mem (y-(s*b+i)) (mem_Icc.mpr (by omega))).mpr (by simpa using hy)
      exact mem_image.mpr ⟨_,h,by omega⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hx' : s*a+i-w ≤ x ∧ x ≤ s*a+i+w := width _ _ hx
      have h := (mem (x-(s*a+i)) (mem_Icc.mpr (by omega))).mp (by simpa using hx)
      rwa [show x+(s*b-s*a)=s*b+i+(x-(s*a+i)) by omega]
  have orders (s : ℤ) (hs : s ∈ signs) (r : ℤ → ℕ) (hr : r ∈ ({f,g} : Set (ℤ → ℕ))) (i : ℤ) (hi : i ∈ I)
      (j : ℤ) (hj : j ∈ I) :
      (r (s*a+i) ≤ r (s*a+j) ↔ r (s*b+i) ≤ r (s*b+j)) ∧ r (s*a+i) < r (s*b+j) := by
    have ee : ord r n = ord r m := by rcases hr with rfl | hr; exact fe; obtain rfl : r = g := hr; exact ge
    constructor
    · have e := congrFun (congrFun (congrFun ee ⟨s,hs⟩) ⟨i,hi⟩) ⟨j,hj⟩
      simpa only [ord,decide_eq_decide] using e
    · have sumle : f (s*a+i) + g (s*a+i) ≤ M := by
        apply single_le_sum (f := fun z => f z + g z) (fun _ _ => Nat.zero_le _)
        have := mem_Ico.mp hi
        simp only [signs,mem_insert,mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp only [neg_one_mul,one_mul,mem_Icc] <;> omega
      have rle : r (s*a+i) ≤ M := by
        rcases hr with h | h
        · rw [show r = f from h]; omega
        · rw [show r = g from h]; omega
      have rb : |s*b+j| ≤ r (s*b+j)*w := by
        rcases hr with h | h
        · rw [show r = f from h]; exact bf _
        · rw [show r = g from h]; exact bg _
      by_contra! bad
      have k := Nat.mul_le_mul_right W (bad.trans rle)
      have jlo := mem_Ico.mp hj
      dsimp [b,pos,w] at rb jlo k
      rw [← Nat.cast_mul, abs_le] at rb
      simp only [signs,mem_insert,mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp only [neg_one_mul,one_mul] at rb k <;> omega
  exact h2 w a b out f g hw' wa gap core wide rows same orders
    (h1 w a b out f g hw' wa gap core wide rows same orders)

end OMA.R_mse_4941096_R4_H3_R1
