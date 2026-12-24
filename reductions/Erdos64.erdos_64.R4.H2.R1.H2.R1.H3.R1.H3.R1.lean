import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1
import Mathlib

/-
Erdős 64. Eliminate the case of a single 11-cycle vertex set through each vertex.

The blocks are induced by parity and transitivity. The third edges form a
canonical matching. If a block sends two edges to the same block, primeness
and the block rotations force a linear matching of two polygons. This
already gives a cycle of length 4, 8 or 16.

Otherwise the graph on blocks is simple. A triangle sweeps out a fan under
a rotation of the central polygon. With no triangle, we can choose signs
of the periodic turns 1, 4, 2, 5 to avoid the last five blocks. Take a
shortest return. Switching to complementary arcs independently adds
9, 3, 7 or 1 to the length. These gains fill an interval for long returns.
The small arithmetic tables concern only local turn parameters.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1

open SimpleGraph Function Fin.NatCast

namespace Eleven

variable {V : Type} {G : SimpleGraph V}

/-- Once each turn occurs twice, the four independent gains fill a whole interval. -/
lemma gains (a b c d w : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h : w ≤ 9*a+3*b+7*c+d) :
    ∃ i j k m : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ m ≤ d ∧ w = 9*i+3*j+7*k+m := by
  let i := min a (w/9)
  have hi : 9*i ≤ w ∧ w ≤ 9*i+3*b+7*c+d := by unfold i; omega
  let k := min c ((w-9*i)/7)
  have hk : 9*i+7*k ≤ w ∧ w ≤ 9*i+7*k+3*b+d := by unfold k; omega
  let j := min b ((w-9*i-7*k)/3)
  exact ⟨i,j,k,w-(9*i+3*j+7*k), min_le_left _ _,min_le_left _ _,min_le_left _ _,
    by unfold j; omega,by unfold j; omega⟩

/- Count the complete turns since the closing block in the order 1,4,2,5.
The two alternating classes differ in size by at most one. -/
set_option maxHeartbeats 4000000 in
lemma select_length (a b c d q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 5)
    (n : 5 ≤ a+b+c+d) (alt : b+d ≤ a+c+1)
    (ha : 4*a ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*a+3)
    (hb : 4*b ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*b+3)
    (hc : 4*c ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*c+3)
    (hd : 4*d ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*d+3) :
    ∃ i j k m l e : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ m ≤ d ∧
      (l = q+1 ∨ l = 12-q) ∧ 2 ≤ e ∧
      2*a+5*b+3*c+6*d+9*i+3*j+7*k+m+l = 2^e := by
  by_cases large : 8 ≤ a+b+c+d
  · let u := 2*a+5*b+3*c+6*d+(q+1)
    have dyad : ∃ e : ℕ, 2 ≤ e ∧ u ≤ 2^e ∧ 2^e ≤ u+(9*a+3*b+7*c+d) := by
      by_cases medium : a+b+c+d < 12
      · exact ⟨6, by decide, by unfold u; omega, by unfold u; omega⟩
      obtain ⟨e,le,lt⟩ := exists_nat_pow_near (by unfold u; omega : 1 ≤ u) (by decide : 1 < (2:ℕ))
      rw [pow_succ] at lt
      have ep : 1 ≤ e := by
        by_contra! hz
        rw [show e = 0 by omega,pow_zero] at lt
        unfold u at lt
        omega
      have wide : u ≤ 9*a+3*b+7*c+d := by unfold u; omega
      exact ⟨e+1,by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
    obtain ⟨e,he,hlo,hhi⟩ := dyad
    obtain ⟨i,j,k,m,hi,hj,hk,hm,eq⟩ :=
      gains a b c d (2^e-u) (by omega) (by omega) (by omega) (by omega)
    refine ⟨i,j,k,m,q+1,e,hi,hj,hk,hm,Or.inl rfl,he,?_⟩
    unfold u at *
    omega
  · have check : ∀ A B C D : Fin 3, ∀ Q : Fin 6,
        1 ≤ A.val → 1 ≤ B.val → 1 ≤ C.val → 1 ≤ D.val → 1 ≤ Q.val →
        5 ≤ A.val+B.val+C.val+D.val → B.val+D.val ≤ A.val+C.val+1 →
        ∃ i j k m : Fin 3, i.val ≤ A.val ∧ j.val ≤ B.val ∧ k.val ≤ C.val ∧ m.val ≤ D.val ∧
          (let U := 2*A.val+5*B.val+3*C.val+6*D.val+9*i.val+3*j.val+7*k.val+m.val
           U+(Q.val+1) = 32 ∨ U+(12-Q.val) = 32 ∨ U+(Q.val+1) = 64 ∨ U+(12-Q.val) = 64) := by
      decide +kernel
    obtain ⟨i,j,k,m,hi,hj,hk,hm,h⟩ := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
      ⟨d,by omega⟩ ⟨q,by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hq n alt
    rcases h with h|h|h|h
    · exact ⟨_,_,_,_,_,5,hi,hj,hk,hm,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,_,5,hi,hj,hk,hm,Or.inr rfl,by decide,h⟩
    · exact ⟨_,_,_,_,_,6,hi,hj,hk,hm,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,_,6,hi,hj,hk,hm,Or.inr rfl,by decide,h⟩

/-- Totals and alternating totals of four periodic counters. -/
lemma counters (x : ℕ) :
    (x+4)/4 + (x+3)/4 + (x+2)/4 + (x+1)/4 = x+1 ∧
    (x+3)/4 + (x+1)/4 ≤ (x+4)/4 + (x+2)/4 ∧
    (x+4)/4 + (x+2)/4 ≤ (x+3)/4 + (x+1)/4 + 1 := by
  rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with h|h|h|h <;>
    constructor <;> try constructor
  all_goals omega

lemma balance (s n a b c d : ℕ) (hn : 5 ≤ n)
    (ha : a + (s+4)/4 = (s+n+4)/4) (hb : b + (s+3)/4 = (s+n+3)/4)
    (hc : c + (s+2)/4 = (s+n+2)/4) (hd : d + (s+1)/4 = (s+n+1)/4) :
    5 ≤ a+b+c+d ∧ b+d ≤ a+c+1 ∧
    (4*a ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*a+3) ∧
    (4*b ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*b+3) ∧
    (4*c ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*c+3) ∧
    (4*d ≤ a+b+c+d+3 ∧ a+b+c+d ≤ 4*d+3) := by
  obtain ⟨h,i,j⟩ := counters s
  obtain ⟨h',i',j'⟩ := counters (s+n)
  have total : a+b+c+d = n := by omega
  rw [total]
  exact ⟨hn, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/- A fan of at most five triangles. The hub turns by (n+1)a and the rim
turns by b, then n copies of b-c, then -c. Signs select complementary arcs. -/
set_option maxHeartbeats 5000000 in
lemma fan_lengths : ∀ a b c : Fin 11, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ c →
    ∃ n : Fin 5, ∃ x y z : Bool, ∃ j : Fin 5, j.val ≤ n.val ∧
      (let r := ((n.val : Fin 11)+1)*a
       let len := ((if x then r else -r).val+1) +
         ((if y then b else -b).val+1) +
         (n.val-j.val)*((b-c).val+1) + j.val*((c-b).val+1) +
         ((if z then c else -c).val+1)
       len = 16 ∨ len = 32 ∨ len = 64) := by decide +kernel

section Segments

/- A segment is counted by vertices. The ambient set is just an upper bound on
its support, so it can be enlarged without changing the endpoints. -/
variable {Segment : Set V → V → V → ℕ → Prop}
  (spec : ∀ (S : Set V) (x y : V) (n : ℕ), Segment S x y n ↔
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

include spec

variable {S T : Set V} {x y z w : V} {m n : ℕ}

lemma joinSegments (p : Segment S x y m) (q : Segment T z w n)
    (hd : Disjoint S T) (e : G.Adj y z) :
    Segment (S ∪ T) x w (m+n) := by
  obtain ⟨hm, f, hx, hy, hf, fi, fa⟩ := (spec _ _ _ _).mp p
  obtain ⟨hn, g, hz, hw, hg, gi, ga⟩ := (spec _ _ _ _).mp q
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun i => if i < m then f i else g (i-m), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hm] using hx
  · simpa [show ¬ m+n-1 < m by omega, show m+n-1-m = n-1 by omega] using hw
  · intro i hi
    dsimp only
    split
    · exact Or.inl (hf _ ‹_›)
    · exact Or.inr (hg _ (by omega))
  · intro i j hi hj he
    have sep := Set.disjoint_left.mp hd
    dsimp only at he
    split at he <;> split at he
    · exact fi _ _ (by omega) (by omega) he
    · exact (sep (hf i (by omega)) (he.symm ▸ hg (j-m) (by omega))).elim
    · exact (sep (hf j (by omega)) (he ▸ hg (i-m) (by omega))).elim
    · have := gi _ _ (by omega) (by omega) he
      omega
  · intro i hi
    dsimp only
    split <;> split
    · exact fa _ (by omega)
    · rw [show i=m-1 by omega, show m-1+1-m=0 by omega, hy, hz]
      exact e
    · omega
    · rw [show i+1-m=i-m+1 by omega]
      exact ga _ (by omega)

lemma finishSegment (p : Segment S x y n) (hn : 3 ≤ n) (e : G.Adj y x) :
    ∃ c : (cycleGraph n).Copy G, x ∈ Set.range c ∧ y ∈ Set.range c := by
  obtain ⟨_, f, hx, hy, _, fi, fa⟩ := (spec _ _ _ _).mp p
  have : NeZero n := ⟨by omega⟩
  have step (a b : Fin n) (h : (b-a).val = 1) : G.Adj (f a.val) (f b.val) := by
    have he : b = a + (⟨1, by omega⟩ : Fin n) := eq_add_of_sub_eq' (show b-a = (⟨1, by omega⟩ : Fin n) from Fin.ext h)
    rw [he, Fin.val_add]
    change G.Adj _ (f ((a.val + 1) % n))
    by_cases lt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt lt]
      exact fa _ lt
    · rw [show a.val + 1 = n by omega, Nat.mod_self, show a.val = n-1 by omega, hy, hx]
      exact e
  refine ⟨⟨⟨fun i => f i.val, ?_⟩, ?_⟩, ⟨⟨0, by omega⟩, hx⟩, ⟨⟨n-1, by omega⟩, hy⟩⟩
  · intro a b hab
    exact (cycleGraph_adj'.mp hab).elim (fun h => (step b a h).symm) (step a b)
  · exact fun a b h => Fin.ext (fi _ _ a.isLt b.isLt h)

/-- The two routes through a polygon between prescribed ports. -/
lemma forward (c : (cycleGraph 11).Copy G) (i : Fin 11) (d : ℕ) (hd : d < 11) :
    Segment (Set.range c) (c i) (c (i+(d : Fin 11))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i+(j : Fin 11)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (add_left_cancel (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 11),
      Nat.mod_eq_of_lt (by omega : k < 11)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    right
    push_cast
    rw [← add_assoc, add_sub_cancel_left]

lemma backward (c : (cycleGraph 11).Copy G) (i : Fin 11) (d : ℕ) (hd : d < 11) :
    Segment (Set.range c) (c i) (c (i-(d : Fin 11))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i-(j : Fin 11)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (sub_right_inj.mp (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 11),
      Nat.mod_eq_of_lt (by omega : k < 11)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    left
    push_cast
    rw [← sub_sub, sub_sub_cancel]

lemma routes (c : (cycleGraph 11).Copy G) {u v : V}
    (hu : u ∈ Set.range c) (hv : v ∈ Set.range c) :
    ∃ d : ℕ, d ≤ 5 ∧ (d = 0 → u = v) ∧ (d = 1 → G.Adj u v) ∧
      Segment (Set.range c) u v (d+1) ∧
      (0 < d → Segment (Set.range c) u v (12-d)) := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  have cases11 : ∀ i j : Fin 11, ∃ d : Fin 6,
      (d.val = 0 → i = j) ∧ (d.val = 1 → (cycleGraph 11).Adj i j) ∧
      ((i + (d.val : Fin 11) = j ∧ i - ((11-d.val : ℕ) : Fin 11) = j) ∨
       (i - (d.val : Fin 11) = j ∧ i + ((11-d.val : ℕ) : Fin 11) = j)) := by decide
  obtain ⟨d, h0, h1, hh⟩ := cases11 i j
  refine ⟨d.val, by omega, fun e => congrArg c (h0 e), fun e => c.toHom.map_adj (h1 e), ?_⟩
  rcases hh with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨h ▸ forward spec c i d.val (by omega), fun hd => by
      rw [show 12-d.val = 11-d.val+1 by omega, ← k]
      exact backward spec c i _ (by omega)⟩
  · exact ⟨h ▸ backward spec c i d.val (by omega), fun hd => by
      rw [show 12-d.val = 11-d.val+1 by omega, ← k]
      exact forward spec c i _ (by omega)⟩

omit spec

/- An injective cyclic walk has constant signed increment. -/
lemma rigid (f : Fin 11 → Fin 11) (inj : Injective f)
    (adj : ∀ i, (cycleGraph 11).Adj (f i) (f (i+1))) :
    (∀ i, f i = f 0+i) ∨ (∀ i, f i = f 0-i) := by
  have two : ∀ a b c : Fin 11, a ≠ c → (cycleGraph 11).Adj a b →
      (cycleGraph 11).Adj b c → c-b = b-a := by decide
  have step (n : ℕ) : f ((n : Fin 11)+1)-f n = f 1-f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, two (f n) _ _ (fun e => ?_) (adj n) (adj _)]
      · exact ih
      · exact (show ∀ i : Fin 11, i ≠ i+1+1 by decide) n (inj e)
  have go (i : Fin 11) : f (i+1) = f i + (f 1-f 0) := by
    apply eq_add_of_sub_eq'
    simpa using step i.val
  have dir : f 1-f 0 = 1 ∨ f 1-f 0 = -1 := by
    have a : (cycleGraph 11).Adj (f 0) (f 1) := by simpa using adj 0
    exact (show ∀ u v : Fin 11, (cycleGraph 11).Adj u v → v-u = 1 ∨ v-u = -1 by decide) _ _ a
  rcases dir with e|e
  · left
    have h (n : ℕ) : f n = f 0+(n : Fin 11) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,go,e,ih,add_assoc]
    exact fun i => by simpa using h i.val
  · right
    have h (n : ℕ) : f n = f 0-(n : Fin 11) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,go,e,ih,← sub_eq_add_neg,sub_sub]
    exact fun i => by simpa using h i.val

/-- An automorphism stabilizing an induced polygon acts dihedrally on it. -/
lemma restrict (A : (cycleGraph 11).Copy G) (g : G ≃g G)
    (ind : ∀ i j, G.Adj (A i) (A j) → (cycleGraph 11).Adj i j)
    (memg : ∀ i, g (A i) ∈ Set.range A) :
    ∃ d : Fin 11, (∀ i, g (A i) = A (d+i)) ∨ (∀ i, g (A i) = A (d-i)) := by
  have mem (i : Fin 11) : ∃ u, A u = g (A i) := by
    change g (A i) ∈ Set.range A
    exact memg i
  choose f hf using mem
  have fi : Injective f := fun i j e => A.injective (g.injective
    ((hf i).symm.trans ((congrArg A e).trans (hf j))))
  have adj (i : Fin 11) : (cycleGraph 11).Adj (f i) (f (i+1)) := by
    apply ind
    rw [hf,hf]
    exact g.toCopy.toHom.map_adj (A.toHom.map_adj
      ((show ∀ i : Fin 11, (cycleGraph 11).Adj i (i+1) by decide) i))
  refine ⟨f 0,?_⟩
  rcases rigid f fi adj with h|h
  · exact Or.inl fun i => by rw [← hf,h]
  · exact Or.inr fun i => by rw [← hf,h]

/-- The stabilizer of a chordless block realizes every rotation. Two
reflections suffice if the transitivity witnesses reverse orientation. -/
lemma rotate (A : (cycleGraph 11).Copy G)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (ind : ∀ i j, G.Adj (A i) (A j) → (cycleGraph 11).Adj i j)
    (uniq : ∀ a b : (cycleGraph 11).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (r : Fin 11) : ∃ g : G ≃g G, ∀ i, g (A i) = A (i+r) := by
  have dich (j : Fin 11) : ∃ g : G ≃g G,
      (∀ i, g (A i) = A (i+j)) ∨ (∀ i, g (A i) = A (j-i)) := by
    obtain ⟨g,hg⟩ := vt (A 0) (A j)
    have eq := uniq (g.toCopy.comp A) A _ ⟨0,rfl⟩ ⟨j,hg.symm⟩
    obtain ⟨d,h|h⟩ := restrict A g ind (fun i => by rw [← eq]; exact ⟨i,rfl⟩)
    · have z : d = j := A.injective (by simpa using (h 0).symm.trans hg)
      exact ⟨g,Or.inl fun i => by rw [h,z,add_comm]⟩
    · have z : d = j := A.injective (by simpa using (h 0).symm.trans hg)
      exact ⟨g,Or.inr fun i => by rw [h,z]⟩
  obtain ⟨f,h|h⟩ := dich r
  · exact ⟨f,h⟩
  obtain ⟨g,k|k⟩ := dich (r+r)
  · refine ⟨g^6,?_⟩
    intro i
    change g (g (g (g (g (g (A i)))))) = _
    simp only [k]
    exact congrArg A ((show ∀ i r : Fin 11,
      i+(r+r)+(r+r)+(r+r)+(r+r)+(r+r)+(r+r) = i+r by decide) i r)
  · refine ⟨f.trans g,?_⟩
    intro i
    change g (f (A i)) = _
    rw [h,k]
    exact congrArg A ((show ∀ i r : Fin 11, r+r-(r-i) = i+r by decide) i r)

variable (B : V → Set V) (R : V → (cycleGraph 11).Copy G)
    (M : V → V) (root : ∀ x, R x 0 = x)
    (lab : ∀ (A : (cycleGraph 11).Copy G) (i : Fin 11), B (A i) = Set.range A)

include lab in
lemma split_blocks {C D : (cycleGraph 11).Copy G} (h : Set.range C ≠ Set.range D) :
    Disjoint (Set.range C) (Set.range D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  exact h ((lab C i).symm.trans (e ▸ lab D j))

include root lab in
lemma correct (x : V) : B x = Set.range (R x) := by
  simpa only [root] using lab (R x) 0

include root lab in
lemma same_block (x y : V) : B x = B y ↔ x ∈ B y := by
  constructor
  · intro h
    rw [← h,correct B R root lab x]
    exact ⟨0,root x⟩
  · rw [correct B R root lab y]
    rintro ⟨i,rfl⟩
    exact lab _ i

include root lab in
lemma preserved (g : G ≃g G) (x y : V) : B (g x) = B (g y) ↔ B x = B y := by
  have lift (f : G ≃g G) (u v : V) (h : B u = B v) : B (f u) = B (f v) := by
    have m := (same_block B R root lab _ _).mp h
    rw [correct B R root lab v] at m
    obtain ⟨i,rfl⟩ := m
    have e := (lab (f.toCopy.comp (R v)) i).trans (lab (f.toCopy.comp (R v)) 0).symm
    change B (f (R v i)) = B (f (R v 0)) at e
    rwa [root] at e
  exact ⟨fun h => by simpa using lift g.symm _ _ h,lift g _ _⟩

/- A block cannot be a cubic component, since it has odd order.
Transitivity carries an external edge to every vertex. -/
include root lab in
lemma outside [Fintype V] [DecidableRel G.Adj] (deg : ∀ x, G.degree x = 3)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (x : V) : ∃ y, G.Adj x y ∧ B y ≠ B x := by
  classical
  by_contra no
  let A := R x
  let J := G.comap A
  have internal (i : Fin 11) (z : V) (h : G.Adj (A i) z) : z ∈ Set.range A := by
    obtain ⟨g,hg⟩ := vt (A i) x
    rw [← lab A i,← same_block B R root lab,← preserved B R root lab g,hg]
    exact Classical.byContradiction fun hn => no ⟨g z, hg ▸ g.map_adj_iff.mpr h, hn⟩
  have regular (i : Fin 11) : J.degree i = 3 := by
    rw [← deg (A i),← J.card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => A j) ?_ (fun _ _ _ _ e => A.injective e) ?_
    · intro j h
      exact (G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp h)
    · intro z hz
      have h := (G.mem_neighborFinset _ _).mp hz
      obtain ⟨j,rfl⟩ := internal i z h
      exact ⟨j,(J.mem_neighborFinset _ _).mpr h,rfl⟩
  have parity := J.sum_degrees_eq_twice_card_edges
  simp [regular] at parity
  omega

/- The two cycle neighbors and an external neighbor exhaust the degree. -/
include lab in
lemma neighbors [Fintype V] [DecidableRel G.Adj] (deg : ∀ x, G.degree x = 3)
    (ext : ∀ x, ∃ y, G.Adj x y ∧ B y ≠ B x)
    (A : (cycleGraph 11).Copy G) (i : Fin 11) :
    ∃ y, G.Adj (A i) y ∧ B y ≠ B (A i) ∧
      ∀ z, G.Adj (A i) z → z = y ∨ ∃ j, (cycleGraph 11).Adj i j ∧ A j = z := by
  classical
  obtain ⟨y,hy,out⟩ := ext (A i)
  let U := ((cycleGraph 11).neighborFinset i).image A
  have two : U.card = 2 := by
    unfold U
    rw [Finset.card_image_of_injective _ (show Injective A from A.injective)]
    exact (show ∀ j : Fin 11, ((cycleGraph 11).neighborFinset j).card = 2 by decide) i
  have mem (z : V) : z ∈ U ↔ ∃ j, (cycleGraph 11).Adj i j ∧ A j = z := by
    simp [U]
  have sub : U ⊆ G.neighborFinset (A i) := by
    intro z hz
    obtain ⟨j,h,rfl⟩ := (mem _).mp hz
    exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_adj h)
  have ne : y ∉ U := by
    intro h
    obtain ⟨j,_,rfl⟩ := (mem _).mp h
    exact out ((lab _ _).trans (lab _ _).symm)
  have eq : insert y U = G.neighborFinset (A i) :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr hy) sub)
      (by rw [Finset.card_insert_of_notMem ne,two,G.card_neighborFinset_eq_degree,deg])
  refine ⟨y,hy,out,?_⟩
  intro z hz
  rwa [← mem,← Finset.mem_insert,eq,G.mem_neighborFinset]

variable (edge : ∀ x, G.Adj x (M x)) (out : ∀ x, B (M x) ≠ B x)
    (inv : Involutive M)
    (equiv : ∀ (g : G ≃g G) x, M (g x) = g (M x))
    (rot : ∀ (A : (cycleGraph 11).Copy G) (r : Fin 11),
      ∃ g : G ≃g G, ∀ i, g (A i) = A (i+r))

include spec in
lemma arc (C : (cycleGraph 11).Copy G) (i j : Fin 11) (d : ℕ)
    (hd : d = (j-i).val ∨ d = (i-j).val) :
    Segment (Set.range C) (C i) (C j) (d+1) := by
  rcases hd with rfl|rfl
  · have h := forward spec C i (j-i).val (j-i).isLt
    simpa using h
  · have h := backward spec C i (i-j).val (i-j).isLt
    simpa using h

/- A coincidence of target blocks propagates to consecutive positions
because every nonzero translation generates the cyclic group of order 11. -/
include spec root lab edge out inv equiv rot in
lemma separate (ind : ∀ (A : (cycleGraph 11).Copy G) (i j : Fin 11),
      G.Adj (A i) (A j) → (cycleGraph 11).Adj i j)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (A : (cycleGraph 11).Copy G) : Injective (fun i => B (M (A i))) := by
  intro i j h
  by_contra ne
  change B (M (A i)) = B (M (A j)) at h
  have period (u : Fin 11) : B (M (A u)) = B (M (A (u+(j-i)))) := by
    obtain ⟨g,hg⟩ := rot A (u-i)
    have v := (preserved B R root lab g _ _).mpr h
    rw [← equiv,← equiv,hg,hg,show i+(u-i) = u by abel,
      show j+(u-i) = u+(j-i) by abel] at v
    exact v
  have all (n : ℕ) : B (M (A 0)) = B (M (A ((n : Fin 11)*(j-i)))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.trans (period _)
  obtain ⟨u,hu⟩ := (show ∀ a b : Fin 11, a ≠ b → ∃ t : Fin 11, t*(b-a) = 1 by decide) i j ne
  have eq : B (M (A 0)) = B (M (A 1)) := by simpa [hu] using all u.val
  let D := R (M (A 0))
  have hd : B (M (A 0)) = Set.range D := correct B R root lab _
  have dis : Disjoint (Set.range A) (Set.range D) := by
    apply split_blocks B lab
    rw [← lab A 0,← hd]
    exact (out _).symm
  obtain ⟨g,hg⟩ := rot A 1
  have shift (i : Fin 11) : g (M (A i)) = M (A (i+1)) := by rw [← equiv,hg]
  have base : D 0 = M (A 0) := root _
  have stable (k : Fin 11) : g (D k) ∈ Set.range D := by
    have e := (preserved B R root lab g (D k) (D 0)).mpr ((lab D k).trans (lab D 0).symm)
    rw [base,shift,zero_add,← eq] at e
    rwa [← hd,← same_block B R root lab]
  have move : ∃ d : Fin 11, ∀ i, g (D i) = D (d+i) := by
    obtain ⟨d,h|h⟩ := restrict D g (ind D) stable
    · exact ⟨d,h⟩
    · have e : g (g (D 0)) = D 0 := by rw [h,h,sub_zero,sub_self]
      rw [base,shift,shift] at e
      exact False.elim ((show (0:Fin 11)+1+1 ≠ 0 by decide) (A.injective (inv.injective e)))
  obtain ⟨d,h⟩ := move
  have linear (n : ℕ) : M (A n) = D ((n : Fin 11)*d) := by
    induction n with
    | zero => simpa using base.symm
    | succ n ih => rw [Nat.cast_succ,← shift,ih,h,add_mul,one_mul,add_comm d]
  have nz : d ≠ 0 := by
    intro e
    have t : M (A 1) = M (A 0) := by simpa [e,base] using linear 1
    exact (show (1:Fin 11) ≠ 0 by decide) (A.injective (inv.injective t))
  have choices : ∀ d : Fin 11, d ≠ 0 → ∃ i : Fin 11, ∃ t : Bool,
      (let L := i.val+1+((if t then i*d else -(i*d)).val+1)
       L = 4 ∨ L = 8 ∨ L = 16) := by decide
  obtain ⟨k,t,len⟩ := choices d nz
  have p := arc spec A 0 k k.val (Or.inl (by simp))
  have q := arc spec D (k*d) 0 (if t then k*d else -(k*d)).val (by cases t <;> simp)
  have matchk : M (A k) = D (k*d) := by simpa using linear k.val
  have path := joinSegments spec p q dis (matchk ▸ edge (A k))
  let L := k.val+1+((if t then k*d else -(k*d)).val+1)
  change L = 4 ∨ L = 8 ∨ L = 16 at len
  have cyc : cycleGraph L ⊑ G :=
    ⟨(finishSegment spec path (show 3 ≤ L by omega) (by rw [base]; exact (edge _).symm)).choose⟩
  apply no
  rcases len with e|e|e
  · exact ⟨2,by decide,by rw [e] at cyc; exact cyc⟩
  · exact ⟨3,by decide,by rw [e] at cyc; exact cyc⟩
  · exact ⟨4,by decide,by rw [e] at cyc; exact cyc⟩

variable (sep : ∀ A : (cycleGraph 11).Copy G, Injective (fun i => B (M (A i))))

include root lab sep in
lemma ports {x y : V} (h : B x = B y) (k : B (M x) = B (M y)) : x = y := by
  have m := (same_block B R root lab _ _).mp h
  rw [correct B R root lab y] at m
  obtain ⟨i,rfl⟩ := m
  have e : i = 0 := sep (R y) (show B (M (R y i)) = B (M (R y 0)) by rwa [root])
  rw [e,root]

/- The first rim block runs from port 0 to b. On each following
block enter at c and leave at b. Choose j of the reversed arcs. -/
include spec in
lemma rim (U : ℕ → (cycleGraph 11).Copy G) (b c : Fin 11)
    (ad : ∀ i, G.Adj (U i b) (U (i+1) c))
    (dis : ∀ i j, i < j → j ≤ 5 → Disjoint (Set.range (U i)) (Set.range (U j)))
    (l : ℕ) (p : Segment (Set.range (U 0)) (U 0 0) (U 0 b) l)
    (n j : ℕ) (hn : n ≤ 4) (hj : j ≤ n) :
    ∃ S : Set V, (∀ v ∈ S, ∃ i, i ≤ n ∧ v ∈ Set.range (U i)) ∧
      Segment S (U 0 0) (U n b) (l+(n-j)*((b-c).val+1)+j*((c-b).val+1)) := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega]
    simp only [Nat.sub_zero,zero_mul,add_zero]
    exact ⟨_,fun v h => ⟨0,le_rfl,h⟩,p⟩
  | succ n ih =>
    have extend (k d : ℕ) (hk : k ≤ n) (hd : d = (b-c).val ∨ d = (c-b).val) :
        ∃ S : Set V, (∀ v ∈ S, ∃ i, i ≤ n+1 ∧ v ∈ Set.range (U i)) ∧
          Segment S (U 0 0) (U (n+1) b) (l+(n-k)*((b-c).val+1)+k*((c-b).val+1)+(d+1)) := by
      obtain ⟨S,hS,q⟩ := ih k (by omega) hk
      have ds : Disjoint S (Set.range (U (n+1))) := by
        apply Set.disjoint_left.mpr
        intro v hv
        obtain ⟨i,hi,m⟩ := hS v hv
        exact Set.disjoint_left.mp (dis i _ (by omega) (by omega)) m
      refine ⟨_,?_,joinSegments spec q (arc spec _ _ _ _ hd) ds (ad n)⟩
      rintro v (h|h)
      · obtain ⟨i,hi,m⟩ := hS v h
        exact ⟨i,by omega,m⟩
      · exact ⟨n+1,le_rfl,h⟩
    cases j with
    | zero =>
      simpa only [Nat.sub_zero,Nat.succ_mul,zero_mul,add_zero,add_assoc] using
        extend 0 _ (by omega) (Or.inl rfl)
    | succ j =>
      simpa only [Nat.succ_sub_succ_eq_sub,Nat.succ_mul,add_assoc] using
        extend j _ (by omega) (Or.inr rfl)

include spec in
lemma fan_cycle (A : (cycleGraph 11).Copy G) (U : ℕ → (cycleGraph 11).Copy G)
    (a b c : Fin 11) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (spoke : ∀ i : ℕ, G.Adj (A ((i : Fin 11)*a)) (U i 0))
    (ad : ∀ i, G.Adj (U i b) (U (i+1) c))
    (outer : ∀ i, Disjoint (Set.range A) (Set.range (U i)))
    (dis : ∀ i j, i < j → j ≤ 5 → Disjoint (Set.range (U i)) (Set.range (U j))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨n,x,y,z,j,hj,hlen⟩ := fan_lengths a b c ha hb hc hbc
  let r := ((n.val : Fin 11)+1)*a
  have p := arc spec A r 0 (if x then r else -r).val
    (by cases x <;> simp)
  have q := arc spec (U 0) 0 b (if y then b else -b).val
    (by cases y <;> simp)
  have w := arc spec (U (n.val+1)) c 0 (if z then c else -c).val
    (by cases z <;> simp)
  obtain ⟨S,hs,v⟩ := rim spec U b c ad dis _ q n.val j.val (by omega) hj
  have d1 : Disjoint S (Set.range (U (n.val+1))) := by
    apply Set.disjoint_left.mpr
    intro t ht
    obtain ⟨i,hi,hm⟩ := hs t ht
    exact Set.disjoint_left.mp (dis i _ (by omega) (by omega)) hm
  have d2 : Disjoint (Set.range A) (S ∪ Set.range (U (n.val+1))) := by
    apply Set.disjoint_left.mpr
    rintro t ht (h|h)
    · obtain ⟨i,_,hm⟩ := hs t h
      exact Set.disjoint_left.mp (outer i) ht hm
    · exact Set.disjoint_left.mp (outer _) ht h
  have start : G.Adj (A 0) (U 0 0) := by simpa using spoke 0
  have last : G.Adj (U (n.val+1) 0) (A r) := by
    simpa only [r,Nat.cast_add,Nat.cast_one] using (spoke (n.val+1)).symm
  have path := joinSegments spec p (joinSegments spec v w d1 (ad n.val)) d2 start
  let L := (if x then r else -r).val+1 + ((if y then b else -b).val+1) +
      (n.val-j.val)*((b-c).val+1) + j.val*((c-b).val+1) + ((if z then c else -c).val+1)
  have path' : Segment (Set.range A ∪ (S ∪ Set.range (U (n.val+1)))) (A r) (U (n.val+1) 0) L := by
    simpa only [L,add_assoc] using path
  change L = 16 ∨ L = 32 ∨ L = 64 at hlen
  have cyc : cycleGraph L ⊑ G := ⟨(finishSegment spec path' (by omega) last).choose⟩
  rcases hlen with h|h|h
  · exact ⟨4,by decide,by rw [h] at cyc; exact cyc⟩
  · exact ⟨5,by decide,by rw [h] at cyc; exact cyc⟩
  · exact ⟨6,by decide,by rw [h] at cyc; exact cyc⟩

/- Rotate the first block so that its first spoke moves to its second.
The same isomorphism produces the rim blocks and the edges between them. -/
include spec root lab edge out inv equiv rot sep in
lemma triangle (x z w : V) (xz : B x = B z) (hw : B w = B (M x))
    (hv : B (M w) = B (M z)) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let A := R x
  have zero : A 0 = x := root x
  have hz := (same_block B R root lab z x).mp xz.symm
  rw [correct B R root lab x] at hz
  obtain ⟨a,ha⟩ := hz
  change A a = z at ha
  have nz : a ≠ 0 := by
    intro h
    have eq : x = z := zero.symm.trans (h ▸ ha)
    apply out w
    rw [hw,hv,eq]
  obtain ⟨g,hg⟩ := rot A a
  let U (i : ℕ) := (g^i).toCopy.comp (R (M x))
  have step (i : ℕ) (j : Fin 11) : U (i+1) j = g (U i j) := by
    unfold U
    rw [pow_succ']
    rfl
  have base : U 0 0 = M x := root _
  have spoke (i : ℕ) : U i 0 = M (A ((i : Fin 11)*a)) := by
    induction i with
    | zero => simpa only [Nat.cast_zero,zero_mul,zero] using base
    | succ i ih =>
      rw [step,ih,← equiv,hg,Nat.cast_succ,add_mul,one_mul]
  have one : U 1 0 = M z := by simpa only [Nat.cast_one,one_mul,ha] using spoke 1
  have outer (i : ℕ) : Disjoint (Set.range A) (Set.range (U i)) := by
    apply split_blocks B lab
    rw [← lab (U i) 0,spoke]
    exact fun h => out _ (h.symm.trans (lab _ _).symm)
  have dis (i j : ℕ) (lt : i < j) (hj : j ≤ 5) :
      Disjoint (Set.range (U i)) (Set.range (U j)) := by
    apply split_blocks B lab
    rw [← lab (U i) 0,← lab (U j) 0,spoke,spoke]
    intro eq
    have mm := sep A eq
    have ct := (show ∀ u v r : Fin 11, r ≠ 0 → u*r = v*r → u = v by decide) _ _ a nz mm
    have val := congrArg Fin.val ct
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i < 11),
      Nat.mod_eq_of_lt (by omega : j < 11)] at val
    omega
  have get (v : V) (i : ℕ) (m : B v = B (U i 0)) : ∃ j, U i j = v := by
    rw [same_block B R root lab,lab] at m
    exact m
  obtain ⟨b,eb⟩ := get w 0 (by rwa [base])
  obtain ⟨c,ec⟩ := get (M w) 1 (by rwa [one])
  have rimedge (i : ℕ) : M (U i b) = U (i+1) c := by
    induction i with
    | zero => rw [eb,ec]
    | succ i ih => rw [step,equiv,ih,step (i+1)]
  have hb : b ≠ 0 := by
    intro h
    rw [h,base] at eb
    have eq : U 1 c = A 0 := by rw [ec,← eb,inv,zero]
    exact Set.disjoint_left.mp (outer 1) ⟨0,rfl⟩ ⟨c,eq⟩
  have hc : c ≠ 0 := by
    intro h
    rw [h,one] at ec
    have eq : U 0 b = A a := by rw [eb,ha]; exact inv.injective ec.symm
    exact Set.disjoint_left.mp (outer 0) ⟨a,rfl⟩ ⟨b,eq⟩
  have bc : b ≠ c := by
    intro e
    have q : U 2 c = U 0 b := by
      rw [← show M (U 1 b) = U 2 c from rimedge 1,e,← show M (U 0 c) = U 1 c by
        simpa only [e] using rimedge 0,inv]
    exact Set.disjoint_left.mp (dis 0 2 (by decide) (by decide)) ⟨b,rfl⟩ ⟨c,q⟩
  apply fan_cycle spec A U a b c nz hb hc bc _ _ outer dis
  · intro i
    rw [spoke]
    exact edge _
  · intro i
    rw [← rimedge]
    exact edge _

/- In the absence of a triangle, the two exits cannot lead to the two
ends of a given spoke. This permits avoiding two consecutive old blocks. -/
include root lab out inv sep in
lemma itinerary (x : V) (r : ℕ → ℕ) (hr : ∀ n, 1 ≤ r n ∧ r n ≤ 5)
    (noTri : ∀ x z w, B x = B z → B w = B (M x) → B (M w) = B (M z) → False) :
    ∃ (v : ℕ → V) (I : ℕ → Fin 11),
      (∀ n, I n = (r n : Fin 11) ∨ I n = -(r n : Fin 11)) ∧
      (∀ n, M (R (v n) (I n)) = v (n+1)) ∧
      (∀ n k : ℕ, 1 ≤ k → k ≤ 5 → B (v (n+k)) ≠ B (v n)) := by
  classical
  let T := V × Fin 11
  let exit (t : T) := R t.1 t.2
  let P (n : ℕ) (u w : V) (t : T) : Prop :=
    t.1 = u ∧ (t.2 = (r n : Fin 11) ∨ t.2 = -(r n : Fin 11)) ∧
    B (M (exit t)) ≠ B w ∧ B (M (exit t)) ≠ B (M w)
  have go (n : ℕ) (u w : V) : ∃ t : T, P n u w t := by
    let i := (r n : Fin 11)
    have diff : i ≠ -i := by
      have ⟨a,b⟩ := hr n
      unfold i
      rcases (show r n = 1 ∨ r n = 2 ∨ r n = 3 ∨ r n = 4 ∨ r n = 5 by omega) with
        h|h|h|h|h <;> rw [h] <;> decide
    have ne : B (M (R u i)) ≠ B (M (R u (-i))) := fun h => diff (sep (R u) h)
    have same : B (R u i) = B (R u (-i)) := (lab _ _).trans (lab _ _).symm
    by_cases h : B (M (R u i)) = B w
    · exact ⟨(u,-i),rfl,Or.inr rfl,fun e => ne (h.trans e.symm),
        fun e => noTri _ _ w same h.symm e.symm⟩
    by_cases k : B (M (R u i)) = B (M w)
    · exact ⟨(u,-i),rfl,Or.inr rfl,fun e => noTri _ _ w same.symm e.symm k.symm,
        fun e => ne (k.trans e.symm)⟩
    exact ⟨(u,i),rfl,Or.inl rfl,h,k⟩
  let step (n : ℕ) (f : ∀ m : ℕ, m < n → T) : T :=
    (go n (if h : 0 < n then M (exit (f (n-1) (by omega))) else x)
      (if h : 0 < n then exit (f (n-4) (by omega)) else x)).choose
  let F (n : ℕ) : T := Nat.strongRecOn (motive := fun _ => T) n step
  have good (n : ℕ) : P n (if 0 < n then M (exit (F (n-1))) else x)
      (if 0 < n then exit (F (n-4)) else x) (F n) := by
    have e : F n = step n (fun m _ => F m) := Nat.strongRecOn_eq (motive := fun _ => T) step n
    rw [e]
    simp only [step, dite_eq_ite]
    exact (go _ _ _).choose_spec
  let v (n : ℕ) := (F n).1
  let y (n : ℕ) := exit (F n)
  have next (n : ℕ) : M (y n) = v (n+1) := by
    simpa only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel] using (good (n+1)).1.symm
  have cur (i : ℕ) : B (y i) = B (v i) :=
    (lab _ _).trans (correct B R root lab (v i)).symm
  have avoid (n : ℕ) (hn : 0 < n) :
      B (v (n+1)) ≠ B (v (n-4)) ∧ B (v (n+1)) ≠ B (v (n-4+1)) := by
    rw [← next n, ← cur (n-4),← next (n-4)]
    simpa only [if_pos hn] using (good n).2.2
  refine ⟨v,fun i => (F i).2,fun n => (good n).2.1,next,?_⟩
  intro n k lo hi
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [← next,← cur]
    exact out _
  · intro eq
    have a : B (y (n+1)) = B (v (n+1)) := cur _
    have b : B (M (y (n+1))) = B (M (v (n+1))) := by
      rw [next (n+1),← next n,inv,cur]
      exact eq
    have hit := ports B R M root lab sep a b
    have zero : (F (n+1)).2 = 0 :=
      (R (v (n+1))).injective (hit.trans (root _).symm)
    have ⟨l,u⟩ := hr (n+1)
    have pos : (r (n+1) : Fin 11) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : r (n+1) < 11)] at hv
      change r (n+1) = 0 at hv
      omega
    rcases (good (n+1)).2.1 with e|e
    · exact pos (e.symm.trans zero)
    · exact pos (neg_eq_zero.mp (e.symm.trans zero))
  · intro h
    apply noTri (y (n+2)) (v (n+2)) (y n) (cur _)
    · rw [cur,next (n+2)]
      exact h.symm
    · rw [← next (n+1),inv,next,cur]
  · by_cases z : n = 0
    · subst n
      exact (avoid 3 (by decide)).1
    · simpa only [show n+3-4+1=n by omega] using (avoid (n+3) (by omega)).2
  · simpa only [Nat.add_sub_cancel] using (avoid (n+4) (by omega)).1

include spec in
lemma turn (c : (cycleGraph 11).Copy G) (i : Fin 11) (r : ℕ) (hr : 1 ≤ r) (h : r ≤ 5)
    (hi : i = (r : Fin 11) ∨ i = -(r : Fin 11)) (l : ℕ) (hl : l = r+1 ∨ l = 12-r) :
    Segment (Set.range c) (c 0) (c i) l := by
  have f := forward spec c 0 r (by omega)
  have b := backward spec c 0 r (by omega)
  have f' := forward spec c 0 (11-r) (by omega)
  have b' := backward spec c 0 (11-r) (by omega)
  have eq : ((11-r : ℕ) : Fin 11) = -(r : Fin 11) := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [eq, zero_add] at f'
  rw [eq, zero_sub, neg_neg] at b'
  rw [zero_add] at f
  rw [zero_sub] at b
  rcases hi with rfl|rfl <;> rcases hl with rfl|rfl
  · exact f
  · rw [show 12-r = 11-r+1 by omega]
    exact b'
  · exact b
  · rw [show 12-r = 11-r+1 by omega]
    exact f'

/- Append the n complete turns following the closing block. Each class
may be switched independently to its complementary arc any prescribed
number of times up to the size of that class. -/
include spec in
set_option maxHeartbeats 8000000 in
lemma chain (C : ℕ → (cycleGraph 11).Copy G) (I : ℕ → Fin 11) (r : ℕ → ℕ)
    (hr : ∀ n, r n = if n%4 = 0 then 1 else if n%4 = 1 then 4 else if n%4 = 2 then 2 else 5)
    (dir : ∀ n : ℕ, I n = (r n : Fin 11) ∨ I n = -(r n : Fin 11))
    (adj : ∀ n, G.Adj (C n (I n)) (C (n+1) 0))
    (s n l : ℕ) (start : Segment (Set.range (C s)) x (C s (I s)) l)
    (dis : ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)))
    (a b c d : ℕ) (ha : a + (s+4)/4 = (s+n+4)/4) (hb : b + (s+3)/4 = (s+n+3)/4)
    (hc : c + (s+2)/4 = (s+n+2)/4) (hd : d + (s+1)/4 = (s+n+1)/4)
    (i j k m : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) (hm : m ≤ d) :
    ∃ S : Set V, (∀ v ∈ S, ∃ p, s ≤ p ∧ p ≤ s+n ∧ v ∈ Set.range (C p)) ∧
      Segment S x (C (s+n) (I (s+n))) (2*a+5*b+3*c+6*d+9*i+3*j+7*k+m+l) := by
  induction n generalizing a b c d i j k m with
  | zero =>
    have he : 2*a+5*b+3*c+6*d+9*i+3*j+7*k+m+l = l := by omega
    rw [he, add_zero]
    exact ⟨_,fun v hv => ⟨s,le_rfl,le_rfl,hv⟩,start⟩
  | succ n ih =>
    have add (a' b' c' d' i' j' k' m' t : ℕ)
        (ha' : a' + (s+4)/4 = (s+n+4)/4) (hb' : b' + (s+3)/4 = (s+n+3)/4)
        (hc' : c' + (s+2)/4 = (s+n+2)/4) (hd' : d' + (s+1)/4 = (s+n+1)/4)
        (hi' : i' ≤ a') (hj' : j' ≤ b') (hk' : k' ≤ c') (hm' : m' ≤ d')
        (ht : t = r (s+n+1)+1 ∨ t = 12-r (s+n+1))
        (hlen : 2*a+5*b+3*c+6*d+9*i+3*j+7*k+m+l = 2*a'+5*b'+3*c'+6*d'+9*i'+3*j'+7*k'+m'+l+t) :
        ∃ S : Set V, (∀ v ∈ S, ∃ p, s ≤ p ∧ p ≤ s+n.succ ∧ v ∈ Set.range (C p)) ∧
          Segment S x (C (s+n.succ) (I (s+n.succ))) (2*a+5*b+3*c+6*d+9*i+3*j+7*k+m+l) := by
      obtain ⟨S,hs,p⟩ := ih (fun u v hu hv h => dis u v hu hv (by omega)) a' b' c' d'
        ha' hb' hc' hd' i' j' k' m' hi' hj' hk' hm'
      have ds : Disjoint S (Set.range (C (s+n+1))) := by
        apply Set.disjoint_left.mpr
        intro v hv
        obtain ⟨p,hp,hp',h⟩ := hs v hv
        exact Set.disjoint_left.mp (dis p _ hp (by omega) (by omega)) h
      have bounds : 1 ≤ r (s+n+1) ∧ r (s+n+1) ≤ 5 := by
        rw [hr]
        split_ifs <;> decide
      have q := turn spec (C (s+n+1)) _ _ bounds.1 bounds.2 (dir (s+n+1)) t ht
      rw [hlen]
      refine ⟨_,?_,joinSegments spec p q ds (adj (s+n))⟩
      rintro v (h|h)
      · obtain ⟨p,hp,hp',hv⟩ := hs v h
        exact ⟨p,hp,by omega,hv⟩
      · exact ⟨s+n+1,by omega,le_rfl,h⟩
    have cases4 : (s+n+1)%4 = 0 ∨ (s+n+1)%4 = 1 ∨ (s+n+1)%4 = 2 ∨
        (s+n+1)%4 = 3 := by omega
    rcases cases4 with h|h|h|h
    · have val : r (s+n+1) = 1 := by rw [hr,h]; decide
      by_cases z : i = 0
      · apply add (a-1) b c d i j k m 2 <;> omega
      · apply add (a-1) b c d (i-1) j k m 11 <;> omega
    · have val : r (s+n+1) = 4 := by rw [hr,h]; decide
      by_cases z : j = 0
      · apply add a (b-1) c d i j k m 5 <;> omega
      · apply add a (b-1) c d i (j-1) k m 8 <;> omega
    · have val : r (s+n+1) = 2 := by rw [hr,h]; decide
      by_cases z : k = 0
      · apply add a b (c-1) d i j k m 3 <;> omega
      · apply add a b (c-1) d i j (k-1) m 10 <;> omega
    · have val : r (s+n+1) = 5 := by rw [hr,h]; decide
      by_cases z : m = 0
      · apply add a b c (d-1) i j k m 6 <;> omega
      · apply add a b c (d-1) i j k (m-1) 7 <;> omega

/-- Choose a shortest return to a block. Its intermediate blocks are disjoint. -/
lemma first_return [Fintype V] (v : ℕ → V)
    (avoid : ∀ i k : ℕ, 1 ≤ k → k ≤ 5 → B (v (i+k)) ≠ B (v i)) :
    ∃ s n : ℕ, 5 ≤ n ∧ B (v (s+n+1)) = B (v s) ∧
      ∀ i j, s ≤ i → i < j → j ≤ s+n → B (v i) ≠ B (v j) := by
  classical
  have ex : ∃ n : ℕ, ∃ s, B (v (s+n+1)) = B (v s) := by
    obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨b-a-1,a,by rw [show a+(b-a-1)+1=b by omega,eq]⟩
    · exact ⟨a-b-1,b,by rw [show b+(a-b-1)+1=a by omega,eq]⟩
  let n := Nat.find ex
  obtain ⟨s,h⟩ := (show ∃ s, B (v (s+n+1)) = B (v s) from Nat.find_spec ex)
  refine ⟨s,n,?_,h,?_⟩
  · by_contra! lt
    exact avoid s (n+1) (by omega) (by omega) h
  · intro i j hi hij hj eq
    have ret : B (v (i+(j-i-1)+1)) = B (v i) := by rw [show i+(j-i-1)+1 = j by omega,eq]
    have le : n ≤ j-i-1 := Nat.find_min' ex ⟨i,ret⟩
    omega

/- The offsets 1,4,2,5 give gains 9,3,7,1. On a shortest return the
unprescribed closing turn is between distinct ports, by involutivity. -/
include spec root lab edge out inv sep in
set_option maxHeartbeats 5000000 in
lemma long_return [Fintype V] (x : V)
    (noTri : ∀ x z w, B x = B z → B w = B (M x) → B (M w) = B (M z) → False) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let r (i : ℕ) := if i%4 = 0 then 1 else if i%4 = 1 then 4 else if i%4 = 2 then 2 else 5
  have bound (i : ℕ) : 1 ≤ r i ∧ r i ≤ 5 := by unfold r; split_ifs <;> decide
  obtain ⟨v,I,dir,follow,avoid⟩ := itinerary B R M root lab out inv sep x r bound noTri
  obtain ⟨s,n,hn,back,apart⟩ := first_return B v avoid
  let C i := R (v i)
  have step (i : ℕ) : M (C i (I i)) = C (i+1) 0 := (follow i).trans (root _).symm
  have adj (i : ℕ) : G.Adj (C i (I i)) (C (i+1) 0) := (step i) ▸ edge (C i (I i))
  have dis (i j : ℕ) (lo : s ≤ i) (lt : i < j) (hi : j ≤ s+n) :
      Disjoint (Set.range (C i)) (Set.range (C j)) := by
    apply split_blocks B lab
    exact fun h => apart _ _ lo lt hi
      ((correct B R root lab _).trans (h.trans (correct B R root lab _).symm))
  have mem : C (s+n+1) 0 ∈ Set.range (C s) := by
    unfold C
    rw [root,← correct B R root lab,← same_block B R root lab]
    exact back
  obtain ⟨q,hq,h0,_,short,long⟩ :=
    routes spec (C s) mem (show C s (I s) ∈ Set.range (C s) from ⟨_,rfl⟩)
  have pos : 1 ≤ q := by
    by_contra! e
    have same := h0 (by omega)
    have eq : C (s+n) (I (s+n)) = C (s+1) 0 := by
      rw [← step s,← same,← step (s+n),inv]
    exact Set.disjoint_left.mp (dis (s+1) (s+n) (by omega) (by omega) le_rfl)
      ⟨0,rfl⟩ ⟨_,eq⟩
  let a := (s+n+4)/4 - (s+4)/4
  let b := (s+n+3)/4 - (s+3)/4
  let c := (s+n+2)/4 - (s+2)/4
  let d := (s+n+1)/4 - (s+1)/4
  have ha : a + (s+4)/4 = (s+n+4)/4 := by unfold a; omega
  have hb : b + (s+3)/4 = (s+n+3)/4 := by unfold b; omega
  have hc : c + (s+2)/4 = (s+n+2)/4 := by unfold c; omega
  have hd : d + (s+1)/4 = (s+n+1)/4 := by unfold d; omega
  obtain ⟨sum,alt,ua,ub,uc,ud⟩ := balance s n a b c d hn ha hb hc hd
  obtain ⟨i,j,k,m,l,e,hi,hj,hk,hm,hl,he,len⟩ := select_length a b c d q pos hq
    sum alt ua ub uc ud
  have ini : Segment (Set.range (C s)) (C (s+n+1) 0) (C s (I s)) l := by
    rcases hl with rfl|rfl
    · exact short
    · exact long pos
  obtain ⟨_,_,path⟩ := chain spec C I r (fun _ => rfl) dir adj s n l ini dis
    a b c d ha hb hc hd i j k m hi hj hk hm
  refine ⟨e,he,?_⟩
  rw [← len]
  exact ⟨(finishSegment spec path (by omega) (adj (s+n))).choose⟩

include spec in
lemma core [Fintype V] [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 3)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (has : cycleGraph 11 ⊑ G)
    (uniq : ∀ a b : (cycleGraph 11).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨c⟩ := has
  have rooted (y : V) : ∃ A : (cycleGraph 11).Copy G, A 0 = y := by
    obtain ⟨g,hg⟩ := vt (c 0) y
    exact ⟨g.toCopy.comp c,hg⟩
  choose R root using rooted
  let B (y : V) : Set V := Set.range (R y)
  have lab (A : (cycleGraph 11).Copy G) (i : Fin 11) : B (A i) = Set.range A :=
    uniq _ _ _ ⟨0,root _⟩ ⟨i,rfl⟩
  have nbr := neighbors B lab deg (outside B R root lab deg vt)
  have ind (A : (cycleGraph 11).Copy G) (i j : Fin 11) (h : G.Adj (A i) (A j)) :
      (cycleGraph 11).Adj i j := by
    obtain ⟨y,_,out,all⟩ := nbr A i
    rcases all _ h with e|⟨k,hk,e⟩
    · exact (out (e ▸ (lab A j).trans (lab A i).symm)).elim
    · exact A.injective e ▸ hk
  have ext (x : V) : ∃ y, G.Adj x y ∧ B y ≠ B x ∧
      ∀ z, G.Adj x z → B z ≠ B x → z = y := by
    obtain ⟨y,hy,ho,all⟩ := nbr (R x) 0
    rw [root] at hy ho all
    refine ⟨y,hy,ho,?_⟩
    intro z hz hn
    refine (all _ hz).resolve_right ?_
    rintro ⟨j,_,rfl⟩
    exact hn (lab (R x) j)
  choose M edge out only using ext
  have inv : Involutive M := fun y => (only (M y) y (edge y).symm (out y).symm).symm
  have equiv (g : G ≃g G) (y : V) : M (g y) = g (M y) :=
    (only _ _ (g.map_adj_iff.mpr (edge y))
      (fun h => out y ((preserved B R root lab g _ _).mp h))).symm
  have rot (A : (cycleGraph 11).Copy G) := rotate A vt (ind A) uniq
  by_contra no
  have sep := separate spec B R M root lab edge out inv equiv rot ind no
  apply no
  apply long_return spec B R M root lab edge out inv sep (c 0)
  intro u z w eq hw hv
  exact no (triangle spec B R M root lab edge out inv equiv rot sep u z w eq hw hv)

end Segments

/-- A finite vertex-transitive cubic graph with an 11-cycle has a cycle of
power-of-two length at least four if intersecting 11-cycles have equal vertex sets.
There is no girth, order, or connectivity assumption. -/
theorem unique_eleven [Fintype V] [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 3)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (has : cycleGraph 11 ⊑ G)
    (uniq : ∀ a b : (cycleGraph 11).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  apply core (Segment := fun S x y n =>
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) _ deg vt has uniq
  exact fun _ _ _ _ => Iff.rfl

end Eleven

/-- The graph contains no 11-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ cycleGraph 11 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- A pair of 11-cycles meet but have distinct vertex sets. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ c d : (cycleGraph 11).Copy G, ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d ∧
      Set.range c ≠ Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1.H3 := by
  intro absent overlap V G _ _ conn bridge deg vt nb tri h4 h5 h6 h7 h8 h9 h16 even size np nt ni
  by_cases h : cycleGraph 11 ⊑ G
  · by_cases common : ∃ c d : (cycleGraph 11).Copy G, ∃ v, v ∈ Set.range c ∧
        v ∈ Set.range d ∧ Set.range c ≠ Set.range d
    · exact overlap V G conn bridge deg vt nb tri h4 h5 h6 h7 h8 h9 h16 even size np nt ni common
    apply Eleven.unique_eleven deg vt h
    intro a b v ha hb
    exact Classical.byContradiction fun e => common ⟨a,b,v,ha,hb,e⟩
  · exact absent V G conn bridge deg vt nb tri h4 h5 h6 h7 h8 h9 h16 even size np nt ni h

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1
