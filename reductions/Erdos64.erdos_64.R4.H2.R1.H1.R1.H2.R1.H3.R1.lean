import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-
# Power-of-two cycles from a unique 14-cycle support at each vertex

In the girth-at-least-fourteen branch of Erdős–Gyárfás, separate the two
remaining configurations by whether two different 14-cycle supports meet.
When there is a unique support through each vertex, travel between these
polygons, using cyclic distances 1, 2, 3 periodically. The two possible
orientations allow us to avoid returns after six polygons. A shortest
return has disjoint intermediate supports. Switching arcs then realizes
a power of two, with no upper bound on the number of polygons.

The underlying lemma needs a nonempty finite graph of minimum degree at
least three, no cycles shorter than 14, no odd cycles, and the indicated
cover. Transitivity supplies the cover in main.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph Function Fin.NatCast

namespace Fourteen

variable {V : Type} {G : SimpleGraph V}

/-- Each complete triple of turns permits gains of 12, 10 and 8 edges.
In units of two edges the attainable gains contain an interval with fixed end loss. -/
lemma fill {t z : ℕ} (ht : 2 ≤ t) (lo : 8 ≤ z) (hi : z + 8 ≤ 15*t) :
    ∃ i j k : ℕ, i ≤ t ∧ j ≤ t ∧ k ≤ t ∧ z = 6*i + 5*j + 4*k := by
  induction t, ht using Nat.le_induction generalizing z with
  | base =>
    have check : ∀ a : Fin 23, 8 ≤ a.val → ∃ i j k : Fin 3,
        a.val = 6*i.val + 5*j.val + 4*k.val := by decide
    obtain ⟨i,j,k,h⟩ := check ⟨z,by omega⟩ lo
    exact ⟨i.val,j.val,k.val,by omega,by omega,by omega,h⟩
  | succ t h ih =>
    by_cases fit : z+8 ≤ 15*t
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih lo fit
      exact ⟨i,j,k,by omega,by omega,by omega,e⟩
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih (z := z-15) (by omega) (by omega)
      exact ⟨i+1,j+1,k+1,by omega,by omega,by omega,by omega⟩

/- The closing polygon has cyclic separation d, possibly zero. The internal
turn counts differ by at most one. Six polygons are excluded by the routing rule. -/
set_option maxHeartbeats 3000000 in
lemma select_length (a b c d : ℕ) (hd : d ≤ 7)
    (h1 : a ≤ b+1) (h2 : a ≤ c+1) (h3 : b ≤ a+1) (h4 : b ≤ c+1)
    (h5 : c ≤ a+1) (h6 : c ≤ b+1) (skip : a+b+c ≠ 5)
    (lo : 18 ≤ 2*a+3*b+4*c+(d+1)) (ev : (2*a+3*b+4*c+(d+1)) % 2 = 0) :
    ∃ i j k l e : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧
     (l = d+1 ∨ (0 < d ∧ l = 15-d)) ∧ 2 ≤ e ∧
      2*a+3*b+4*c+12*i+10*j+8*k+l = 2^e := by
  let t := min a (min b c)
  by_cases ht : 3 ≤ t
  · let u := 2*a+3*b+4*c+(d+1)
    have ub : u ≤ 9*t+15 := by unfold u t; omega
    obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by omega : 1 ≤ u+16) (by decide : 1 < (2:ℕ))
    rw [pow_succ] at qe
    have ep : 1 ≤ e := by
      by_contra! h
      rw [show e = 0 by omega, pow_zero] at qe
      omega
    have evu : u%2=0 := ev
    let z := 2^e-u/2
    obtain ⟨i,j,k,hi,hj,hk,hz⟩ := fill (t := t) (z := z) (by omega)
        (by unfold z; omega) (by unfold z; omega)
    refine ⟨i,j,k,d+1,e+1,by unfold t at hi; omega,by unfold t at hj; omega,
      by unfold t at hk; omega,Or.inl rfl,by omega,?_⟩
    rw [pow_succ]
    unfold z u at *
    omega
  · have finite_check : ∀ a b c : Fin 4, ∀ d : Fin 8,
        a.val ≤ b.val+1 → a.val ≤ c.val+1 → b.val ≤ a.val+1 → b.val ≤ c.val+1 →
        c.val ≤ a.val+1 → c.val ≤ b.val+1 → a.val+b.val+c.val ≠ 5 →
        18 ≤ 2*a.val+3*b.val+4*c.val+(d.val+1) →
        (2*a.val+3*b.val+4*c.val+(d.val+1)) % 2 = 0 →
        ∃ i j k : Fin 4, i.val ≤ a.val ∧ j.val ≤ b.val ∧ k.val ≤ c.val ∧
          (let u := 2*a.val+3*b.val+4*c.val+12*i.val+10*j.val+8*k.val
           u+(d.val+1) = 32 ∨ u+(d.val+1) = 64 ∨
           (0 < d.val ∧ (u+(15-d.val) = 32 ∨ u+(15-d.val) = 64))) := by decide +kernel
    unfold t at ht
    obtain ⟨i,j,k,hi,hj,hk,h⟩ := finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
      ⟨d,by omega⟩ h1 h2 h3 h4 h5 h6 skip lo ev
    rcases h with h|h|⟨pos,h|h⟩
    · exact ⟨_,_,_,_,5,hi,hj,hk,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,6,hi,hj,hk,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,5,hi,hj,hk,Or.inr ⟨pos,rfl⟩,by decide,h⟩
    · exact ⟨_,_,_,_,6,hi,hj,hk,Or.inr ⟨pos,rfl⟩,by decide,h⟩

lemma based (c : (cycleGraph 14).Copy G) (i : Fin 14) :
    ∃ b : (cycleGraph 14).Copy G, b 0 = c i := by
  refine ⟨⟨⟨fun j => c (i+j), ?_⟩, ?_⟩, ?_⟩
  · intro x y h
    apply c.toHom.map_adj
    simpa only [cycleGraph_adj, add_sub_add_left_eq_sub] using h
  · exact fun _ _ h => add_left_cancel (c.injective h)
  · change c (i+0) = c i
    rw [add_zero]

/-- A shortest return gives disjoint intermediate supports. -/
lemma first_return [Fintype V] (C : ℕ → (cycleGraph 14).Copy G)
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (step : ∀ n : ℕ, C (n+1) 0 ∉ Set.range (C n))
    (skip : ∀ n : ℕ, C (n+6) 0 ∉ Set.range (C n)) :
    ∃ s n : ℕ, 1 ≤ n ∧ n ≠ 5 ∧ C (s+n+1) 0 ∈ Set.range (C s) ∧
      ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)) := by
  classical
  have ex : ∃ n : ℕ, ∃ s, C (s+n+1) 0 ∈ Set.range (C s) := by
    obtain ⟨a,b,hne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => C i 0)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨b-a-1,a,0,by rw [show a+(b-a-1)+1=b by omega]; exact eq⟩
    · exact ⟨a-b-1,b,0,by rw [show b+(a-b-1)+1=a by omega]; exact eq.symm⟩
  let n := Nat.find ex
  obtain ⟨s,h⟩ := (show ∃ s, C (s+n+1) 0 ∈ Set.range (C s) from Nat.find_spec ex)
  refine ⟨s,n,?_,?_,h,?_⟩
  · by_contra! hn
    rw [show n=0 by omega,add_zero] at h
    exact step s h
  · intro hn
    rw [hn] at h
    exact skip s h
  · intro i j hi hij hj
    apply Set.disjoint_left.mpr
    intro v vi vj
    have ret : C (i+(j-i-1)+1) 0 ∈ Set.range (C i) := by
      rw [show i+(j-i-1)+1 = j by omega, uniq _ _ _ vi vj]
      exact ⟨0,rfl⟩
    have le : n ≤ j-i-1 := Nat.find_min' ex ⟨i,ret⟩
    omega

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
lemma forward (c : (cycleGraph 14).Copy G) (i : Fin 14) (d : ℕ) (hd : d < 14) :
    Segment (Set.range c) (c i) (c (i+(d : Fin 14))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i+(j : Fin 14)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (add_left_cancel (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 14),
      Nat.mod_eq_of_lt (by omega : k < 14)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    right
    push_cast
    rw [← add_assoc, add_sub_cancel_left]

lemma backward (c : (cycleGraph 14).Copy G) (i : Fin 14) (d : ℕ) (hd : d < 14) :
    Segment (Set.range c) (c i) (c (i-(d : Fin 14))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i-(j : Fin 14)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (sub_right_inj.mp (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 14),
      Nat.mod_eq_of_lt (by omega : k < 14)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    left
    push_cast
    rw [← sub_sub, sub_sub_cancel]

lemma routes (c : (cycleGraph 14).Copy G) {u v : V}
    (hu : u ∈ Set.range c) (hv : v ∈ Set.range c) :
    ∃ d : ℕ, d ≤ 7 ∧ (d = 0 → u = v) ∧ (d = 1 → G.Adj u v) ∧
      Segment (Set.range c) u v (d+1) ∧
      (0 < d → Segment (Set.range c) u v (15-d)) := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  have cases14 : ∀ i j : Fin 14, ∃ d : Fin 8,
      (d.val = 0 → i = j) ∧ (d.val = 1 → (cycleGraph 14).Adj i j) ∧
      ((i + (d.val : Fin 14) = j ∧ i - ((14-d.val : ℕ) : Fin 14) = j) ∨
       (i - (d.val : Fin 14) = j ∧ i + ((14-d.val : ℕ) : Fin 14) = j)) := by decide
  obtain ⟨d, h0, h1, hh⟩ := cases14 i j
  refine ⟨d.val, by omega, fun e => congrArg c (h0 e), fun e => c.toHom.map_adj (h1 e), ?_⟩
  rcases hh with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨h ▸ forward spec c i d.val (by omega), fun hd => by
      rw [show 15-d.val = 14-d.val+1 by omega, ← k]
      exact backward spec c i _ (by omega)⟩
  · exact ⟨h ▸ backward spec c i d.val (by omega), fun hd => by
      rw [show 15-d.val = 14-d.val+1 by omega, ← k]
      exact forward spec c i _ (by omega)⟩

/-- A segment that closes across two different polygons cannot be a 14-cycle:
that would give a second support through its first vertex. -/
lemma crossing {c : (cycleGraph 14).Copy G}
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (short : ∀ j, 3 ≤ j → j ≤ 16 → j ≠ 14 → ¬ cycleGraph j ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (p : Segment S x y n) (hn : 3 ≤ n) (h : G.Adj y x)
    (hx : x ∈ Set.range c) (hy : y ∉ Set.range c) : 18 ≤ n ∧ n % 2 = 0 := by
  obtain ⟨b,hb,hb'⟩ := finishSegment spec p hn h
  have he : n % 2 = 0 := by
    by_contra bad
    apply odd (n/2) (by omega)
    rw [show 2*(n/2)+1 = n by omega]
    exact ⟨b⟩
  refine ⟨?_, he⟩
  by_contra! lt
  by_cases eq : n = 14
  · subst n
    exact hy (uniq b c x hb hx ▸ hb')
  · exact short n hn (by omega) eq ⟨b⟩

lemma leave [Fintype V] [DecidableRel G.Adj] (c : (cycleGraph 14).Copy G)
    (deg : ∀ x, 3 ≤ G.degree x)
    (short : ∀ j, 3 ≤ j → j ≤ 16 → j ≠ 14 → ¬ cycleGraph j ⊑ G)
    (i : Fin 14) : ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
  classical
  have lt : ({c (i-1), c (i+1)} : Finset V).card < (G.neighborFinset (c i)).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; exact deg _)
  obtain ⟨y,hy,h⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have a := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, a, ?_⟩
  rintro ⟨j,rfl⟩
  have hn : ¬ (cycleGraph 14).Adj i j := by
    intro adj
    apply h
    have hij : j ∈ (cycleGraph 14).neighborSet i := adj
    rw [cycleGraph_neighborSet] at hij
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (show j = i-1 ∨ j = i+1 from hij).imp (congrArg c) (congrArg c)
  have far : ∀ i j : Fin 14, i ≠ j → ¬ (cycleGraph 14).Adj i j →
      ∃ r : Fin 8, 2 ≤ r.val ∧ (i + (r.val : Fin 14) = j ∨ i - (r.val : Fin 14) = j) := by decide
  obtain ⟨r,hr,hh⟩ := far i j (fun e => a.ne (congrArg c e)) hn
  have pp : Segment (Set.range c) (c i) (c j) (r.val+1) := by
    rcases hh with e|e
    · rw [← e]
      exact forward spec c i _ (by omega)
    · rw [← e]
      exact backward spec c i _ (by omega)
  exact short _ (by omega) (by omega) (by omega) ⟨(finishSegment spec pp (by omega) a.symm).choose⟩

lemma aim [Fintype V] [DecidableRel G.Adj] (c b : (cycleGraph 14).Copy G)
    (deg : ∀ x, 3 ≤ G.degree x)
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (short : ∀ j, 3 ≤ j → j ≤ 16 → j ≠ 14 → ¬ cycleGraph j ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    ∃ i : Fin 14, (i = (r : Fin 14) ∨ i = -(r : Fin 14)) ∧
      ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c ∧ y ∉ Set.range b := by
  obtain ⟨u, au, ou⟩ := leave spec c deg short (r : Fin 14)
  obtain ⟨v, av, ov⟩ := leave spec c deg short (-(r : Fin 14))
  by_cases bu : u ∈ Set.range b
  · by_cases bv : v ∈ Set.range b
    · have dis : Disjoint (Set.range c) (Set.range b) := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact ou (uniq b c x hy hx ▸ bu)
      obtain ⟨d,hd,_,_,q,_⟩ := routes spec b bu bv
      have eq : -(r : Fin 14) + ((2*r : ℕ) : Fin 14) = r := by
        rw [two_mul, Nat.cast_add, ← add_assoc, neg_add_cancel, zero_add]
      have p := forward spec c (-(r : Fin 14)) (2*r) (by omega)
      rw [eq] at p
      have hlen := (crossing spec (c := c) uniq short odd (joinSegments spec p q dis au)
        (by omega) av.symm ⟨_,rfl⟩ ov).1
      omega
    · exact ⟨_, Or.inr rfl, v, av, ov, bv⟩
  · exact ⟨_, Or.inl rfl, u, au, ou, bu⟩
/-- Route through polygons with turns 1,2,3,1,2,3,... . When choosing the exit,
avoid the polygon visited five steps earlier. Thus no return has period six. -/
lemma itinerary [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∀ y, ∃ c : (cycleGraph 14).Copy G, c 0 = y)
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (short : ∀ j, 3 ≤ j → j ≤ 16 → j ≠ 14 → ¬ cycleGraph j ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ (C : ℕ → (cycleGraph 14).Copy G) (I : ℕ → Fin 14),
      (∀ n : ℕ, I n = ((n%3+1 : ℕ) : Fin 14) ∨ I n = -((n%3+1 : ℕ) : Fin 14)) ∧
      (∀ n : ℕ, G.Adj (C n (I n)) (C (n+1) 0)) ∧
      (∀ n : ℕ, C (n+1) 0 ∉ Set.range (C n)) ∧
      (∀ n : ℕ, C (n+6) 0 ∉ Set.range (C n)) := by
  classical
  let A := (cycleGraph 14).Copy G
  let T := A × Fin 14 × V
  let P (n : ℕ) (v : V) (b : (cycleGraph 14).Copy G) (t : T) : Prop :=
    t.1 0 = v ∧
    (t.2.1 = ((n%3+1 : ℕ) : Fin 14) ∨ t.2.1 = -((n%3+1 : ℕ) : Fin 14)) ∧
    G.Adj (t.1 t.2.1) t.2.2 ∧ t.2.2 ∉ Set.range t.1 ∧ t.2.2 ∉ Set.range b
  have go (n v b) : ∃ t, P n v b t := by
    obtain ⟨c,hc⟩ := cover v
    obtain ⟨i,hi,y,hy,hc',hb⟩ := aim spec c b deg uniq short odd (n%3+1) (by omega) (by omega)
    exact ⟨(c,i,y),hc,hi,hy,hc',hb⟩
  let start := (cover x).choose
  let step (n : ℕ) (f : ∀ m : ℕ, m < n → T) : T :=
    (go n (if h : 0 < n then (f (n-1) (by omega)).2.2 else x)
      (if h : 5 ≤ n then (f (n-5) (by omega)).1 else start)).choose
  let F (n : ℕ) : T := Nat.strongRecOn (motive := fun _ => T) n step
  have good (n : ℕ) : P n (if 0 < n then (F (n-1)).2.2 else x)
      (if 5 ≤ n then (F (n-5)).1 else start) (F n) := by
    have e : F n = step n (fun m _ => F m) := Nat.strongRecOn_eq (motive := fun _ => T) step n
    rw [e]
    simp only [step, dite_eq_ite]
    exact (go _ _ _).choose_spec
  have next (n : ℕ) : (F (n+1)).1 0 = (F n).2.2 := by
    simpa only [Nat.zero_lt_succ, if_true, Nat.add_sub_cancel] using (good (n+1)).1
  refine ⟨fun n => (F n).1, fun n => (F n).2.1, fun n => (good n).2.1, ?_, ?_, ?_⟩
  · intro n
    rw [next]
    exact (good n).2.2.1
  · intro n
    rw [next]
    exact (good n).2.2.2.1
  · intro n
    rw [next (n+5)]
    simpa only [show 5 ≤ n+5 by omega, if_true, Nat.add_sub_cancel] using (good (n+5)).2.2.2.2

lemma turn (c : (cycleGraph 14).Copy G) (i : Fin 14) (r : ℕ) (hr : 1 ≤ r) (h : r ≤ 3)
    (hi : i = (r : Fin 14) ∨ i = -(r : Fin 14)) (l : ℕ) (hl : l = r+1 ∨ l = 15-r) :
    Segment (Set.range c) (c 0) (c i) l := by
  have f := forward spec c 0 r (by omega)
  have b := backward spec c 0 r (by omega)
  have f' := forward spec c 0 (14-r) (by omega)
  have b' := backward spec c 0 (14-r) (by omega)
  have eq : ((14-r : ℕ) : Fin 14) = -(r : Fin 14) := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl <;> decide
  rw [eq, zero_add] at f'
  rw [eq, zero_sub, neg_neg] at b'
  rw [zero_add] at f
  rw [zero_sub] at b
  rcases hi with rfl|rfl <;> rcases hl with rfl|rfl
  · exact f
  · rw [show 15-r = 14-r+1 by omega]
    exact b'
  · exact b
  · rw [show 15-r = 14-r+1 by omega]
    exact f'

/- Extend the initial arc through n complete turns, prescribing how many turns
of each residue use the longer arc. Vertex counts add across the joining edges. -/
set_option maxHeartbeats 3000000 in
lemma chain (C : ℕ → (cycleGraph 14).Copy G) (I : ℕ → Fin 14)
    (dir : ∀ n : ℕ, I n = ((n%3+1 : ℕ) : Fin 14) ∨ I n = -((n%3+1 : ℕ) : Fin 14))
    (adj : ∀ n, G.Adj (C n (I n)) (C (n+1) 0))
    (s n l : ℕ) (start : Segment (Set.range (C s)) x (C s (I s)) l)
    (sep : ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)))
    (a b c : ℕ) (ha : a + (s+3)/3 = (s+n+3)/3) (hb : b + (s+2)/3 = (s+n+2)/3)
    (hc : c + (s+1)/3 = (s+n+1)/3)
    (i j k : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n ∧ v ∈ Set.range (C m)) ∧
      Segment S x (C (s+n) (I (s+n))) (2*a+3*b+4*c+12*i+10*j+8*k+l) := by
  induction n generalizing a b c i j k with
  | zero =>
    have he : 2*a+3*b+4*c+12*i+10*j+8*k+l = l := by omega
    rw [he, add_zero]
    exact ⟨_,fun v hv => ⟨s,le_rfl,le_rfl,hv⟩,start⟩
  | succ n ih =>
    have add (a' b' c' i' j' k' d : ℕ)
        (ha' : a' + (s+3)/3 = (s+n+3)/3) (hb' : b' + (s+2)/3 = (s+n+2)/3)
        (hc' : c' + (s+1)/3 = (s+n+1)/3)
        (hi' : i' ≤ a') (hj' : j' ≤ b') (hk' : k' ≤ c')
        (hd : d = (s+n+1)%3+1+1 ∨ d = 15-((s+n+1)%3+1))
        (hlen : 2*a+3*b+4*c+12*i+10*j+8*k+l = 2*a'+3*b'+4*c'+12*i'+10*j'+8*k'+l+d) :
        ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n.succ ∧ v ∈ Set.range (C m)) ∧
          Segment S x (C (s+n.succ) (I (s+n.succ))) (2*a+3*b+4*c+12*i+10*j+8*k+l) := by
      obtain ⟨S,hs,p⟩ := ih (fun u v hu hv h => sep u v hu hv (by omega)) a' b' c'
        ha' hb' hc' i' j' k' hi' hj' hk'
      have ds : Disjoint S (Set.range (C (s+n+1))) := by
        apply Set.disjoint_left.mpr
        intro v hv
        obtain ⟨m,hm,hm',h⟩ := hs v hv
        exact Set.disjoint_left.mp (sep m _ hm (by omega) (by omega)) h
      have q := turn spec (C (s+n+1)) _ _ (by omega) (by omega) (dir (s+n+1)) d hd
      rw [hlen]
      refine ⟨_,?_,joinSegments spec p q ds (adj (s+n))⟩
      rintro v (h|h)
      · obtain ⟨m,hm,hm',hv⟩ := hs v h
        exact ⟨m,hm,by omega,hv⟩
      · exact ⟨s+n+1,by omega,le_rfl,h⟩
    have cases3 : (s+n+1)%3 = 0 ∨ (s+n+1)%3 = 1 ∨ (s+n+1)%3 = 2 := by omega
    rcases cases3 with h|h|h
    · by_cases z : i = 0
      · apply add (a-1) b c i j k 2 <;> omega
      · apply add (a-1) b c (i-1) j k 14 <;> omega
    · by_cases z : j = 0
      · apply add a (b-1) c i j k 3 <;> omega
      · apply add a (b-1) c i (j-1) k 13 <;> omega
    · by_cases z : k = 0
      · apply add a b (c-1) i j k 4 <;> omega
      · apply add a b (c-1) i j (k-1) 12 <;> omega

set_option maxHeartbeats 2000000 in
lemma unique_fourteen_aux [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∀ y, ∃ c : (cycleGraph 14).Copy G, c 0 = y)
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (girth : ∀ j, 3 ≤ j → j < 14 → ¬ cycleGraph j ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4,by decide,h16⟩
  have short (j : ℕ) (hj : 3 ≤ j) (hu : j ≤ 16) (hne : j ≠ 14) : ¬ cycleGraph j ⊑ G := by
    rcases (show j < 14 ∨ j = 15 ∨ j = 16 by omega) with h|rfl|rfl
    · exact girth j hj h
    · exact odd 7 (by decide)
    · exact h16
  obtain ⟨C,I,dir,adj,step,skip⟩ := itinerary spec x deg cover uniq short odd
  obtain ⟨s,n,hn,hskip,back,sep⟩ := first_return C uniq step skip
  obtain ⟨d,hd,_,_,p,q⟩ := routes spec (C s) back (show C s (I s) ∈ Set.range (C s) from ⟨_,rfl⟩)
  let a := (s+n+3)/3 - (s+3)/3
  let b := (s+n+2)/3 - (s+2)/3
  let c := (s+n+1)/3 - (s+1)/3
  have ha : a + (s+3)/3 = (s+n+3)/3 := by unfold a; omega
  have hb : b + (s+2)/3 = (s+n+2)/3 := by unfold b; omega
  have hc : c + (s+1)/3 = (s+n+1)/3 := by unfold c; omega
  have total : a+b+c=n := by omega
  have run (l : ℕ) (h : Segment (Set.range (C s)) (C (s+n+1) 0) (C s (I s)) l) :=
    chain spec C I dir adj s n l h sep a b c ha hb hc
  obtain ⟨S,_,path⟩ := run _ p 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have outside : C (s+n) (I (s+n)) ∉ Set.range (C s) :=
    Set.disjoint_left.mp (sep s (s+n) le_rfl (by omega) le_rfl).symm ⟨_,rfl⟩
  obtain ⟨lo,ev⟩ := crossing spec (c := C s) uniq short odd path (by omega) (adj (s+n)) back outside
  simp only [mul_zero, add_zero] at lo ev
  obtain ⟨i,j,k,l,e,hi,hj,hk,hl,he,len⟩ := select_length a b c d hd (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) lo ev
  have ini : Segment (Set.range (C s)) (C (s+n+1) 0) (C s (I s)) l := by
    rcases hl with rfl|⟨pos,rfl⟩
    · exact p
    · exact q pos
  obtain ⟨_,_,long⟩ := run l ini i j k hi hj hk
  refine ⟨e,he,?_⟩
  rw [← len]
  exact ⟨(finishSegment spec long (by omega) (adj (s+n))).choose⟩

end Segments

/-- No vertex transitivity, connectivity or upper degree bound is required. The
14-cycles must cover the vertices, with all copies at a vertex having the same support. -/
theorem unique_fourteen [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∀ y, ∃ c : (cycleGraph 14).Copy G, y ∈ Set.range c)
    (uniq : ∀ a b : (cycleGraph 14).Copy G, ∀ v, v ∈ Set.range a → v ∈ Set.range b →
      Set.range a = Set.range b)
    (girth : ∀ j, 3 ≤ j → j < 14 → ¬ cycleGraph j ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have rooted (y : V) : ∃ c : (cycleGraph 14).Copy G, c 0 = y := by
    obtain ⟨c,i,rfl⟩ := cover y
    exact based c i
  apply unique_fourteen_aux (Segment := fun S x y n =>
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) _ x deg rooted uniq girth odd
  exact fun _ _ _ _ => Iff.rfl

end Fourteen

/-- No 14-cycle. In this branch the girth is at least eighteen. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 12 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    258 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ cycleGraph 14 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- There are two different, intersecting supports of 14-cycles. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 12 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    258 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ c d : (cycleGraph 14).Copy G, ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d ∧
      Set.range c ≠ Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H3 := by
  intro absent overlap V G _ _ conn bridge deg vt bip odd h4 h6 h8 h10 h12 h16
    even size np nt ni
  by_cases h : cycleGraph 14 ⊑ G
  · obtain ⟨c⟩ := h
    by_cases common : ∃ c d : (cycleGraph 14).Copy G, ∃ v, v ∈ Set.range c ∧
        v ∈ Set.range d ∧ Set.range c ≠ Set.range d
    · exact overlap V G conn bridge deg vt bip odd h4 h6 h8 h10 h12 h16 even size np nt ni common
    have cover (v : V) : ∃ d : (cycleGraph 14).Copy G, v ∈ Set.range d := by
      obtain ⟨g,hg⟩ := vt (c 0) v
      exact ⟨g.toCopy.comp c,0,hg⟩
    refine Fourteen.unique_fourteen (G := G) (c 0) (fun v => (deg v).ge) cover ?_ ?_ odd
    · intro a b v ha hb
      exact Classical.byContradiction fun e => common ⟨a,b,v,ha,hb,e⟩
    · intro j hj lt
      by_cases ho : j % 2 = 1
      · have z := odd (j/2) (by omega)
        rwa [show 2*(j/2)+1=j by omega] at z
      · rcases (show j=4 ∨ j=6 ∨ j=8 ∨ j=10 ∨ j=12 by omega) with rfl|rfl|rfl|rfl|rfl
        · exact h4
        · exact h6
        · exact h8
        · exact h10
        · exact h12
  · exact absent V G conn bridge deg vt bip odd h4 h6 h8 h10 h12 h16 even size np nt ni h

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R1
