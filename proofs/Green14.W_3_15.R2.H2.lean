import OMAReductions.R_Green14_W_3_15_R2
import Mathlib

/-
Green14.W_3_15.R2.H2. Derived from Augustjoe PR #239003 and MirrorCore
(Apache 2.0), building on the W(3,13) search and @KoaOkano’s R2 statement.
Reflect a symmetric gap, split the possible placements when needed, and
deduce shorter positive rows before treating the small gaps.
The PLift grouping follows upstream Green14.W_3_15.R2.H2.R2.H1.R9.H2
(blob 4a861f5b14af37443a47fd758586b2e39333a4a8, Apache 2.0).
-/

/- Adapted from Augustjoe, MirrorCore and the W(3,13) checker, Apache 2.0. -/
namespace Green14KernelCertificate

def HasProgression (n blue : Nat) (c : Nat → Bool) : Prop :=
  ∃ (color : Bool) (a d : Nat), 0 < d ∧ a + (if color then 2 else blue - 1) * d < n ∧
    ∀ t < (if color then 3 else blue), c (a + t * d) = color

end Green14KernelCertificate

namespace Green14KernelCertificate.HitSearch
def Certified (n : Nat) (units : List (Nat × Bool)) : Prop :=
  ∀ c : Nat → Bool, (∀ l ∈ units, l.1 < n ∧ c l.1 = l.2) → HasProgression n 15 c

theorem joinCertified {n i : Nat} {units : List (Nat × Bool)} (hi : i < n)
    (yes : Certified n ((i, true) :: units)) (no : Certified n ((i, false) :: units)) :
    Certified n units := by
  intro c h
  have extend {b : Bool} (hb : c i = b) (l : Nat × Bool) (hl : l ∈ (i, b) :: units) :
      l.1 < n ∧ c l.1 = l.2 := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨hi, hb⟩
    · exact h l hl
  cases hb : c i with
  | false => exact no c (extend hb)
  | true => exact yes c (extend hb)

inductive Cut where
  | leaf
  | split (point : Nat) (yes no : Cut)

/- A preorder word. A zero bit is a leaf, and one bit followed by
   eight coordinate bits is a fork. No property of the word is trusted.
   All later rules operate on the resulting ordinary binary tree. -/
def Cut.rapid : Nat → Nat → Cut × Nat
  | 0,w => (.leaf,w)
  | k+1,w =>
    let t := Nat.shiftRight w 1
    match Nat.beq (Nat.land w 1) 0 with
    | true => (.leaf,t)
    | false =>
      let l := Cut.rapid k (Nat.shiftRight w 9)
      let r := Cut.rapid k l.2
      (.split (Nat.land t 255) l.1 r.1,r.2)

end Green14KernelCertificate.HitSearch

/- Experimental parallel propagation. Based on the Apache 2.0 checker from
   https://github.com/lefttosolve2/open-math-agents/blob/2e3b3e3a6c49cdc168c04a861c9e94cd3973c0e1/proofs/Green14.W_3_15.R2.H2.R2.H1.R9.H2.lean
   and its source at 3a2fa1ceb04884600ef7048eb69a9703c663a784.
   The masks below use an asymmetric one-step guard and exact start ranges.
   These definitions alone establish no logical certificate. -/
namespace Green14Lanes

def low (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 230 n))

def gather (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => gather f k (Nat.lor a (f (Nat.add k 1)))

end Green14Lanes

/- Proofs use only the core library. The invariant is conditional on any
   *one* genuine lane. Other lanes may already contain contradictory facts. -/
namespace Green14Lanes

def Bit (m i : Nat) : Prop := m.testBit i = true

theorem bor {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _
  simp [Bit]

theorem band {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _
  simp [Bit]

theorem down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _
  simp [Bit, Nat.add_comm]

theorem up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

theorem blow {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one]

theorem belongs {g n i} (h : Bit (tiles g (low n)) i) :
    ∃ j x, i = 230*j+x ∧ x < n := by
  induction g generalizing i with
  | zero => exact ⟨0, i, by omega, blow.mp h⟩
  | succ g ih =>
    rw [tiles, bor, up, show Nat.shiftLeft 230 g = 230 * 2^g from Nat.shiftLeft_eq _ _] at h
    rcases h with l | ⟨hgt, r⟩
    · exact ih l
    · obtain ⟨j,x,he,hx⟩ := ih r
      exact ⟨2^g+j,x,by omega,hx⟩

def Fits (n m : Nat) : Prop := ∀ i, Bit m i → ∃ k x, i = 230*k+x ∧ x < n
def Holds (n j : Nat) (c : Nat → Bool) (color : Bool) (m : Nat) : Prop :=
  ∀ x, x < n → Bit m (230*j+x) → c x = color

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  (∀ a d, 0 < d → a+2*d < n → c a = true → c (a+d) = true → c (a+2*d) = true → False) ∧
  (∀ a d, 0 < d → a+14*d < n → ∃ t < 15, c (a+t*d) = true)

variable {n j d r b g : Nat} {c : Nat → Bool}

/- A run is consulted only after proving that its entire range is in the
   selected lane. A demand carries a range witness for *every* lane so that
   no recursive split can move an obligation into the next board. -/
def Run (n j : Nat) (c : Nat → Bool) (d k m : Nat) : Prop :=
  ∀ x, x+k*d < n+d → Bit m (230*j+x) → ∀ t < k, c (x+t*d) = false

def Need (n j : Nat) (c : Nat → Bool) (d k m : Nat) : Prop :=
  ∀ i, Bit m i → ∃ l x, i = 230*l+x ∧ x+k*d < n+d ∧
    (l = j → ∃ t < k, c (x+t*d) = true)

variable {p q a m : Nat}

theorem run1 (hb : Holds n j c false b) : Run n j c d 1 b := by
  intro x hx h t ht
  rw [Nat.one_mul] at hx
  rw [show t=0 by omega, Nat.zero_mul, Nat.add_zero]
  exact hb _ (by omega) h

theorem runJoin (ha : Run n j c d p a) (hb : Run n j c d q b) :
    Run n j c d (p+q) (Nat.land a (Nat.shiftRight b (p*d))) := by
  intro x hx h t ht
  rw [Nat.add_mul] at hx
  rw [band, down, Nat.add_assoc] at h
  by_cases hp : t < p
  · exact ha _ (by omega) h.1 t hp
  · have hq := hb _ (by omega) h.2 (t-p) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t))] at hq
    exact hq

theorem needOr (ha : Need n j c d p a) (hb : Need n j c d p b) :
    Need n j c d p (Nat.lor a b) :=
  fun i h => (bor.mp h).elim (ha i) (hb i)

theorem needLeft (hm : Need n j c d (p+q) m) (hb : Run n j c d q b) :
    Need n j c d p (Nat.land m (Nat.shiftRight b (p*d))) := by
  intro i hi
  rw [band, down] at hi
  obtain ⟨l,x,rfl,hx,hr⟩ := hm i hi.1
  rw [Nat.add_mul] at hx
  refine ⟨l,x,rfl,by omega,?_⟩
  rintro rfl
  obtain ⟨t,ht,hc⟩ := hr rfl
  by_cases hp : t < p
  · exact ⟨t,hp,hc⟩
  · have hbit := hi.2
    rw [Nat.add_assoc] at hbit
    have hq := hb _ (by omega) hbit (t-p) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t)), hc] at hq
    contradiction

theorem needRight (hm : Need n j c d (p+q) m) (hb : Run n j c d p b) :
    Need n j c d q (Nat.shiftLeft (Nat.land m b) (p*d)) := by
  intro i hi
  rw [up, band] at hi
  obtain ⟨l,x,he,hx,hr⟩ := hm _ hi.2.1
  rw [Nat.add_mul] at hx
  refine ⟨l,x+p*d,by rw [← Nat.add_assoc, ← he, Nat.sub_add_cancel hi.1],
    by rw [Nat.add_assoc]; exact hx,?_⟩
  rintro rfl
  obtain ⟨t,ht,hc⟩ := hr rfl
  by_cases hp : t < p
  · have ht' := hi.2.2
    rw [he] at ht'
    have hq := hb _ (by omega) ht' t hp
    rw [hc] at hq
    contradiction
  · refine ⟨t-p,by omega,?_⟩
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t))]
    exact hc

theorem needAll (hc : Avoids n c) (hd : 0 < d) :
    Need n j c d 15 (tiles g (low (Nat.sub n (Nat.mul 14 d)))) := by
  intro i h
  obtain ⟨l,x,he,hx⟩ := belongs h
  change x < n - 14*d at hx
  exact ⟨l,x,he,by omega, fun _ => hc.2 x d hd (by omega)⟩

theorem need_one (hn : n ≤ 218) (h : Need n j c d 1 m) :
    Fits n m ∧ Holds n j c true m := by
  constructor
  · intro i hi
    obtain ⟨k,y,he,hy,_⟩ := h i hi
    rw [Nat.one_mul] at hy
    exact ⟨k,y,he,by omega⟩
  · intro x hx hm
    obtain ⟨k,y,he,hy,hr⟩ := h _ hm
    rw [Nat.one_mul] at hy
    have hkj : k = j := by omega
    have hyx : y = x := by omega
    obtain ⟨t,ht,hc⟩ := hr hkj
    rw [hyx, show t=0 by omega, Nat.zero_mul, Nat.add_zero] at hc
    exact hc

theorem gather_cases (f : Nat → Nat) (k acc : Nat) {i : Nat}
    (h : Bit (gather f k acc) i) : Bit acc i ∨ ∃ d, 0 < d ∧ d ≤ k ∧ Bit (f d) i := by
  induction k generalizing acc with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [gather] at h
    rcases ih _ h with h' | ⟨d,hd,hl,hb⟩
    · rcases bor.mp h' with hacc | htop
      · exact Or.inl hacc
      · exact Or.inr ⟨k+1, by omega, Nat.le_refl _, htop⟩
    · exact Or.inr ⟨d,hd,by omega,hb⟩

end Green14Lanes

/- Work in lanes of P=230 bits. Divide 1..108 into groups p+1..p+12.
   Before testing one group, thin the three copies of the red board to
   [0,n-2p), [p,n-p), [2p,n). Only twelve guard bits are needed. -/
namespace Green14Lanes

def slice (n g p a r : Nat) : Nat :=
  Nat.land r (Nat.shiftLeft (tiles g (low (Nat.sub n (Nat.mul 2 p)))) a)

def bans3 (d early middle late : Nat) : Nat :=
  Nat.lor
    (Nat.lor (Nat.shiftRight (Nat.land middle (Nat.shiftRight late d)) d)
      (Nat.shiftLeft (Nat.land middle (Nat.shiftLeft early d)) d))
    (Nat.land (Nat.shiftLeft early d) (Nat.shiftRight late d))

def stripe (n g p r b : Nat) : Nat :=
  let early := slice n g p 0 r
  let middle := slice n g p p r
  let late := slice n g p (Nat.mul 2 p) r
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor b (bans3 (Nat.add p 12) early middle late)) (bans3 (Nat.add p 11) early middle late)) (bans3 (Nat.add p 10) early middle late)) (bans3 (Nat.add p 9) early middle late)) (bans3 (Nat.add p 8) early middle late)) (bans3 (Nat.add p 7) early middle late)) (bans3 (Nat.add p 6) early middle late)) (bans3 (Nat.add p 5) early middle late)) (bans3 (Nat.add p 4) early middle late)) (bans3 (Nat.add p 3) early middle late)) (bans3 (Nat.add p 2) early middle late)) (bans3 (Nat.add p 1) early middle late))

def sweep (n g r : Nat) : Nat → Nat → Nat
  | 0,b => b
  | k+1,b => sweep n g r k (stripe n g (Nat.mul 12 k) r b)

variable {n g p r b j d a i : Nat} {c : Nat → Bool}

theorem sliced (h : Bit (slice n g p a r) i) :
    ∃ k y, i = 230*k+y ∧ a ≤ y ∧ y+2*p < n+a ∧ Bit r (230*k+y) := by
  obtain ⟨hr,h'⟩ := band.mp h
  obtain ⟨le,hv⟩ := up.mp h'
  obtain ⟨k,x,he,hx⟩ := belongs hv
  change x < n - 2*p at hx
  have eq : i = 230*k+(x+a) := by omega
  exact ⟨k,x+a,eq,by omega,by omega,by rwa [← eq]⟩

theorem bans3_sound (hn : n ≤ 218) (hc : Avoids n c) (hr : Holds n j c true r)
    (hd : p < d) (small : d ≤ p+12) :
    Holds n j c false (bans3 d (slice n g p 0 r) (slice n g p p r)
      (slice n g p (2*p) r)) := by
  intro x hx h
  cases hcx : c x with
  | false => rfl
  | true =>
    exfalso
    unfold bans3 at h
    simp only [bor,band,down,up] at h
    rcases h with ((⟨hm,ht⟩ | ⟨le,hm,le',hf⟩) | ⟨⟨le,hf⟩,ht⟩)
    · obtain ⟨k,y,ey,hy,hy',my⟩ := sliced hm
      obtain ⟨l,z,ez,hz,hz',tz⟩ := sliced ht
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      rw [show y = x+d by omega] at my
      rw [show z = x+2*d by omega] at tz
      exact hc.1 x d (by omega) (by omega) hcx (hr _ (by omega) my) (hr _ (by omega) tz)
    · obtain ⟨k,y,ey,hy,hy',my⟩ := sliced hm
      obtain ⟨l,z,ez,hz,hz',fz⟩ := sliced hf
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      apply hc.1 z d (by omega) (by omega) (hr _ (by omega) fz)
      · rw [show z+d=y by omega]
        exact hr _ (by omega) my
      · rwa [show z+2*d=x by omega]
    · obtain ⟨k,y,ey,hy,hy',fy⟩ := sliced hf
      obtain ⟨l,z,ez,hz,hz',tz⟩ := sliced ht
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      apply hc.1 y d (by omega) (by omega) (hr _ (by omega) fy)
      · rwa [show y+d=x by omega]
      · rw [show y+2*d=z by omega]
        exact hr _ (by omega) tz

theorem stripe_sound (hn : n ≤ 218) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c false (stripe n g p r b) := by
  intro x hx h
  unfold stripe at h
  rcases gather_cases (fun t => bans3 (Nat.add p t) (slice n g p 0 r) (slice n g p p r) (slice n g p (2*p) r)) 12 b h with old | ⟨t,ht,hb',new⟩
  · exact hb _ hx old
  · exact bans3_sound (p:=p) (d:=p+t) (g:=g) hn hc hr (by omega) (by omega) x hx new

theorem sweep_sound (hn : n ≤ 218) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) (k : Nat) :
    Holds n j c false (sweep n g r k b) := by
  induction k generalizing b with
  | zero => exact hb
  | succ k ih => exact ih (stripe_sound hn hc hr hb)

end Green14Lanes

/- Concatenate after Lanes.lean for a standalone core-library test.
   Stable routing uses an untrusted parallel prefix count. Only the disjoint
   extraction and range checks matter for proof of coverage. -/
namespace Green14Lanes

def Sparse (v : Nat) := ∀ i, Bit v i → ∃ j, i = 230*j

def spread (v : Nat) := Nat.sub (Nat.shiftLeft v 230) v

theorem spread_eq (v : Nat) : spread v = v * (2^230 - 1) := by
  change (v <<< 230) - v = _
  rw [Nat.shiftLeft_eq, Nat.mul_sub, Nat.mul_one]

theorem sparseMod {v} (h : Sparse v) :
    v % 2^230 = if v.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i = 0
  · subst i
    cases hb : v.testBit 0 <;> simp
  · have he : (if v.testBit 0 then 1 else 0 : Nat).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have : 2^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      split <;> omega
    rw [he]
    by_cases hlo : i < 230
    · have hv : v.testBit i = false := by
        cases hb : v.testBit i with
        | false => rfl
        | true =>
          obtain ⟨j,hj⟩ := h i hb
          omega
      simp [hv]
    · simp [hlo]

theorem sparseDiv {v} (h : Sparse v) : Sparse (v / 2^230) := by
  intro i hi
  unfold Bit at hi
  rw [Nat.testBit_div_two_pow] at hi
  obtain ⟨j,hj⟩ := h _ hi
  exact ⟨j-1,by omega⟩

theorem lowProduct {v} (h : Sparse v) : v % 2^230 * (2^230-1) < 2^230 := by
  rw [sparseMod h]
  have hp := Nat.two_pow_pos 230
  split
  · rw [Nat.one_mul]
    exact Nat.sub_lt hp (by decide)
  · rw [Nat.zero_mul]
    exact hp

theorem spread_at {v} (h : Sparse v) (j x : Nat) (hx : x < 230) :
    Bit (spread v) (230*j+x) ↔ Bit v (230*j) := by
  induction j generalizing v with
  | zero =>
    have lt := lowProduct h
    unfold Bit
    rw [spread_eq, ← Nat.div_add_mod v (2^230), Nat.add_mul, Nat.mul_assoc,
        Nat.testBit_two_pow_mul_add _ lt, Nat.div_add_mod, Nat.mul_zero, Nat.zero_add,
        if_pos hx, sparseMod h]
    cases hb : v.testBit 0
    · simp
    · change (2^230 - 1 : Nat).testBit x = true ↔ true = true
      rw [Nat.testBit_two_pow_sub_one]
      simp [hx]
  | succ j ih =>
    have lt := lowProduct h
    have recu := ih (sparseDiv h)
    unfold Bit at recu ⊢
    rw [spread_eq, ← Nat.div_add_mod v (2^230), Nat.add_mul, Nat.mul_assoc,
        Nat.testBit_two_pow_mul_add _ lt, Nat.div_add_mod, if_neg (by omega),
        show 230*(j+1)+x-230 = 230*j+x by omega]
    rw [spread_eq, Nat.testBit_div_two_pow, show 230*j+230=230*(j+1) by omega] at recu
    exact recu

theorem sparseRoots (g : Nat) : Sparse (tiles g 1) := by
  intro i h
  have he : (1:Nat) = low 1 := rfl
  rw [he] at h
  obtain ⟨k,x,he',hx⟩ := belongs h
  exact ⟨k,by omega⟩

theorem sparseLand {v w} (h : Sparse v) : Sparse (Nat.land v w) :=
  fun i hi => h i (band.mp hi).1

theorem sparseDrop {v} (h : Sparse v) (jump : Nat) :
    Sparse (Nat.shiftRight v (230*jump)) := by
  intro i hi
  obtain ⟨j,hj⟩ := h _ (down.mp hi)
  exact ⟨j-jump,by omega⟩

theorem bxor {v w i} : Bit (Nat.xor v w) i ↔ (Bit v i ↔ ¬ Bit w i) := by
  change Bit (v ^^^ w) i ↔ _
  cases h : v.testBit i <;> cases h' : w.testBit i <;> simp [Bit,Nat.testBit_xor,h,h']

theorem sparseXor {v w} (h : Sparse v) (h' : Sparse w) : Sparse (Nat.xor v w) := by
  intro i hi
  by_cases hp : Bit v i
  · exact h _ hp
  · by_cases hq : Bit w i
    · exact h' _ hq
    · exact False.elim (hp ((bxor.mp hi).mpr hq))

theorem zeroBit {i : Nat} : ¬ Bit 0 i := by simp [Bit]

def route (jump stay dest v : Nat) : Nat :=
  Nat.lor (Nat.land v (spread stay)) (Nat.land (Nat.shiftRight v (230*jump)) (spread dest))

structure Bundle where
  keep : Nat
  rank : Nat
  red : Nat
  blue : Nat

def hop (k : Nat) (s : Bundle) : Option Bundle :=
  let jump := Nat.shiftLeft 1 k
  let dist := Nat.mul 230 jump
  let move := Nat.land s.keep (Nat.shiftRight s.rank k)
  let stay := Nat.xor s.keep move
  let dest := Nat.shiftRight move dist
  let bad := Nat.lor (Nat.land move (low dist)) (Nat.land stay dest)
  match Nat.beq bad 0 with
  | false => none
  | true =>
    some ⟨Nat.lor stay dest, route jump stay dest s.rank, route jump stay dest s.red,
      route jump stay dest s.blue⟩

def Network : Nat → Nat → Bundle → Option Bundle
  | 0, _, s => some s
  | k+1, pos, s =>
    match hop pos s with
    | none => none
    | some t => Network k (Nat.add pos 1) t

variable {n j jump stay dest v : Nat} {c : Nat → Bool} {col : Bool}

theorem routeStay (hn : n ≤ 218) (hd : Sparse dest) (no : ¬ Bit dest (230*j))
    (hv : Holds n j c col v) : Holds n j c col (route jump stay dest v) := by
  intro x hx hb
  rcases bor.mp hb with hw | hm
  · exact hv x hx (band.mp hw).1
  · exact False.elim (no ((spread_at hd j x (by omega)).mp (band.mp hm).2))

theorem routeMove (hn : n ≤ 218) (hs : Sparse stay) (hj : jump ≤ j)
    (no : ¬ Bit stay (230*(j-jump))) (hv : Holds n j c col v) :
    Holds n (j-jump) c col (route jump stay dest v) := by
  intro x hx hb
  rcases bor.mp hb with hw | hm
  · exact False.elim (no ((spread_at hs _ x (by omega)).mp (band.mp hw).2))
  · have hh := down.mp (band.mp hm).1
    rw [show 230*(j-jump)+x+230*jump=230*j+x by omega] at hh
    exact hv x hx hh

def Covered (n : Nat) (c : Nat → Bool) (s : Bundle) : Prop :=
  Sparse s.keep ∧ ∃ j, Bit s.keep (230*j) ∧ Holds n j c true s.red ∧ Holds n j c false s.blue

theorem hop_sound (hn : n ≤ 218) {s t : Bundle} {k : Nat} (hs : Covered n c s)
    (h : hop k s = some t) : Covered n c t := by
  obtain ⟨hsp,j,hj,hr,hb⟩ := hs
  let a := Nat.shiftLeft 1 k
  let move := Nat.land s.keep (Nat.shiftRight s.rank k)
  let left := Nat.xor s.keep move
  let gone := Nat.shiftRight move (230*a)
  have hm : Sparse move := sparseLand hsp
  have hl := sparseXor hsp hm
  have hg := sparseDrop hm a
  unfold hop at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i good
    have he : Nat.lor (Nat.land move (low (230*a))) (Nat.land left gone) = 0 :=
      Nat.eq_of_beq_eq_true good
    have disj (i : Nat) (f : Bit left i) (g : Bit gone i) : False := by
      apply zeroBit (i:=i)
      rw [← he]
      exact bor.mpr (Or.inr (band.mpr ⟨f,g⟩))
    cases h
    constructor
    · intro i hi
      exact (bor.mp hi).elim (hl _) (hg _)
    · by_cases hp : Bit move (230*j)
      · have ha : a ≤ j := by
          by_cases hlt : j < a
          · exfalso
            apply zeroBit (i:=230*j)
            rw [← he]
            exact bor.mpr (Or.inl (band.mpr ⟨hp,blow.mpr (by omega)⟩))
          · omega
        have hdest : Bit gone (230*(j-a)) := by
          apply down.mpr
          rwa [show 230*(j-a)+230*a=230*j by omega]
        have hnot := fun f => disj _ f hdest
        exact ⟨j-a, bor.mpr (Or.inr hdest), routeMove hn hl ha hnot hr, routeMove hn hl ha hnot hb⟩
      · have hleft : Bit left (230*j) := bxor.mpr ⟨fun _ => hp,fun _ => hj⟩
        have hnot := disj _ hleft
        exact ⟨j,bor.mpr (Or.inl hleft),routeStay hn hg hnot hr,routeStay hn hg hnot hb⟩

theorem network_sound (hn : n ≤ 218) {s t : Bundle} {k pos : Nat} (hs : Covered n c s)
    (h : Network k pos s = some t) : Covered n c t := by
  induction k generalizing pos s with
  | zero =>
    rw [Network] at h
    cases h
    exact hs
  | succ k ih =>
    rw [Network] at h
    split at h
    · contradiction
    · rename_i he
      exact ih (hop_sound hn hs he) h

theorem root_bit {g j : Nat} (hj : j < 2^g) : Bit (tiles g 1) (230*j) := by
  induction g generalizing j with
  | zero =>
    have hj' : j = 0 := by simpa using hj
    subst j
    rfl
  | succ g ih =>
    rw [tiles, bor, up, show Nat.shiftLeft 230 g = 230*2^g from Nat.shiftLeft_eq _ _]
    rw [Nat.pow_succ] at hj
    by_cases hl : j < 2^g
    · exact Or.inl (ih hl)
    · exact Or.inr ⟨by omega, by rw [show 230*j-230*2^g=230*(j-2^g) by omega]; exact ih (by omega)⟩

section
variable {a b i : Nat}
theorem bit_parity : Bit a i ↔ a / 2^i % 2 = 1 := by
  simp only [Bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem clear_above (off : ¬ Bit a i) (on : Bit (a+b) i) :
    (a+b)/2^(i+1) = a/2^(i+1) + b/2^(i+1) := by
  rw [bit_parity] at off on
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  rw [Nat.add_div (Nat.two_pow_pos i)] at on ⊢
  by_cases h : 2^i ≤ a % 2^i + b % 2^i
  · simp only [if_pos h] at on ⊢
    omega
  · simp only [if_neg h] at on ⊢
    omega

theorem clear_interval {s t : Nat} (lo : s ≤ t)
    (start : (a+b)/2^s = a/2^s + b/2^s)
    (span : ∀ i, s ≤ i → i ≤ t → ¬ Bit b i) :
    Bit (a+b) t ↔ Bit a t := by
  have clear (i : Nat) (hl : s ≤ i) (hh : i ≤ t) :
      (a+b)/2^i = a/2^i + b/2^i := by
    induction i with
    | zero =>
      have hs : s = 0 := by omega
      subst s
      exact start
    | succ i ih =>
      by_cases h : s = i+1
      · rw [← h]; exact start
      have hi : s ≤ i := by omega
      have hb := span i hi (by omega)
      rw [bit_parity] at hb
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih hi (by omega)]
      omega
  have h := span t lo (Nat.le_refl _)
  rw [bit_parity] at h
  rw [bit_parity,bit_parity,clear t lo (Nat.le_refl _)]
  omega

end

/- A red/blue overlap raises one carry bit per 230-bit lane. The last
   bit before each lane is clear in both addends, so earlier lanes cannot
   affect the flag. For soundness it suffices to prove absence of a flag
   for a lane still compatible with the putative colouring. -/
theorem guard_carry {a b i : Nat} (ha : ¬ Bit a i) (hb : ¬ Bit b i) :
    (a+b)/2^(i+1) = a/2^(i+1) + b/2^(i+1) := by
  rw [bit_parity] at ha hb
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,Nat.add_div (Nat.two_pow_pos i)]
  split <;> omega

theorem reset_carry {a b : Nat} (j : Nat)
    (off : ∀ i, i+1 = 230*j → ¬ Bit a i ∧ ¬ Bit b i) :
    (a+b)/2^(230*j) = a/2^(230*j) + b/2^(230*j) := by
  cases eq : 230*j with
  | zero => simp
  | succ i =>
    have h := off i eq.symm
    exact guard_carry h.1 h.2

def clash (n g r b : Nat) : Nat :=
  let z := Nat.land (Nat.land r b) (tiles g (low n))
  Nat.shiftRight (Nat.add (tiles g (low 218)) z) 218

theorem consistent {g r b : Nat} (hn : n ≤ 218)
    (hr : Holds n j c true r) (hb : Holds n j c false b) : ¬ Bit (clash n g r b) (230*j) := by
  intro h
  let z := Nat.land (Nat.land r b) (tiles g (low n))
  let m := tiles g (low 218)
  have off : ∀ i, i+1 = 230*j → ¬ Bit m i ∧ ¬ Bit z i := by
    intro i hi
    constructor
    · intro bit
      obtain ⟨t,x,e,hx⟩ := belongs bit
      omega
    · intro bit
      obtain ⟨t,x,e,hx⟩ := belongs (band.mp bit).2
      omega
  have clear (i : Nat) (lo : 230*j ≤ i) (hi : i ≤ 230*j+218) : ¬ Bit z i := by
    intro bit
    obtain ⟨pair,inside⟩ := band.mp bit
    obtain ⟨l,y,e,hy⟩ := belongs inside
    have : l = j := by omega
    subst l
    subst i
    exact Bool.noConfusion ((hr _ hy (band.mp pair).1).symm.trans (hb _ hy (band.mp pair).2))
  have hm : Bit m (230*j+218) :=
    (clear_interval (by omega) (reset_carry j off) clear).mp (down.mp h)
  obtain ⟨t,x,e,hx⟩ := belongs hm
  omega

def roots (g sz : Nat) := Nat.land (tiles g 1) (low (Nat.mul 230 sz))

def live (n g sz r b : Nat) : Nat :=
  let starts := roots g sz
  Nat.xor starts (Nat.land starts (clash n g r b))

def Witness (n : Nat) (c : Nat → Bool) (sz r b : Nat) : Prop :=
  ∃ j, j < sz ∧ Holds n j c true r ∧ Holds n j c false b

theorem startCovered {g sz r b rank : Nat} (hn : n ≤ 218) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) : Covered n c ⟨live n g sz r b, rank, r, b⟩ := by
  have sp : Sparse (roots g sz) := sparseLand (sparseRoots _)
  obtain ⟨l,hl,hr,hb⟩ := hw
  have root : Bit (roots g sz) (230*l) :=
    band.mpr ⟨root_bit (Nat.lt_of_lt_of_le hl hsz),blow.mpr (show 230*l < 230*sz by omega)⟩
  exact ⟨sparseXor sp (sparseLand sp),l,
    bxor.mpr ⟨fun _ h => consistent hn hr hb (band.mp h).2,fun _ => root⟩,hr,hb⟩

def prefixRanks (mask : Nat) : Nat → Nat → Nat
  | 0, z => z
  | k+1, z =>
    let t := prefixRanks mask k z
    Nat.land mask (Nat.add t (Nat.shiftLeft t (Nat.shiftLeft 230 k)))

structure Batch where
  size : Nat
  red : Nat
  blue : Nat

def scatter (n g sz r b : Nat) : Option Batch :=
  let keeps := live n g sz r b
  match Nat.beq keeps 0 with
  | true => some ⟨0,0,0⟩
  | false =>
    let mask := low (Nat.mul 230 sz)
    let ranks := prefixRanks mask g (Nat.xor (roots g sz) keeps)
    let count := Nat.sub sz (Nat.shiftRight ranks (Nat.mul 230 (Nat.sub sz 1)))
    match Network g 0 ⟨keeps,ranks,r,b⟩ with
    | none => none
    | some t =>
      match Nat.beq (Nat.shiftRight t.keep (Nat.mul 230 count)) 0 with
      | false => none
      | true => some ⟨count,t.red,t.blue⟩

theorem scatter_sound {g sz r b : Nat} {out : Batch} (hn : n ≤ 218) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) (h : scatter n g sz r b = some out) :
    Witness n c out.size out.red out.blue := by
  unfold scatter at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨_,l,hl,_,_⟩ := startCovered (rank:=0) hn hsz hw
    change Bit (live n g sz r b) (230*l) at hl
    rw [Nat.eq_of_beq_eq_true he] at hl
    exact False.elim (zeroBit hl)
  · split at h
    · contradiction
    · rename_i t hnet
      obtain ⟨_,l,hl,hr,hb⟩ := network_sound hn (startCovered hn hsz hw) hnet
      split at h
      · contradiction
      · rename_i he
        cases h
        refine ⟨l,?_,hr,hb⟩
        have hz := Nat.eq_of_beq_eq_true he
        generalize Nat.sub sz _ = count at hz ⊢
        change Nat.shiftRight t.keep (230*count) = 0 at hz
        change l < count
        by_cases hlt : l < count
        · exact hlt
        · exfalso
          apply zeroBit (i:=230*l-230*count)
          rw [← hz, down, Nat.sub_add_cancel (by omega : 230*count ≤ 230*l)]
          exact hl

/- If the compaction will preserve every active lane the two original
   buffers are already a valid representation. This shortcut also works
   for buffers carrying unused bits above the last meaningful lane. -/
def compact (n g sz r b : Nat) : Option Batch :=
  match Nat.beq (live n g sz r b) (roots g sz) with
  | true => some ⟨sz,r,b⟩
  | false => scatter n g sz r b

theorem compact_sound {g sz r b : Nat} {out : Batch} (hn : n ≤ 218) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) (h : compact n g sz r b = some out) :
    Witness n c out.size out.red out.blue := by
  unfold compact at h
  split at h
  · cases h
    exact hw
  · exact scatter_sound hn hsz hw h

end Green14Lanes

/- Concatenate after Lanes.lean. The two length-eight subwindows share
   the middle term. The opposite seven terms certify each demand. -/
namespace Green14Lanes

def halfDemand (s b k : Nat) : Nat :=
  Nat.lor (Nat.land s (Nat.shiftRight b k)) (Nat.shiftLeft (Nat.land s b) k)

def overlap15 (n g d b : Nat) : Nat :=
  halfDemand (halfDemand (halfDemand (Nat.lor (Nat.land (tiles g (low (Nat.sub n (Nat.mul 14 d)))) (Nat.shiftRight (Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 3 d))) (Nat.mul 8 d))) (Nat.shiftLeft (Nat.land (tiles g (low (Nat.sub n (Nat.mul 14 d)))) (Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 3 d)))) (Nat.mul 7 d))) (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 4 d)) (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d)) b d

/- There is no length-15 arithmetic progression of step d when
   n ≤ 14d. Only the positive direction of this reasoning is needed. -/
def inRange (n g d b : Nat) : Nat :=
  match Nat.ble n (Nat.mul 14 d) with
  | true => 0
  | false => overlap15 n g d b

def redStep (n g r b : Nat) : Nat :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor r (inRange n g 15 b)) (inRange n g 14 b)) (inRange n g 13 b)) (inRange n g 12 b)) (inRange n g 11 b)) (inRange n g 10 b)) (inRange n g 9 b)) (inRange n g 8 b)) (inRange n g 7 b)) (inRange n g 6 b)) (inRange n g 5 b)) (inRange n g 4 b)) (inRange n g 3 b)) (inRange n g 2 b)) (inRange n g 1 b))

def wave (n g r b : Nat) : Nat × Nat :=
  let mask := tiles g (low n)
  let b1 := Nat.land mask (sweep n g r (Nat.div (Nat.add n 22) 24) b)
  (redStep n g r b1,b1)

end Green14Lanes

namespace Green14Lanes

variable {n g j d k b s r : Nat} {c : Nat → Bool}

theorem run7 (h : Run n j c d 4 b) : Run n j c d 7 (Nat.land b (Nat.shiftRight b (3*d))) := by
  intro x hx hb t ht
  rw [band, down, Nat.add_assoc] at hb
  by_cases hl : t < 4
  · exact h _ (by omega) hb.1 t hl
  · have hq := h _ (by omega) hb.2 (t-3) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : 3 ≤ t))] at hq
    exact hq

theorem half_need (h : Need n j c d (k+k) s) (hb : Run n j c d k b) :
    Need n j c d k (halfDemand s b (k*d)) :=
  needOr (needLeft h hb) (needRight h hb)

theorem overlap_need (hc : Avoids n c) (hd : 0 < d) (hb : Holds n j c false b) :
    Need n j c d 1 (overlap15 n g d b) := by
  have u : Run n j c d 1 b := run1 hb
  have u2 := runJoin u u
  have u4 := runJoin u2 u2
  have u7 := run7 u4
  have st := needAll (j:=j) (g:=g) hc hd
  have s8 := needOr (needLeft (p:=8) st u7) (needRight (q:=8) st u7)
  have s1 := half_need (half_need (half_need s8 u4) u2) u
  simp only [Nat.one_mul] at s1
  exact s1

theorem inRange_need (hc : Avoids n c) (hd : 0 < d) (hb : Holds n j c false b) :
    Need n j c d 1 (inRange n g d b) := by
  unfold inRange
  split
  · exact fun _ h => False.elim (zeroBit h)
  · exact overlap_need hc hd hb

theorem redStep_sound (hn : n ≤ 218) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c true (redStep n g r b) := by
  intro x hx hi
  rcases gather_cases (fun d => inRange n g d b) 15 r hi with hl | ⟨d,hd,_,hh⟩
  · exact hr _ hx hl
  · exact (need_one hn (inRange_need hc hd hb)).2 _ hx hh

theorem wave_sound (hn : n ≤ 218) (hc : Avoids n c)
    (fit : Fits n r) (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Fits n (wave n g r b).1 ∧ Holds n j c true (wave n g r b).1 ∧
    Holds n j c false (wave n g r b).2 := by
  let later := Nat.land (tiles g (low n)) (sweep n g r (Nat.div (Nat.add n 22) 24) b)
  have hnext : Holds n j c false later := fun x hx h =>
    sweep_sound (g:=g) hn hc hr hb _ x hx (band.mp h).2
  refine ⟨?_,redStep_sound hn hc hr hnext,hnext⟩
  intro i hi
  rcases gather_cases (fun d => inRange n g d later) 15 r hi with hl | ⟨d,hd,_,hh⟩
  · exact fit _ hl
  · exact (need_one hn (inRange_need hc hd hnext)).1 _ hh

end Green14Lanes

/- Point selection for multiple simultaneous colorings. Cardinality and
   ranking are heuristic. The proof below depends only on uniqueness of a
   selected bit in each lane, so it never assumes the ranking is optimal. -/
namespace Green14Lanes

def minus (v b : Nat) : Nat := Nat.xor v (Nat.land v b)

def smallSum (x y z : Nat) : Nat := Nat.xor (Nat.xor x y) z
def carry (x y z : Nat) : Nat :=
  Nat.lor (Nat.land x y) (Nat.land (Nat.xor x y) z)

def fill15 (d s : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.shiftLeft (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.mul 4 d))) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.shiftLeft (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.mul 4 d))) (Nat.mul 7 d))

structure Pools where
  two : Nat
  three : Nat
  five : Nat
  twice : Nat
  many3 : Nat
  many5 : Nat

/- Count possible positions in each arithmetic progression by combining
   3 = 1+1+1, 7 = 3+3+1, and 15 = 7+7+1. Red hits are masked out. -/
def addPools (n g r u d : Nat) (old : Pools) : Pools :=
  let d2 := Nat.mul 2 d
  let d3 := Nat.mul 3 d
  let d4 := Nat.mul 4 d
  let d6 := Nat.mul 6 d
  let d7 := Nat.mul 7 d
  let d14 := Nat.mul 14 d
  let x := Nat.shiftRight u d
  let y := Nat.shiftRight u d2
  let a := smallSum u x y
  let b := carry u x y
  let x3 := Nat.shiftRight a d3
  let y3 := Nat.shiftRight u d6
  let mid := carry a x3 y3
  let a7 := smallSum a x3 y3
  let b7 := smallSum b (Nat.shiftRight b d3) mid
  let c7 := carry b (Nat.shiftRight b d3) mid
  let x7 := Nat.shiftRight a7 d7
  let y7 := Nat.shiftRight u d14
  let m := carry a7 x7 y7
  let m' := carry b7 (Nat.shiftRight b7 d7) m
  let v1 := smallSum a7 x7 y7
  let v2 := smallSum b7 (Nat.shiftRight b7 d7) m
  let v4 := smallSum c7 (Nat.shiftRight c7 d7) m'
  let v8 := carry c7 (Nat.shiftRight c7 d7) m'
  let h2 := Nat.lor r (Nat.shiftRight r d)
  let h4 := Nat.lor h2 (Nat.shiftRight h2 d2)
  let h8 := Nat.lor h4 (Nat.shiftRight h4 d4)
  let hit := Nat.lor h8 (Nat.shiftRight h8 d7)
  let small := minus (tiles g (low (Nat.sub n d14))) (Nat.lor hit v8)
  let s3 := minus small v4
  let s2 := minus s3 v1
  let s5 := minus small (Nat.land v4 v2)
  let p := fill15 d s2
  let q := fill15 d s3
  ⟨Nat.lor old.two p, Nat.lor old.three q, Nat.lor old.five (fill15 d s5),
    Nat.lor old.twice (Nat.land old.two p),
    Nat.lor old.many3 (Nat.land old.three q),
    Nat.lor old.many5 (Nat.land old.five (fill15 d s5))⟩

def pools (n g r u : Nat) : Nat → Pools
  | 0 => ⟨0,0,0,0,0,0⟩
  | d+1 => addPools n g r u (Nat.add d 1) (pools n g r u d)

def present (g v : Nat) : Nat :=
  Nat.land (tiles g 1) (Nat.shiftRight (Nat.add (tiles g (low 218)) v) 218)

def prefer (g x fallback : Nat) : Nat :=
  Nat.lor x (minus fallback (spread (present g x)))

def central (g width v : Nat) : Nat :=
  let m := tiles g (Nat.shiftLeft (low (Nat.mul width 2)) (Nat.sub 109 width))
  prefer g (Nat.land v m) v

def candidates (n g r b : Nat) : Nat :=
  let u := minus (tiles g (low n)) (Nat.lor r b)
  let ps := (addPools n g r u 11 (addPools n g r u 10 (addPools n g r u 9 (addPools n g r u 8 (addPools n g r u 7 (addPools n g r u 6 (addPools n g r u 5 (addPools n g r u 4 (addPools n g r u 3 (addPools n g r u 2 (addPools n g r u 1 (⟨0,0,0,0,0,0⟩ : Pools))))))))))))
  let v1 := prefer g (Nat.land u ps.twice) u
  let v2 := prefer g (Nat.land v1 ps.two) v1
  let v3 := prefer g (Nat.land v2 ps.many3) v2
  let v4 := prefer g (Nat.land v3 ps.three) v3
  let v5 := prefer g (Nat.land v4 ps.many5) v4
  let a3 := prefer g (Nat.land v5 ps.five) v5
  central g 4 (central g 12 (central g 24 (central g 40 (central g 60 (central g 80 a3)))))

end Green14Lanes

namespace Green14Lanes

theorem bit_minus {a b i} : Bit (minus a b) i ↔ Bit a i ∧ ¬ Bit b i := by
  rw [minus,bxor,band]
  constructor
  · intro h
    by_cases ha : Bit a i
    · exact ⟨ha,fun hb => h.mp ha ⟨ha,hb⟩⟩
    · exact False.elim (ha (h.mpr (fun h' => ha h'.1)))
  · rintro ⟨ha,hb⟩
    exact ⟨fun _ t => hb t.2, fun _ => ha⟩

end Green14Lanes

/- In one lane the sum of the complement of v and a marker at its
   starting bit sets at most one bit also present in v. Prove uniqueness
   without making any assumption on the unused lanes. -/
namespace Green14Lanes

def one (mask flags v : Nat) : Nat :=
  Nat.land v (Nat.add (minus mask v) flags)

def pick (n g r b : Nat) : Nat :=
  one (tiles g (low n)) (tiles g 1) (candidates n g r b)

variable {a b i j n g r v x y : Nat}

theorem no_later (hn : n ≤ 218) {mask v : Nat}
    (hxy : x < y) (hy : y < n) (a : Bit (one mask (tiles g 1) v) (230*j+x)) :
    ¬ Bit (one mask (tiles g 1) v) (230*j+y) := by
  intro h
  obtain ⟨vx,ax⟩ := band.mp a
  obtain ⟨vy,ay⟩ := band.mp h
  have off : ¬ Bit (minus mask v) (230*j+x) := fun hc => (bit_minus.mp hc).2 vx
  have on := clear_above (b:=tiles g 1) off ax
  have span (i : Nat) (l : 230*j+x+1 ≤ i) (u : i ≤ 230*j+y) : ¬ Bit (tiles g 1) i := by
    intro hi
    obtain ⟨k,hk⟩ := sparseRoots g i hi
    omega
  exact (bit_minus.mp ((clear_interval (by omega) on span).mp ay)).2 vy

theorem one_color (hn : n ≤ 218) (_hj : j < 2^g) (c : Nat → Bool) :
    Holds n j c true (one (tiles g (low n)) (tiles g 1) v) ∨
      Holds n j c false (one (tiles g (low n)) (tiles g 1) v) := by
  by_cases ha : ∃ x, x < n ∧ Bit (one (tiles g (low n)) (tiles g 1) v) (230*j+x) ∧ c x = true
  · obtain ⟨x,hx,ha,hr⟩ := ha
    left
    intro y hy hb
    by_cases h1 : x < y
    · exact False.elim (no_later hn h1 hy ha hb)
    by_cases h2 : y < x
    · exact False.elim (no_later hn h2 hx hb ha)
    rwa [show y=x by omega]
  · right
    intro y hy hb
    cases h : c y with
    | false => rfl
    | true => exact False.elim (ha ⟨y,hy,hb,h⟩)

end Green14Lanes

/- A proof-producing parallel solver. Every successful reduction contradicts
   the existence of a real lane, without a completeness or fuel assumption. -/
namespace Green14Lanes

def height : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n =>
    match Nat.ble n 1 with
    | true => 0
    | false => Nat.add 1 (height k (Nat.shiftRight (Nat.add n 1) 1))

def concatBoards (sz a b : Nat) : Nat :=
  let cut := Nat.mul 230 sz
  Nat.lor (Nat.land a (low cut)) (Nat.shiftLeft b cut)

end Green14Lanes

namespace Green14Lanes

variable {n g j r b sz u v : Nat} {c : Nat → Bool} {col : Bool}

theorem holdsOr (hu : Holds n j c col u) (hv : Holds n j c col v) :
    Holds n j c col (Nat.lor u v) :=
  fun x hx h => (bor.mp h).elim (hu x hx) (hv x hx)

theorem holdsLow (hn : n ≤ 218) (hj : j < sz) (hu : Holds n j c col u) :
    Holds n j c col (concatBoards sz u v) := by
  intro x hx h
  rcases bor.mp h with hl | hr
  · exact hu x hx (band.mp hl).1
  · have hge : 230*sz ≤ 230*j+x := (up.mp hr).1
    omega

theorem holdsHigh (hv : Holds n j c col v) :
    Holds n (sz+j) c col (concatBoards sz u v) := by
  intro x hx h
  rcases bor.mp h with hl | hr
  · have hlt : 230*(sz+j)+x < 230*sz := blow.mp (band.mp hl).2
    omega
  · have hh : Bit v (230*(sz+j)+x-230*sz) := (up.mp hr).2
    rw [show 230*(sz+j)+x-230*sz=230*j+x by omega] at hh
    exact hv x hx hh

theorem boundOf (h : Nat.ble sz (Nat.shiftLeft 1 g) = true) : sz ≤ 2^g := by
  have he : Nat.shiftLeft 1 g = 2^g := by
    change 1 <<< g = _
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  rw [he] at h
  exact Nat.le_of_ble_eq_true h

end Green14Lanes

/- Combine Search.lean with the unchanged HasProgression, Certified, Cut and
   readDelta definitions of the 533-block candidate. The cut guides search,
   and its leaves are collected into a single batch in left-to-right order. -/
namespace Green14KernelCertificate.HitSearch
open Green14Lanes

def addHint (v p : Nat) : Nat := Nat.lor v (Nat.shiftLeft 1 p)

def encodeUnits : List (Nat × Bool) → Nat × Nat
  | [] => (0,0)
  | (p,c) :: xs =>
    let t := encodeUnits xs
    match c with
    | true => (addHint t.1 p, t.2)
    | false => (t.1, addHint t.2 p)

def appendBatch (u v : Batch) : Batch :=
  ⟨Nat.add u.size v.size, concatBoards u.size u.red v.red, concatBoards u.size u.blue v.blue⟩

def Cut.boards : Cut → Nat → Nat → Batch
  | .leaf, r, b => ⟨1,r,b⟩
  | .split p yes no, r, b =>
    appendBatch (yes.boards (addHint r p) b) (no.boards r (addHint b p))

variable {c : Nat → Bool} {n p r b : Nat} {col : Bool}

theorem addHint_sound (h : Holds n 0 c col r) (hc : c p = col) :
    Holds n 0 c col (addHint r p) := by
  apply holdsOr h
  intro x hx hb
  rw [Nat.mul_zero,Nat.zero_add] at hb
  change ((1:Nat) <<< p).testBit x = true at hb
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  subst x
  exact hc

theorem encodeUnits_sound {units : List (Nat × Bool)}
    (hu : ∀ l ∈ units, l.1 < n ∧ c l.1 = l.2) :
    Holds n 0 c true (encodeUnits units).1 ∧ Holds n 0 c false (encodeUnits units).2 := by
  induction units with
  | nil => exact ⟨fun _ _ h => False.elim (zeroBit h), fun _ _ h => False.elim (zeroBit h)⟩
  | cons item xs ih =>
    obtain ⟨p,color⟩ := item
    have hp : c p = color := (hu (p,color) (List.mem_cons_self ..)).2
    obtain ⟨hr,hb⟩ := ih (fun l hl => hu l (List.mem_cons_of_mem _ hl))
    cases color with
    | true => exact ⟨addHint_sound hr hp,hb⟩
    | false => exact ⟨hr,addHint_sound hb hp⟩

def HasLane (n : Nat) (c : Nat → Bool) (s : Batch) : Prop :=
  Witness n c s.size s.red s.blue

theorem append_sound (hn : n ≤ 218) {u v : Batch} (h : HasLane n c u ∨ HasLane n c v) :
    HasLane n c (appendBatch u v) := by
  rcases h with ⟨l,hl,hr,hb⟩ | ⟨l,hl,hr,hb⟩
  · exact ⟨l, show l < u.size + v.size by omega, holdsLow hn hl hr, holdsLow hn hl hb⟩
  · exact ⟨u.size+l, show u.size+l < u.size+v.size by omega, holdsHigh hr, holdsHigh hb⟩

theorem Cut.boards_sound (tree : Cut) (hn : n ≤ 218) (hr : Holds n 0 c true r)
    (hb : Holds n 0 c false b) : HasLane n c (tree.boards r b) := by
  induction tree generalizing r b with
  | leaf => exact ⟨0,show 0 < 1 by decide,hr,hb⟩
  | split k yes no ihy ihn =>
    rw [Cut.boards]
    apply append_sound hn
    cases h : c k with
    | false => exact Or.inr (ihn hr (addHint_sound hb h))
    | true => exact Or.inl (ihy (addHint_sound hr h) hb)

theorem avoidsOfBad (h : ¬ HasProgression n 15 c) : Avoids n c := by
  constructor
  · intro a d hd he h₀ h₁ h₂
    apply h
    refine ⟨true,a,d,hd,he,?_⟩
    intro t ht
    have : t < 3 := ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa only [Nat.zero_mul,Nat.add_zero] using h₀
    · simpa only [Nat.one_mul] using h₁
    · exact h₂
  · intro a d hd he
    apply Classical.byContradiction
    intro missing
    apply h
    refine ⟨false,a,d,hd,he,?_⟩
    intro t ht
    cases hcol : c (a+t*d) with
    | false => rfl
    | true => exact False.elim (missing ⟨t,ht,hcol⟩)

end Green14KernelCertificate.HitSearch


/- Reduce a counterexample to the red gap straddling the midpoint, up to reflection. -/

namespace Green14KernelCertificate

def reflected (c : Nat → Bool) (i : Nat) : Bool := c (217 - i)

theorem reflected_progression {c : Nat → Bool} :
    HasProgression 218 15 (reflected c) → HasProgression 218 15 c := by
  rintro ⟨b, a, d, hd, hbound, hcolor⟩
  let k : Nat := if b then 2 else 14
  have hbound' : a + k * d < 218 := hbound
  have hcolor' : ∀ t ≤ k, reflected c (a + t * d) = b := by
    intro t ht
    apply hcolor
    cases b <;> simp [k] at ht ⊢ <;> omega
  refine ⟨b, 217 - (a + k * d), d, hd, ?_, ?_⟩
  · change 217 - (a + k * d) + k * d < 218
    omega
  · intro t ht
    have htk : t ≤ k := by cases b <;> simp [k] at ht ⊢ <;> omega
    have hterm := hcolor' (k - t) (Nat.sub_le _ _)
    unfold reflected at hterm
    have htd := Nat.mul_le_mul_right d htk
    rw [Nat.sub_mul] at hterm
    have eq : 217 - (a + (k * d - t * d)) = 217 - (a + k * d) + t * d := by omega
    rwa [eq] at hterm

private theorem red_in_run {c : Nat → Bool} (ha : ¬ HasProgression 218 15 c)
    {o : Nat} (ho : o + 14 < 218) : ∃ i, o ≤ i ∧ i ≤ o + 14 ∧ c i = true := by
  apply Classical.byContradiction
  intro none
  apply ha
  refine ⟨false, o, 1, by decide, by simpa using ho, ?_⟩
  intro t ht
  rw [Nat.mul_one]
  cases hi : c (o + t) with
  | false => rfl
  | true => exact False.elim (none ⟨o + t, by omega, by simp at ht; omega, hi⟩)

structure CentralGap (c : Nat → Bool) (p q : Nat) : Prop where
  left : p ≤ 108
  right : 109 ≤ q
  rightBound : q ≤ 217
  gap : q ≤ p + 15
  redLeft : c p = true
  redRight : c q = true
  blueBetween : ∀ i, p < i → i < q → c i = false

private theorem leastIndex (P : Nat → Prop) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ k, k < i → ¬ P k := by
  obtain ⟨j,hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∃ k, k < j ∧ P k
    · obtain ⟨k,hk,hp⟩ := h
      exact ih k hk hp
    · exact ⟨j,hj,fun k hk hp => h ⟨k,hk,hp⟩⟩

theorem centralGap {c : Nat → Bool} (ha : ¬ HasProgression 218 15 c) :
    ∃ p q, CentralGap c p q := by
  obtain ⟨u, hul, hur, hu⟩ := red_in_run ha (o := 94) (by decide)
  obtain ⟨v, hvl, hvr, hv⟩ := red_in_run ha (o := 109) (by decide)
  have left : ∃ j, j ≤ 108 ∧ c (108 - j) = true :=
    ⟨108 - u, by omega, by rwa [show 108 - (108 - u) = u by omega]⟩
  have right : ∃ j, j ≤ 108 ∧ c (109 + j) = true :=
    ⟨v - 109, by omega, by rwa [show 109 + (v - 109) = v by omega]⟩
  obtain ⟨l,specl,minl⟩ := leastIndex _ left
  obtain ⟨r,specr,minr⟩ := leastIndex _ right
  let p := 108 - l
  let q := 109 + r
  have hl : l ≤ 108 ∧ c p = true := specl
  have hr : r ≤ 108 ∧ c q = true := specr
  have blue (i : Nat) (hip : p < i) (hiq : i < q) : c i = false := by
    cases hci : c i with
    | false => rfl
    | true =>
      exfalso
      by_cases hil : i ≤ 108
      · have hidx : 108 - i < l := by dsimp [p] at hip; omega
        apply minl _ hidx
        exact ⟨by omega, by rwa [show 108 - (108 - i) = i by omega]⟩
      · have hidx : i - 109 < r := by dsimp [q] at hiq; omega
        apply minr _ hidx
        exact ⟨by have := hr.1; omega, by rwa [show 109 + (i - 109) = i by omega]⟩
  have hq : q ≤ 217 := by dsimp [q]; omega
  have gap : q ≤ p + 15 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i, hi, hi', hred⟩ := red_in_run ha (o := p + 1) (by omega)
    simp [blue i (by omega) (by omega)] at hred
  exact ⟨p, q, ⟨by dsimp [p]; omega, by dsimp [q]; omega, hq, gap, hl.2, hr.2, blue⟩⟩

def gapUnits (p q : Nat) : List (Nat × Bool) :=
  ((List.range (q - p - 1)).map fun i => (p + 1 + i, false)) ++ [(p, true), (q, true)]

theorem gapUnitsHold {n p q : Nat} {c : Nat → Bool} (hpq : p < q) (hqn : q < n)
    (hp : c p = true) (hq : c q = true)
    (hblue : ∀ i, p < i → i < q → c i = false) :
    ∀ l ∈ gapUnits p q, l.1 < n ∧ c l.1 = l.2 := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hib := List.mem_range.mp hi
    exact ⟨by simp; omega, hblue (p+1+i) (by omega) (by omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simp; omega, hp⟩
    · exact ⟨hqn, hq⟩

theorem shiftProgression {n w off : Nat} {c : Nat → Bool} (hwidth : off+w ≤ n)
    (h : HasProgression w 15 (fun j => c (off+j))) : HasProgression n 15 c := by
  obtain ⟨b, a, d, hd, hw, hm⟩ := h
  refine ⟨b, off+a, d, hd, ?_, ?_⟩
  · omega
  · intro t ht
    simpa only [Nat.add_assoc] using hm t ht

end Green14KernelCertificate

/- Append after the definitions of Certified, reflection and central gaps.
   A short word need not itself be impossible. Scope records the offsets
   for which every full-board placement of this word is impossible. -/
namespace Green14KernelCertificate.HitSearch

abbrev Clues := List (Nat × Bool)

def Realizes (c : Nat → Bool) (m s : Nat) (u : Clues) : Prop :=
  ∀ l ∈ u, l.1 < m ∧ c (s+l.1) = l.2

def Scope (m lo hi : Nat) (u : Clues) : Prop :=
  ∀ (c : Nat → Bool) (s : Nat), s+m ≤ 218 → lo ≤ s → s ≤ hi →
    Realizes c m s u → HasProgression 218 15 c

def Family (m : Nat) (u : Clues) : Prop := Scope m 0 (218-m) u

def offsetUnits (a : Nat) (u : Clues) : Clues := u.map fun l => (a+l.1,l.2)

variable {m a b lo hi k i p q : Nat} {u : Clues}

/- The same certificate with margins a,b is valid at every start in
   the closed interval [a, 218-m-b]. -/
theorem inScope (le : hi+m+b ≤ 218) (cert : Certified (m+a+b) (offsetUnits a u)) :
    Scope m a hi u := by
  intro c s _ hleft hright hu
  apply shiftProgression (off:=s-a) (w:=m+a+b) (by omega)
  apply cert
  intro l hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨bound,col⟩ := hu v hv
  change a+v.1 < m+a+b ∧ c (s-a+(a+v.1)) = v.2
  exact ⟨by omega,by rwa [show s-a+(a+v.1)=s+v.1 by omega]⟩

theorem short (h : Certified m u) : Family m u := by
  intro c s fit _ _ fits
  exact shiftProgression fit (h _ fits)

theorem intervalJoin (left : Scope m lo k u) (right : Scope m (k+1) hi u) :
    Scope m lo hi u := by
  intro c s h hl hh hu
  by_cases hle : s ≤ k
  · exact left c s h hl hle hu
  · exact right c s h (by omega) hh hu

theorem branchFamily (bound : i < m) (yes : Family m ((i,true)::u))
    (no : Family m ((i,false)::u)) : Family m u := by
  intro c s h hl hh hu
  have more : Realizes c m s ((i,c (s+i))::u) := by
    intro l hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨bound,rfl⟩
    · exact hu l hm
  cases hb : c (s+i) with
  | true => rw [hb] at more; exact yes c s h hl hh more
  | false => rw [hb] at more; exact no c s h hl hh more

def Symmetric (m : Nat) (u : Clues) : Prop :=
  ∀ l ∈ u, (m-1-l.1,l.2) ∈ u

theorem pairSymmetric (hu : Symmetric m u) (hb : i < m) :
    Symmetric m ((i,false)::(m-1-i,false)::u) := by
  intro l h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  rcases List.mem_cons.mp h with rfl | h
  · change (m-1-(m-1-i),false) ∈ _
    rw [show m-1-(m-1-i)=i by omega]
    exact List.mem_cons_self ..
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu l h))

/- If either member of the pair is red, orient a red one to i. No colour
   of the other member is imposed in that branch. Only the both-blue case
   passes to the next pair. -/
theorem orientPair (symm : Symmetric m u) (bound : i < m)
    (red : Family m ((i,true)::u))
    (blue : Family m ((i,false)::(m-1-i,false)::u)) : Family m u := by
  intro c s fit hl hh hu
  cases h : c (s+i) with
  | true =>
    apply red c s fit hl hh
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨bound,h⟩
    · exact hu l hm
  | false =>
    cases h' : c (s+(m-1-i)) with
    | false =>
      apply blue c s fit hl hh
      intro l hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨bound,h⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨show m-1-i < m by omega,h'⟩
      · exact hu l hm
    | true =>
      apply reflected_progression
      let t := 218-m-s
      have flip (x : Nat) (hx : x < m) : reflected c (t+x) = c (s+(m-1-x)) := by
        unfold reflected t
        rw [show 217-(218-m-s+x)=s+(m-1-x) by omega]
      apply red (reflected c) t (by unfold t; omega) (Nat.zero_le _) (by unfold t; omega)
      intro l hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨bound,(flip _ bound).trans h'⟩
      · have hlt := (hu l hm).1
        exact ⟨hlt,(flip _ hlt).trans (hu _ (symm l hm)).2⟩

def Obligations (m : Nat) : List Nat → Clues → Prop
  | [],u => Family m u
  | i::is,u => i < m ∧ Family m ((i,true)::u) ∧
      Obligations m is ((i,false)::(m-1-i,false)::u)

theorem orientAll (is : List Nat) (symm : Symmetric m u)
    (steps : Obligations m is u) : Family m u := by
  induction is generalizing u with
  | nil => exact steps
  | cons i is ih =>
    rw [Obligations] at steps
    exact orientPair symm steps.1 steps.2.1 (ih (pairSymmetric symm steps.1) steps.2.2)

theorem symmGap (hpq : p < q) (h : p+q+1=m) : Symmetric m (gapUnits p q) := by
  intro l hl
  unfold gapUnits at *
  rcases List.mem_append.mp hl with hm|hm
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have hlt := List.mem_range.mp hx
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨q-p-2-x,List.mem_range.mpr (by omega),
      Prod.ext (by dsimp; omega) rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    apply List.mem_append.mpr
    right
    rcases hm with rfl | rfl
    · change (m-1-p,true) ∈ _
      rw [show m-1-p=q by omega]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · change (m-1-q,true) ∈ _
      rw [show m-1-q=p by omega]
      exact List.mem_cons_self ..

/- All positions of the central gap of size g are covered by the same
   symmetric core of length 219-g. This includes g=9, where a core alone
   can be valid. In that case an intervalJoin uses larger certificates. -/
theorem allGaps (each : ∀ g, 0 < g → g ≤ 15 →
    Family (219-g) (gapUnits (109-g) 109)) (c : Nat → Bool) :
    HasProgression 218 15 c := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,h⟩ := centralGap bad
  have hx := h.left
  have bound := h.gap
  have hy := h.right
  let g := y-x
  let s := y-109
  have pos : 0 < g := by unfold g; omega
  have small : g ≤ 15 := by unfold g; omega
  have a : s+(109-g)=x := by unfold g s; omega
  have b : s+109=y := by unfold s; omega
  apply bad
  apply each g pos small c s (by unfold g s; omega) (Nat.zero_le _) (by unfold g s; omega)
  exact gapUnitsHold (c:=fun i => c (s+i)) (by omega) (by omega)
    (by simpa only [a] using h.redLeft) (by simpa only [b] using h.redRight)
    (fun i hi hj => h.blueBetween _ (by omega) (by omega))

end Green14KernelCertificate.HitSearch

/- Sliding long gaps yield shorter positive rows, without changing the
   statement or assuming any property of a merely local colouring. -/
namespace Green14KernelCertificate.HitSearch

def Rows (n k edge : Nat) (c : Nat → Bool) : Prop :=
  ∀ a, edge ≤ a → a+k+edge ≤ n → ∃ i < k, c (a+i) = true

def LongClosed (k t : Nat) : Prop :=
  ∀ g, k < g → g ≤ 15 →
    Family (219-g-2*t) (gapUnits (109-g-t) (109-t))

def Supplied (k edge : Nat) : Prop :=
  ∀ c, ¬ HasProgression 218 15 c → Rows 218 k edge c

variable {c : Nat → Bool} {m k t e a s x y : Nat}

theorem restrictRows (h : Rows 218 k e c) (fit : s+m ≤ 218) :
    Rows m k e (fun i => c (s+i)) := by
  intro a h₁ h₂
  obtain ⟨i,hi,hc⟩ := h (s+a) (by omega) (by omega)
  exact ⟨i,hi,by simpa only [Nat.add_assoc] using hc⟩

/- Enclose an arbitrary nonempty blue interval in a genuine gap. -/
theorem enclose (bad : ¬ HasProgression 218 15 c)
    (start : 15 ≤ a) (stop : a+k+14 < 218) (pos : 0 < k)
    (blue : ∀ i < k, c (a+i) = false) :
    ∃ x y, x < a ∧ a+k ≤ y ∧ y ≤ x+15 ∧ c x = true ∧ c y = true ∧
      ∀ i, x < i → i < y → c i = false := by
  obtain ⟨u,ul,ur,uc⟩ := red_in_run bad (o:=a-15) (by omega)
  obtain ⟨v,vl,vr,vc⟩ := red_in_run bad (o:=a+k) (by omega)
  have hl : ∃ j, j < a ∧ c (a-1-j) = true :=
    ⟨a-1-u,by omega,by rwa [show a-1-(a-1-u)=u by omega]⟩
  have hr : ∃ j, a+k+j < 218 ∧ c (a+k+j) = true :=
    ⟨v-(a+k),by omega,by rwa [show a+k+(v-(a+k))=v by omega]⟩
  obtain ⟨l,⟨lower,left⟩,first⟩ := leastIndex _ hl
  obtain ⟨r,⟨upper,right⟩,last⟩ := leastIndex _ hr
  let x := a-1-l
  let y := a+k+r
  have between : ∀ i, x < i → i < y → c i = false := by
    intro i hi hj
    by_cases before : i < a
    · cases col : c i with
      | false => rfl
      | true =>
        exfalso
        exact first (a-1-i) (by unfold x at hi; omega)
          ⟨by omega,by rwa [show a-1-(a-1-i)=i by omega]⟩
    by_cases after : a+k ≤ i
    · cases col : c i with
      | false => rfl
      | true =>
        exfalso
        exact last (i-(a+k)) (by unfold y at hj; omega)
          ⟨by unfold y at hj; omega,by rwa [show a+k+(i-(a+k))=i by omega]⟩
    have hz := blue (i-a) (by omega)
    rwa [show a+(i-a)=i by omega] at hz
  have size : y ≤ x+15 := by
    apply Classical.byContradiction
    intro big
    have : y < 218 := upper
    obtain ⟨i,h₁,h₂,hred⟩ := red_in_run bad (o:=x+1) (by omega)
    rw [between i (by omega) (by omega)] at hred
    contradiction
  exact ⟨x,y,by unfold x; omega,by unfold y; omega,size,left,right,between⟩

theorem supply (pos : 0 < k) (small : k ≤ 14) (near : t ≤ 20)
    (large : LongClosed k t) : Supplied k (109-t-k) := by
  intro board bad a hlo hhi
  apply Classical.byContradiction
  intro none
  have blue (i : Nat) (hi : i < k) : board (a+i) = false := by
    cases col : board (a+i) with
    | false => rfl
    | true => exact False.elim (none ⟨i,hi,col⟩)
  obtain ⟨p,q,hp,hq,hsize,left,right,middle⟩ :=
    enclose bad (by omega) (by omega) pos blue
  let g := q-p
  let off := q-(109-t)
  have hg : k < g := by unfold g; omega
  have bound : g ≤ 15 := by unfold g; omega
  have first : off+(109-g-t)=p := by unfold off g; omega
  have last : off+(109-t)=q := by unfold off; omega
  apply bad
  apply large g hg bound board off (by unfold off g; omega) (Nat.zero_le _)
    (by unfold off g; omega)
  exact gapUnitsHold (c:=fun i => board (off+i)) (by omega) (by omega)
    (by simpa only [first] using left) (by simpa only [last] using right)
    (fun i hi hj => middle _ (by omega) (by omega))

/- The restricted phase still has to discharge every smaller central gap.
   Larger ones are direct placements of the long-gap families. -/
theorem useBand (pos : 0 < k) (small : k ≤ 14) (near : t ≤ 20)
    (large : LongClosed k t)
    (shorter : ∀ g, 0 < g → g ≤ k → Family (219-g) (gapUnits (109-g) 109))
    (board : Nat → Bool) : HasProgression 218 15 board := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,q,h⟩ := centralGap bad
  let g := q-p
  have left := h.left
  have right := h.right
  have hg : 0 < g := by unfold g; omega
  by_cases hs : g ≤ k
  · let off := q-109
    have first : off+(109-g)=p := by unfold off g; omega
    have last : off+109=q := by unfold off; omega
    apply bad
    apply shorter g hg hs board off (by unfold off g; omega) (Nat.zero_le _)
      (by unfold off g; omega)
    exact gapUnitsHold (c:=fun i => board (off+i)) (by omega) (by omega)
      (by simpa only [first] using h.redLeft) (by simpa only [last] using h.redRight)
      (fun i hi hj => h.blueBetween _ (by omega) (by omega))
  · obtain ⟨i,hi,col⟩ := supply pos small near large board bad (max (p+1) (109-k))
      (by omega) (by omega)
    rw [h.blueBetween _ (by omega) (by unfold g at hs; omega)] at col
    contradiction

end Green14KernelCertificate.HitSearch

/- Conditional rows affect propagation only. When the row length is zero
   the full-board rule set is exactly the original rule set. -/
namespace Green14Lanes
open Green14KernelCertificate Green14KernelCertificate.HitSearch

def Local (n k e : Nat) (c : Nat → Bool) : Prop :=
  k = 0 ∨ Rows n k e c

def streak : Nat → Nat → Nat
  | 0,b => b
  | k+1,b => Nat.land b (Nat.shiftRight (streak k b) 1)

def insist : Nat → Nat → Nat → Nat
  | 0,_,s => s
  | k+1,b,s =>
    Nat.lor (Nat.land s (Nat.shiftRight (streak k b) 1))
      (insist k b (Nat.shiftLeft (Nat.land s b) 1))

def rowStarts (n g k e : Nat) : Nat :=
  Nat.shiftLeft (tiles g (low (Nat.sub n (Nat.add k (Nat.mul 2 e))))) e

def pushRows (n g e : Nat) : Nat → Nat → Nat → Nat
  | 0,r,_ => r
  | k+1,r,b => Nat.lor r (insist k b (rowStarts n g k e))

variable {c : Nat → Bool} {n g j k r b e sz : Nat}

theorem streak_sound (hb : Holds n j c false b) (t : Nat) :
    Run n j c 1 (t+1) (streak t b) := by
  induction t with
  | zero => exact run1 hb
  | succ t ih =>
    have h := runJoin (run1 hb) ih
    rw [Nat.add_comm 1 (t+1)] at h
    exact h

theorem insist_sound (hb : Holds n j c false b) (t : Nat) {s : Nat}
    (need : Need n j c 1 (t+1) s) : Need n j c 1 1 (insist t b s) := by
  induction t generalizing s with
  | zero => exact need
  | succ t ih =>
    rw [insist]
    rw [Nat.add_comm (t+1) 1] at need
    exact needOr (needLeft need (streak_sound hb t)) (ih (needRight need (run1 hb)))

theorem starts_sound (h : Rows n (k+1) e c) :
    Need n j c 1 (k+1) (rowStarts n g k e) := by
  intro i hi
  obtain ⟨he,hbit⟩ := up.mp hi
  obtain ⟨l,x,idx,hx⟩ := belongs hbit
  change x < n - (k+2*e) at hx
  refine ⟨l,x+e,by omega,by omega,?_⟩
  intro _
  obtain ⟨t,ht,hc⟩ := h (x+e) (by omega) (by omega)
  exact ⟨t,ht,by simpa using hc⟩

theorem push_sound (hn : n ≤ 218) (localRows : Local n k e c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c true (pushRows n g e k r b) := by
  cases k with
  | zero => exact hr
  | succ k =>
    have h := localRows.resolve_left (Nat.succ_ne_zero k)
    exact holdsOr hr (need_one hn (insist_sound hb k (starts_sound h))).2

def expand (n g sz k e r b : Nat) : Batch :=
  ⟨Nat.mul 2 sz, concatBoards sz (Nat.lor r (pick n g r b)) (pushRows n g e k (redStep n g r (Nat.lor b (pick n g r b))) (Nat.lor b (pick n g r b))), concatBoards sz b (Nat.lor b (pick n g r b))⟩

theorem expand_sound (hn : n ≤ 218) (hc : Avoids n c) (he : Local n k e c)
    (hs : sz ≤ 2^g) (hw : Witness n c sz r b) :
    let v := expand n g sz k e r b
    Witness n c v.size v.red v.blue := by
  obtain ⟨l,hl,hr,hb⟩ := hw
  have hp : Holds n l c true (pick n g r b) ∨ Holds n l c false (pick n g r b) :=
    one_color hn (Nat.lt_of_lt_of_le hl hs) c
  rcases hp with h | h
  · exact ⟨l,show l < 2*sz by omega,holdsLow hn hl (holdsOr hr h),holdsLow hn hl hb⟩
  · have hb' := holdsOr hb h
    exact ⟨sz+l,show sz+l < 2*sz by omega,
      holdsHigh (push_sound hn he (redStep_sound hn hc hr hb') hb'),holdsHigh hb'⟩

end Green14Lanes

/- Split each batch into two disjoint queues. The first queue needs another
   propagation. Only the second queue makes a decision. Steering is arbitrary,
   so using a poor queue assignment only affects speed and termination. -/
namespace Green14Lanes
open Green14KernelCertificate.HitSearch

/- The compactor drops a lane if the two masks share a bit. A skip bit
   selects that lane for the *other* queue and touches no other lane.
   Every feasible lane is retained without a skip bit in one of the queues. -/
def filterBatch (n g sz r b skip : Nat) : Option Batch :=
  compact n g sz (Nat.lor r skip) (Nat.lor b skip)

def separateQueues (n g sz r b flags : Nat) : Option (Batch × Batch) :=
  let tag := Nat.land (tiles g 1) flags
  let other := Nat.xor (tiles g 1) tag
  match filterBatch n g sz r b other with
  | none => none
  | some carry =>
    match filterBatch n g sz r b tag with
    | none => none
    | some ready => some (carry,ready)

/- If no lane requests extra propagation, retain just the ordinary
   colour-split queue. The fallback is the two-way compaction proof. -/
def queues (n g sz r b flags : Nat) : Option (Batch × Batch) :=
  match Nat.beq flags 0 with
  | false => separateQueues n g sz r b flags
  | true =>
    match compact n g sz r b with
    | none => none
    | some z => some (⟨0,0,0⟩,z)

def drain (n k e : Nat) : Nat → Batch → Bool
  | 0, s => Nat.beq s.size 0
  | d+1, s =>
    let g := height 14 s.size
    match Nat.ble s.size (Nat.shiftLeft 1 g) with
    | false => false
    | true =>
      let r := Nat.land s.red (tiles g (low n))
      let a := wave n g r s.blue
      let next := pushRows n g e k a.1 a.2
      let flags := present g (Nat.xor r next)
      match queues n g s.size next a.2 flags with
      | none => false
      | some (carry,ready) =>
        match Nat.beq ready.size 0 with
        | true =>
          match Nat.beq carry.size 0 with
          | true => true
          | false => drain n k e d carry
        | false =>
          let h := height 14 ready.size
          match Nat.ble ready.size (Nat.shiftLeft 1 h) with
          | false => false
          | true =>
            let children := expand n h ready.size k e ready.red ready.blue
            drain n k e d (appendBatch carry children)

variable {n g sz r b skip j : Nat} {col : Bool} {c : Nat → Bool} {u v : Batch}

theorem noMark (hn : n ≤ 218) (hs : Sparse skip) (h : ¬ Bit skip (230*j)) :
    Holds n j c col skip := by
  intro x hx hb
  obtain ⟨i,hi⟩ := hs _ hb
  rw [show x=0 by omega,Nat.add_zero] at hb
  exact False.elim (h hb)

theorem filter_sound (hn : n ≤ 218) (hs : sz ≤ 2^g) (hj : j < sz)
    (hr : Holds n j c true r) (hb : Holds n j c false b)
    (sp : Sparse skip) (absent : ¬ Bit skip (230*j))
    (f : filterBatch n g sz r b skip = some u) : HasLane n c u :=
  compact_sound hn hs ⟨j,hj,holdsOr hr (noMark hn sp absent),holdsOr hb (noMark hn sp absent)⟩ f

theorem separateQueues_sound (hn : n ≤ 218) (hs : sz ≤ 2^g) {flags}
    (hw : Witness n c sz r b) (h : separateQueues n g sz r b flags = some (u,v)) :
    HasLane n c u ∨ HasLane n c v := by
  obtain ⟨l,hl,hr,hb⟩ := hw
  let tag := Nat.land (tiles g 1) flags
  have sp : Sparse tag := sparseLand (sparseRoots g)
  unfold separateQueues at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i left hleft
    split at h
    · contradiction
    · rename_i right hright
      cases h
      by_cases ht : Bit tag (230*l)
      · have absent : ¬ Bit (Nat.xor (tiles g 1) tag) (230*l) :=
          fun hv => (bxor.mp hv).mp (root_bit (Nat.lt_of_lt_of_le hl hs)) ht
        exact Or.inl (filter_sound hn hs hl hr hb (sparseXor (sparseRoots g) sp) absent hleft)
      · exact Or.inr (filter_sound hn hs hl hr hb sp ht hright)

theorem queues_sound (hn : n ≤ 218) (hs : sz ≤ 2^g) {flags}
    (hw : Witness n c sz r b) (h : queues n g sz r b flags = some (u,v)) :
    HasLane n c u ∨ HasLane n c v := by
  unfold queues at h
  split at h
  · exact separateQueues_sound hn hs hw h
  · split at h
    · contradiction
    · rename_i z hz
      cases h
      exact Or.inr (compact_sound hn hs hw hz)

theorem laneNonempty (hu : HasLane n c u) : u.size ≠ 0 := by
  obtain ⟨l,hl,_⟩ := hu
  omega

theorem drain_sound {k e : Nat} (hn : n ≤ 218) (hc : Avoids n c) (he : Local n k e c)
    {depth : Nat} {s : Batch}
    (hu : HasLane n c s) (h : drain n k e depth s = true) : False := by
  induction depth generalizing s with
  | zero =>
    rw [drain] at h
    exact laneNonempty hu (Nat.eq_of_beq_eq_true h)
  | succ d ih =>
    rw [drain] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i hs0
      let g := height 14 s.size
      have hs : s.size ≤ 2^g := boundOf hs0
      obtain ⟨l,hl,hr,hb⟩ := hu
      have hf : Fits n (Nat.land s.red (tiles g (low n))) :=
        fun _ hi => belongs (band.mp hi).2
      have hr' : Holds n l c true (Nat.land s.red (tiles g (low n))) :=
        fun _ hx hi => hr _ hx (band.mp hi).1
      have ha := wave_sound (g:=g) hn hc hf hr' hb
      split at h
      · contradiction
      · rename_i x y hq
        have hp := queues_sound hn hs ⟨l,hl,push_sound hn he ha.2.1 ha.2.2,ha.2.2⟩ hq
        split at h
        · rename_i hy
          have hi := hp.resolve_right (fun h' => laneNonempty h' (Nat.eq_of_beq_eq_true hy))
          split at h
          · rename_i hx
            exact laneNonempty hi (Nat.eq_of_beq_eq_true hx)
          · exact ih hi h
        · split at h
          · contradiction
          · rename_i hle
            apply ih _ h
            apply append_sound hn
            exact hp.imp id (fun hw => expand_sound hn hc he (boundOf hle) hw)

end Green14Lanes

namespace Green14KernelCertificate.HitSearch
open Green14Lanes

def AcceptedRows (n k e : Nat) (u : Clues) : Prop :=
  ∀ c : Nat → Bool, (∀ l ∈ u, l.1 < n ∧ c l.1 = l.2) →
    Local n k e c → HasProgression n 15 c

def Available (k e : Nat) : Prop :=
  ∀ c, ¬ HasProgression 218 15 c → Local 218 k e c

theorem plain : Available 0 0 := fun _ _ => Or.inl rfl

variable {n k e i a b m hi : Nat} {u : Clues}

theorem withRows (src : Available k e) (h : AcceptedRows n k e u) : Family n u := by
  intro c s fit _ _ fits
  apply Classical.byContradiction
  intro bad
  apply bad
  apply shiftProgression fit
  apply h (fun j => c (s+j)) fits
  exact (src c bad).imp_right fun rows => restrictRows rows fit

end Green14KernelCertificate.HitSearch

/- Every internal item is either a colour split or an interval split.
   The latter changes the board width and may shift all existing clues.
   No external count is used to infer that a subproblem is empty. -/
namespace Green14KernelCertificate.HitSearch

def midSpan (n : Nat) := (218-n)/2

theorem splitSpan {n : Nat} {u : Clues}
    (_small : n < 218) (initial : Family (218-midSpan n) u)
    (remaining : Family (n+(midSpan n+1)) (offsetUnits (midSpan n+1) u)) :
    Family n u := by
  intro c s fit _ _ hu
  by_cases hl : s ≤ midSpan n
  · apply initial c s (by unfold midSpan at *; omega) (Nat.zero_le _) (by unfold midSpan at *; omega)
    intro l h
    obtain ⟨hb,hc⟩ := hu l h
    exact ⟨by unfold midSpan; omega,hc⟩
  · let a := midSpan n+1
    apply remaining c (s-a) (by unfold a; omega) (Nat.zero_le _) (by unfold a; omega)
    intro l h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hb,hc⟩ := hu v hv
    change a+v.1 < n+a ∧ c (s-a+(a+v.1)) = v.2
    exact ⟨by omega,by rwa [show s-a+(a+v.1)=s+v.1 by unfold a; omega]⟩

inductive Outline where
  | bulk
  | pair (extend : Bool) (left right : Outline)

def Outline.decode : Nat → Nat → Outline × Nat
  | 0,m => (.bulk,m)
  | fuel+1,m =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => (.bulk,Nat.shiftRight m 1)
    | false =>
      let a := decode fuel (Nat.shiftRight m 2)
      let b := decode fuel a.2
      (.pair (Nat.beq (Nat.land m 2) 2) a.1 b.1,b.2)

end Green14KernelCertificate.HitSearch

open Green14KernelCertificate Green14KernelCertificate.HitSearch

/- Combine leaves of equal width, even when separated by span cases.
   Schedule bytes cut the current batch after m lanes. Zero consumes
   its entire remainder. A separate obligation checks that nothing remains. -/
/- Specialization of the verified search above for windows up to 195 cells. -/
namespace Green14Short

def low (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 207 n))

def gather (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => gather f k (Nat.lor a (f (Nat.add k 1)))

end Green14Short

/- Proofs use only the core library. The invariant is conditional on any
   *one* genuine lane. Other lanes may already contain contradictory facts. -/
namespace Green14Short

def Bit (m i : Nat) : Prop := m.testBit i = true

theorem bor {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _
  simp [Bit]

theorem band {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _
  simp [Bit]

theorem down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _
  simp [Bit, Nat.add_comm]

theorem up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

theorem blow {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one]

theorem belongs {g n i} (h : Bit (tiles g (low n)) i) :
    ∃ j x, i = 207*j+x ∧ x < n := by
  induction g generalizing i with
  | zero => exact ⟨0, i, by omega, blow.mp h⟩
  | succ g ih =>
    rw [tiles, bor, up, show Nat.shiftLeft 207 g = 207 * 2^g from Nat.shiftLeft_eq _ _] at h
    rcases h with l | ⟨hgt, r⟩
    · exact ih l
    · obtain ⟨j,x,he,hx⟩ := ih r
      exact ⟨2^g+j,x,by omega,hx⟩

def Fits (n m : Nat) : Prop := ∀ i, Bit m i → ∃ k x, i = 207*k+x ∧ x < n
def Holds (n j : Nat) (c : Nat → Bool) (color : Bool) (m : Nat) : Prop :=
  ∀ x, x < n → Bit m (207*j+x) → c x = color

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  (∀ a d, 0 < d → a+2*d < n → c a = true → c (a+d) = true → c (a+2*d) = true → False) ∧
  (∀ a d, 0 < d → a+14*d < n → ∃ t < 15, c (a+t*d) = true)

variable {n j d r b g : Nat} {c : Nat → Bool}

/- A run is consulted only after proving that its entire range is in the
   selected lane. A demand carries a range witness for *every* lane so that
   no recursive split can move an obligation into the next board. -/
def Run (n j : Nat) (c : Nat → Bool) (d k m : Nat) : Prop :=
  ∀ x, x+k*d < n+d → Bit m (207*j+x) → ∀ t < k, c (x+t*d) = false

def Need (n j : Nat) (c : Nat → Bool) (d k m : Nat) : Prop :=
  ∀ i, Bit m i → ∃ l x, i = 207*l+x ∧ x+k*d < n+d ∧
    (l = j → ∃ t < k, c (x+t*d) = true)

variable {p q a m : Nat}

theorem run1 (hb : Holds n j c false b) : Run n j c d 1 b := by
  intro x hx h t ht
  rw [Nat.one_mul] at hx
  rw [show t=0 by omega, Nat.zero_mul, Nat.add_zero]
  exact hb _ (by omega) h

theorem runJoin (ha : Run n j c d p a) (hb : Run n j c d q b) :
    Run n j c d (p+q) (Nat.land a (Nat.shiftRight b (p*d))) := by
  intro x hx h t ht
  rw [Nat.add_mul] at hx
  rw [band, down, Nat.add_assoc] at h
  by_cases hp : t < p
  · exact ha _ (by omega) h.1 t hp
  · have hq := hb _ (by omega) h.2 (t-p) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t))] at hq
    exact hq

theorem needOr (ha : Need n j c d p a) (hb : Need n j c d p b) :
    Need n j c d p (Nat.lor a b) :=
  fun i h => (bor.mp h).elim (ha i) (hb i)

theorem needLeft (hm : Need n j c d (p+q) m) (hb : Run n j c d q b) :
    Need n j c d p (Nat.land m (Nat.shiftRight b (p*d))) := by
  intro i hi
  rw [band, down] at hi
  obtain ⟨l,x,rfl,hx,hr⟩ := hm i hi.1
  rw [Nat.add_mul] at hx
  refine ⟨l,x,rfl,by omega,?_⟩
  rintro rfl
  obtain ⟨t,ht,hc⟩ := hr rfl
  by_cases hp : t < p
  · exact ⟨t,hp,hc⟩
  · have hbit := hi.2
    rw [Nat.add_assoc] at hbit
    have hq := hb _ (by omega) hbit (t-p) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t)), hc] at hq
    contradiction

theorem needRight (hm : Need n j c d (p+q) m) (hb : Run n j c d p b) :
    Need n j c d q (Nat.shiftLeft (Nat.land m b) (p*d)) := by
  intro i hi
  rw [up, band] at hi
  obtain ⟨l,x,he,hx,hr⟩ := hm _ hi.2.1
  rw [Nat.add_mul] at hx
  refine ⟨l,x+p*d,by rw [← Nat.add_assoc, ← he, Nat.sub_add_cancel hi.1],
    by rw [Nat.add_assoc]; exact hx,?_⟩
  rintro rfl
  obtain ⟨t,ht,hc⟩ := hr rfl
  by_cases hp : t < p
  · have ht' := hi.2.2
    rw [he] at ht'
    have hq := hb _ (by omega) ht' t hp
    rw [hc] at hq
    contradiction
  · refine ⟨t-p,by omega,?_⟩
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : p ≤ t))]
    exact hc

theorem needAll (hc : Avoids n c) (hd : 0 < d) :
    Need n j c d 15 (tiles g (low (Nat.sub n (Nat.mul 14 d)))) := by
  intro i h
  obtain ⟨l,x,he,hx⟩ := belongs h
  change x < n - 14*d at hx
  exact ⟨l,x,he,by omega, fun _ => hc.2 x d hd (by omega)⟩

theorem need_one (hn : n ≤ 195) (h : Need n j c d 1 m) :
    Fits n m ∧ Holds n j c true m := by
  constructor
  · intro i hi
    obtain ⟨k,y,he,hy,_⟩ := h i hi
    rw [Nat.one_mul] at hy
    exact ⟨k,y,he,by omega⟩
  · intro x hx hm
    obtain ⟨k,y,he,hy,hr⟩ := h _ hm
    rw [Nat.one_mul] at hy
    have hkj : k = j := by omega
    have hyx : y = x := by omega
    obtain ⟨t,ht,hc⟩ := hr hkj
    rw [hyx, show t=0 by omega, Nat.zero_mul, Nat.add_zero] at hc
    exact hc

theorem gather_cases (f : Nat → Nat) (k acc : Nat) {i : Nat}
    (h : Bit (gather f k acc) i) : Bit acc i ∨ ∃ d, 0 < d ∧ d ≤ k ∧ Bit (f d) i := by
  induction k generalizing acc with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [gather] at h
    rcases ih _ h with h' | ⟨d,hd,hl,hb⟩
    · rcases bor.mp h' with hacc | htop
      · exact Or.inl hacc
      · exact Or.inr ⟨k+1, by omega, Nat.le_refl _, htop⟩
    · exact Or.inr ⟨d,hd,by omega,hb⟩

end Green14Short

/- Work in lanes of P=207 bits. Divide 1..108 into groups p+1..p+12.
   Before testing one group, thin the three copies of the red board to
   [0,n-2p), [p,n-p), [2p,n). Only twelve guard bits are needed. -/
namespace Green14Short

def slice (n g p a r : Nat) : Nat :=
  Nat.land r (Nat.shiftLeft (tiles g (low (Nat.sub n (Nat.mul 2 p)))) a)

def bans3 (d early middle late : Nat) : Nat :=
  Nat.lor
    (Nat.lor (Nat.shiftRight (Nat.land middle (Nat.shiftRight late d)) d)
      (Nat.shiftLeft (Nat.land middle (Nat.shiftLeft early d)) d))
    (Nat.land (Nat.shiftLeft early d) (Nat.shiftRight late d))

def stripe (n g p r b : Nat) : Nat :=
  let early := slice n g p 0 r
  let middle := slice n g p p r
  let late := slice n g p (Nat.mul 2 p) r
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor b (bans3 (Nat.add p 12) early middle late)) (bans3 (Nat.add p 11) early middle late)) (bans3 (Nat.add p 10) early middle late)) (bans3 (Nat.add p 9) early middle late)) (bans3 (Nat.add p 8) early middle late)) (bans3 (Nat.add p 7) early middle late)) (bans3 (Nat.add p 6) early middle late)) (bans3 (Nat.add p 5) early middle late)) (bans3 (Nat.add p 4) early middle late)) (bans3 (Nat.add p 3) early middle late)) (bans3 (Nat.add p 2) early middle late)) (bans3 (Nat.add p 1) early middle late))

def sweep (n g r : Nat) : Nat → Nat → Nat
  | 0,b => b
  | k+1,b => sweep n g r k (stripe n g (Nat.mul 12 k) r b)

variable {n g p r b j d a i : Nat} {c : Nat → Bool}

theorem sliced (h : Bit (slice n g p a r) i) :
    ∃ k y, i = 207*k+y ∧ a ≤ y ∧ y+2*p < n+a ∧ Bit r (207*k+y) := by
  obtain ⟨hr,h'⟩ := band.mp h
  obtain ⟨le,hv⟩ := up.mp h'
  obtain ⟨k,x,he,hx⟩ := belongs hv
  change x < n - 2*p at hx
  have eq : i = 207*k+(x+a) := by omega
  exact ⟨k,x+a,eq,by omega,by omega,by rwa [← eq]⟩

theorem bans3_sound (hn : n ≤ 195) (hc : Avoids n c) (hr : Holds n j c true r)
    (hd : p < d) (small : d ≤ p+12) :
    Holds n j c false (bans3 d (slice n g p 0 r) (slice n g p p r)
      (slice n g p (2*p) r)) := by
  intro x hx h
  cases hcx : c x with
  | false => rfl
  | true =>
    exfalso
    unfold bans3 at h
    simp only [bor,band,down,up] at h
    rcases h with ((⟨hm,ht⟩ | ⟨le,hm,le',hf⟩) | ⟨⟨le,hf⟩,ht⟩)
    · obtain ⟨k,y,ey,hy,hy',my⟩ := sliced hm
      obtain ⟨l,z,ez,hz,hz',tz⟩ := sliced ht
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      rw [show y = x+d by omega] at my
      rw [show z = x+2*d by omega] at tz
      exact hc.1 x d (by omega) (by omega) hcx (hr _ (by omega) my) (hr _ (by omega) tz)
    · obtain ⟨k,y,ey,hy,hy',my⟩ := sliced hm
      obtain ⟨l,z,ez,hz,hz',fz⟩ := sliced hf
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      apply hc.1 z d (by omega) (by omega) (hr _ (by omega) fz)
      · rw [show z+d=y by omega]
        exact hr _ (by omega) my
      · rwa [show z+2*d=x by omega]
    · obtain ⟨k,y,ey,hy,hy',fy⟩ := sliced hf
      obtain ⟨l,z,ez,hz,hz',tz⟩ := sliced ht
      have ky : k = j := by omega
      have lz : l = j := by omega
      subst k l
      apply hc.1 y d (by omega) (by omega) (hr _ (by omega) fy)
      · rwa [show y+d=x by omega]
      · rw [show y+2*d=z by omega]
        exact hr _ (by omega) tz

theorem stripe_sound (hn : n ≤ 195) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c false (stripe n g p r b) := by
  intro x hx h
  unfold stripe at h
  rcases gather_cases (fun t => bans3 (Nat.add p t) (slice n g p 0 r) (slice n g p p r) (slice n g p (2*p) r)) 12 b h with old | ⟨t,ht,hb',new⟩
  · exact hb _ hx old
  · exact bans3_sound (p:=p) (d:=p+t) (g:=g) hn hc hr (by omega) (by omega) x hx new

theorem sweep_sound (hn : n ≤ 195) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) (k : Nat) :
    Holds n j c false (sweep n g r k b) := by
  induction k generalizing b with
  | zero => exact hb
  | succ k ih => exact ih (stripe_sound hn hc hr hb)

end Green14Short

/- Concatenate after Lanes.lean for a standalone core-library test.
   Stable routing uses an untrusted parallel prefix count. Only the disjoint
   extraction and range checks matter for proof of coverage. -/
namespace Green14Short

def Sparse (v : Nat) := ∀ i, Bit v i → ∃ j, i = 207*j

def spread (v : Nat) := Nat.sub (Nat.shiftLeft v 207) v

theorem spread_eq (v : Nat) : spread v = v * (2^207 - 1) := by
  change (v <<< 207) - v = _
  rw [Nat.shiftLeft_eq, Nat.mul_sub, Nat.mul_one]

theorem sparseMod {v} (h : Sparse v) :
    v % 2^207 = if v.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i = 0
  · subst i
    cases hb : v.testBit 0 <;> simp
  · have he : (if v.testBit 0 then 1 else 0 : Nat).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have : 2^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      split <;> omega
    rw [he]
    by_cases hlo : i < 207
    · have hv : v.testBit i = false := by
        cases hb : v.testBit i with
        | false => rfl
        | true =>
          obtain ⟨j,hj⟩ := h i hb
          omega
      simp [hv]
    · simp [hlo]

theorem sparseDiv {v} (h : Sparse v) : Sparse (v / 2^207) := by
  intro i hi
  unfold Bit at hi
  rw [Nat.testBit_div_two_pow] at hi
  obtain ⟨j,hj⟩ := h _ hi
  exact ⟨j-1,by omega⟩

theorem lowProduct {v} (h : Sparse v) : v % 2^207 * (2^207-1) < 2^207 := by
  rw [sparseMod h]
  have hp := Nat.two_pow_pos 207
  split
  · rw [Nat.one_mul]
    exact Nat.sub_lt hp (by decide)
  · rw [Nat.zero_mul]
    exact hp

theorem spread_at {v} (h : Sparse v) (j x : Nat) (hx : x < 207) :
    Bit (spread v) (207*j+x) ↔ Bit v (207*j) := by
  induction j generalizing v with
  | zero =>
    have lt := lowProduct h
    unfold Bit
    rw [spread_eq, ← Nat.div_add_mod v (2^207), Nat.add_mul, Nat.mul_assoc,
        Nat.testBit_two_pow_mul_add _ lt, Nat.div_add_mod, Nat.mul_zero, Nat.zero_add,
        if_pos hx, sparseMod h]
    cases hb : v.testBit 0
    · simp
    · change (2^207 - 1 : Nat).testBit x = true ↔ true = true
      rw [Nat.testBit_two_pow_sub_one]
      simp [hx]
  | succ j ih =>
    have lt := lowProduct h
    have recu := ih (sparseDiv h)
    unfold Bit at recu ⊢
    rw [spread_eq, ← Nat.div_add_mod v (2^207), Nat.add_mul, Nat.mul_assoc,
        Nat.testBit_two_pow_mul_add _ lt, Nat.div_add_mod, if_neg (by omega),
        show 207*(j+1)+x-207 = 207*j+x by omega]
    rw [spread_eq, Nat.testBit_div_two_pow, show 207*j+207=207*(j+1) by omega] at recu
    exact recu

theorem sparseRoots (g : Nat) : Sparse (tiles g 1) := by
  intro i h
  have he : (1:Nat) = low 1 := rfl
  rw [he] at h
  obtain ⟨k,x,he',hx⟩ := belongs h
  exact ⟨k,by omega⟩

theorem sparseLand {v w} (h : Sparse v) : Sparse (Nat.land v w) :=
  fun i hi => h i (band.mp hi).1

theorem sparseDrop {v} (h : Sparse v) (jump : Nat) :
    Sparse (Nat.shiftRight v (207*jump)) := by
  intro i hi
  obtain ⟨j,hj⟩ := h _ (down.mp hi)
  exact ⟨j-jump,by omega⟩

theorem bxor {v w i} : Bit (Nat.xor v w) i ↔ (Bit v i ↔ ¬ Bit w i) := by
  change Bit (v ^^^ w) i ↔ _
  cases h : v.testBit i <;> cases h' : w.testBit i <;> simp [Bit,Nat.testBit_xor,h,h']

theorem sparseXor {v w} (h : Sparse v) (h' : Sparse w) : Sparse (Nat.xor v w) := by
  intro i hi
  by_cases hp : Bit v i
  · exact h _ hp
  · by_cases hq : Bit w i
    · exact h' _ hq
    · exact False.elim (hp ((bxor.mp hi).mpr hq))

theorem zeroBit {i : Nat} : ¬ Bit 0 i := by simp [Bit]

def route (jump stay dest v : Nat) : Nat :=
  Nat.lor (Nat.land v (spread stay)) (Nat.land (Nat.shiftRight v (207*jump)) (spread dest))

structure Bundle where
  keep : Nat
  rank : Nat
  red : Nat
  blue : Nat

def hop (k : Nat) (s : Bundle) : Option Bundle :=
  let jump := Nat.shiftLeft 1 k
  let dist := Nat.mul 207 jump
  let move := Nat.land s.keep (Nat.shiftRight s.rank k)
  let stay := Nat.xor s.keep move
  let dest := Nat.shiftRight move dist
  let bad := Nat.lor (Nat.land move (low dist)) (Nat.land stay dest)
  match Nat.beq bad 0 with
  | false => none
  | true =>
    some ⟨Nat.lor stay dest, route jump stay dest s.rank, route jump stay dest s.red,
      route jump stay dest s.blue⟩

def Network : Nat → Nat → Bundle → Option Bundle
  | 0, _, s => some s
  | k+1, pos, s =>
    match hop pos s with
    | none => none
    | some t => Network k (Nat.add pos 1) t

variable {n j jump stay dest v : Nat} {c : Nat → Bool} {col : Bool}

theorem routeStay (hn : n ≤ 195) (hd : Sparse dest) (no : ¬ Bit dest (207*j))
    (hv : Holds n j c col v) : Holds n j c col (route jump stay dest v) := by
  intro x hx hb
  rcases bor.mp hb with hw | hm
  · exact hv x hx (band.mp hw).1
  · exact False.elim (no ((spread_at hd j x (by omega)).mp (band.mp hm).2))

theorem routeMove (hn : n ≤ 195) (hs : Sparse stay) (hj : jump ≤ j)
    (no : ¬ Bit stay (207*(j-jump))) (hv : Holds n j c col v) :
    Holds n (j-jump) c col (route jump stay dest v) := by
  intro x hx hb
  rcases bor.mp hb with hw | hm
  · exact False.elim (no ((spread_at hs _ x (by omega)).mp (band.mp hw).2))
  · have hh := down.mp (band.mp hm).1
    rw [show 207*(j-jump)+x+207*jump=207*j+x by omega] at hh
    exact hv x hx hh

def Covered (n : Nat) (c : Nat → Bool) (s : Bundle) : Prop :=
  Sparse s.keep ∧ ∃ j, Bit s.keep (207*j) ∧ Holds n j c true s.red ∧ Holds n j c false s.blue

theorem hop_sound (hn : n ≤ 195) {s t : Bundle} {k : Nat} (hs : Covered n c s)
    (h : hop k s = some t) : Covered n c t := by
  obtain ⟨hsp,j,hj,hr,hb⟩ := hs
  let a := Nat.shiftLeft 1 k
  let move := Nat.land s.keep (Nat.shiftRight s.rank k)
  let left := Nat.xor s.keep move
  let gone := Nat.shiftRight move (207*a)
  have hm : Sparse move := sparseLand hsp
  have hl := sparseXor hsp hm
  have hg := sparseDrop hm a
  unfold hop at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i good
    have he : Nat.lor (Nat.land move (low (207*a))) (Nat.land left gone) = 0 :=
      Nat.eq_of_beq_eq_true good
    have disj (i : Nat) (f : Bit left i) (g : Bit gone i) : False := by
      apply zeroBit (i:=i)
      rw [← he]
      exact bor.mpr (Or.inr (band.mpr ⟨f,g⟩))
    cases h
    constructor
    · intro i hi
      exact (bor.mp hi).elim (hl _) (hg _)
    · by_cases hp : Bit move (207*j)
      · have ha : a ≤ j := by
          by_cases hlt : j < a
          · exfalso
            apply zeroBit (i:=207*j)
            rw [← he]
            exact bor.mpr (Or.inl (band.mpr ⟨hp,blow.mpr (by omega)⟩))
          · omega
        have hdest : Bit gone (207*(j-a)) := by
          apply down.mpr
          rwa [show 207*(j-a)+207*a=207*j by omega]
        have hnot := fun f => disj _ f hdest
        exact ⟨j-a, bor.mpr (Or.inr hdest), routeMove hn hl ha hnot hr, routeMove hn hl ha hnot hb⟩
      · have hleft : Bit left (207*j) := bxor.mpr ⟨fun _ => hp,fun _ => hj⟩
        have hnot := disj _ hleft
        exact ⟨j,bor.mpr (Or.inl hleft),routeStay hn hg hnot hr,routeStay hn hg hnot hb⟩

theorem network_sound (hn : n ≤ 195) {s t : Bundle} {k pos : Nat} (hs : Covered n c s)
    (h : Network k pos s = some t) : Covered n c t := by
  induction k generalizing pos s with
  | zero =>
    rw [Network] at h
    cases h
    exact hs
  | succ k ih =>
    rw [Network] at h
    split at h
    · contradiction
    · rename_i he
      exact ih (hop_sound hn hs he) h

theorem root_bit {g j : Nat} (hj : j < 2^g) : Bit (tiles g 1) (207*j) := by
  induction g generalizing j with
  | zero =>
    have hj' : j = 0 := by simpa using hj
    subst j
    rfl
  | succ g ih =>
    rw [tiles, bor, up, show Nat.shiftLeft 207 g = 207*2^g from Nat.shiftLeft_eq _ _]
    rw [Nat.pow_succ] at hj
    by_cases hl : j < 2^g
    · exact Or.inl (ih hl)
    · exact Or.inr ⟨by omega, by rw [show 207*j-207*2^g=207*(j-2^g) by omega]; exact ih (by omega)⟩

section
variable {a b i : Nat}
theorem bit_parity : Bit a i ↔ a / 2^i % 2 = 1 := by
  simp only [Bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem clear_above (off : ¬ Bit a i) (on : Bit (a+b) i) :
    (a+b)/2^(i+1) = a/2^(i+1) + b/2^(i+1) := by
  rw [bit_parity] at off on
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  rw [Nat.add_div (Nat.two_pow_pos i)] at on ⊢
  by_cases h : 2^i ≤ a % 2^i + b % 2^i
  · simp only [if_pos h] at on ⊢
    omega
  · simp only [if_neg h] at on ⊢
    omega

theorem clear_interval {s t : Nat} (lo : s ≤ t)
    (start : (a+b)/2^s = a/2^s + b/2^s)
    (span : ∀ i, s ≤ i → i ≤ t → ¬ Bit b i) :
    Bit (a+b) t ↔ Bit a t := by
  have clear (i : Nat) (hl : s ≤ i) (hh : i ≤ t) :
      (a+b)/2^i = a/2^i + b/2^i := by
    induction i with
    | zero =>
      have hs : s = 0 := by omega
      subst s
      exact start
    | succ i ih =>
      by_cases h : s = i+1
      · rw [← h]; exact start
      have hi : s ≤ i := by omega
      have hb := span i hi (by omega)
      rw [bit_parity] at hb
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih hi (by omega)]
      omega
  have h := span t lo (Nat.le_refl _)
  rw [bit_parity] at h
  rw [bit_parity,bit_parity,clear t lo (Nat.le_refl _)]
  omega

end

/- A red/blue overlap raises one carry bit per 207-bit lane. The last
   bit before each lane is clear in both addends, so earlier lanes cannot
   affect the flag. For soundness it suffices to prove absence of a flag
   for a lane still compatible with the putative colouring. -/
theorem guard_carry {a b i : Nat} (ha : ¬ Bit a i) (hb : ¬ Bit b i) :
    (a+b)/2^(i+1) = a/2^(i+1) + b/2^(i+1) := by
  rw [bit_parity] at ha hb
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,Nat.add_div (Nat.two_pow_pos i)]
  split <;> omega

theorem reset_carry {a b : Nat} (j : Nat)
    (off : ∀ i, i+1 = 207*j → ¬ Bit a i ∧ ¬ Bit b i) :
    (a+b)/2^(207*j) = a/2^(207*j) + b/2^(207*j) := by
  cases eq : 207*j with
  | zero => simp
  | succ i =>
    have h := off i eq.symm
    exact guard_carry h.1 h.2

def clash (n g r b : Nat) : Nat :=
  let z := Nat.land (Nat.land r b) (tiles g (low n))
  Nat.shiftRight (Nat.add (tiles g (low 195)) z) 195

theorem consistent {g r b : Nat} (hn : n ≤ 195)
    (hr : Holds n j c true r) (hb : Holds n j c false b) : ¬ Bit (clash n g r b) (207*j) := by
  intro h
  let z := Nat.land (Nat.land r b) (tiles g (low n))
  let m := tiles g (low 195)
  have off : ∀ i, i+1 = 207*j → ¬ Bit m i ∧ ¬ Bit z i := by
    intro i hi
    constructor
    · intro bit
      obtain ⟨t,x,e,hx⟩ := belongs bit
      omega
    · intro bit
      obtain ⟨t,x,e,hx⟩ := belongs (band.mp bit).2
      omega
  have clear (i : Nat) (lo : 207*j ≤ i) (hi : i ≤ 207*j+195) : ¬ Bit z i := by
    intro bit
    obtain ⟨pair,inside⟩ := band.mp bit
    obtain ⟨l,y,e,hy⟩ := belongs inside
    have : l = j := by omega
    subst l
    subst i
    exact Bool.noConfusion ((hr _ hy (band.mp pair).1).symm.trans (hb _ hy (band.mp pair).2))
  have hm : Bit m (207*j+195) :=
    (clear_interval (by omega) (reset_carry j off) clear).mp (down.mp h)
  obtain ⟨t,x,e,hx⟩ := belongs hm
  omega

def roots (g sz : Nat) := Nat.land (tiles g 1) (low (Nat.mul 207 sz))

def live (n g sz r b : Nat) : Nat :=
  let starts := roots g sz
  Nat.xor starts (Nat.land starts (clash n g r b))

def Witness (n : Nat) (c : Nat → Bool) (sz r b : Nat) : Prop :=
  ∃ j, j < sz ∧ Holds n j c true r ∧ Holds n j c false b

theorem startCovered {g sz r b rank : Nat} (hn : n ≤ 195) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) : Covered n c ⟨live n g sz r b, rank, r, b⟩ := by
  have sp : Sparse (roots g sz) := sparseLand (sparseRoots _)
  obtain ⟨l,hl,hr,hb⟩ := hw
  have root : Bit (roots g sz) (207*l) :=
    band.mpr ⟨root_bit (Nat.lt_of_lt_of_le hl hsz),blow.mpr (show 207*l < 207*sz by omega)⟩
  exact ⟨sparseXor sp (sparseLand sp),l,
    bxor.mpr ⟨fun _ h => consistent hn hr hb (band.mp h).2,fun _ => root⟩,hr,hb⟩

def prefixRanks (mask : Nat) : Nat → Nat → Nat
  | 0, z => z
  | k+1, z =>
    let t := prefixRanks mask k z
    Nat.land mask (Nat.add t (Nat.shiftLeft t (Nat.shiftLeft 207 k)))

structure Batch where
  size : Nat
  red : Nat
  blue : Nat

def scatter (n g sz r b : Nat) : Option Batch :=
  let keeps := live n g sz r b
  match Nat.beq keeps 0 with
  | true => some ⟨0,0,0⟩
  | false =>
    let mask := low (Nat.mul 207 sz)
    let ranks := prefixRanks mask g (Nat.xor (roots g sz) keeps)
    let count := Nat.sub sz (Nat.shiftRight ranks (Nat.mul 207 (Nat.sub sz 1)))
    match Network g 0 ⟨keeps,ranks,r,b⟩ with
    | none => none
    | some t =>
      match Nat.beq (Nat.shiftRight t.keep (Nat.mul 207 count)) 0 with
      | false => none
      | true => some ⟨count,t.red,t.blue⟩

theorem scatter_sound {g sz r b : Nat} {out : Batch} (hn : n ≤ 195) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) (h : scatter n g sz r b = some out) :
    Witness n c out.size out.red out.blue := by
  unfold scatter at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨_,l,hl,_,_⟩ := startCovered (rank:=0) hn hsz hw
    change Bit (live n g sz r b) (207*l) at hl
    rw [Nat.eq_of_beq_eq_true he] at hl
    exact False.elim (zeroBit hl)
  · split at h
    · contradiction
    · rename_i t hnet
      obtain ⟨_,l,hl,hr,hb⟩ := network_sound hn (startCovered hn hsz hw) hnet
      split at h
      · contradiction
      · rename_i he
        cases h
        refine ⟨l,?_,hr,hb⟩
        have hz := Nat.eq_of_beq_eq_true he
        generalize Nat.sub sz _ = count at hz ⊢
        change Nat.shiftRight t.keep (207*count) = 0 at hz
        change l < count
        by_cases hlt : l < count
        · exact hlt
        · exfalso
          apply zeroBit (i:=207*l-207*count)
          rw [← hz, down, Nat.sub_add_cancel (by omega : 207*count ≤ 207*l)]
          exact hl

/- If the compaction will preserve every active lane the two original
   buffers are already a valid representation. This shortcut also works
   for buffers carrying unused bits above the last meaningful lane. -/
def compact (n g sz r b : Nat) : Option Batch :=
  match Nat.beq (live n g sz r b) (roots g sz) with
  | true => some ⟨sz,r,b⟩
  | false => scatter n g sz r b

theorem compact_sound {g sz r b : Nat} {out : Batch} (hn : n ≤ 195) (hsz : sz ≤ 2^g)
    (hw : Witness n c sz r b) (h : compact n g sz r b = some out) :
    Witness n c out.size out.red out.blue := by
  unfold compact at h
  split at h
  · cases h
    exact hw
  · exact scatter_sound hn hsz hw h

end Green14Short

/- Concatenate after Lanes.lean. The two length-eight subwindows share
   the middle term. The opposite seven terms certify each demand. -/
namespace Green14Short

def halfDemand (s b k : Nat) : Nat :=
  Nat.lor (Nat.land s (Nat.shiftRight b k)) (Nat.shiftLeft (Nat.land s b) k)

def overlap15 (n g d b : Nat) : Nat :=
  halfDemand (halfDemand (halfDemand (Nat.lor (Nat.land (tiles g (low (Nat.sub n (Nat.mul 14 d)))) (Nat.shiftRight (Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 3 d))) (Nat.mul 8 d))) (Nat.shiftLeft (Nat.land (tiles g (low (Nat.sub n (Nat.mul 14 d)))) (Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 3 d)))) (Nat.mul 7 d))) (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d))) (Nat.mul 4 d)) (Nat.land b (Nat.shiftRight b d)) (Nat.mul 2 d)) b d

/- There is no length-15 arithmetic progression of step d when
   n ≤ 14d. Only the positive direction of this reasoning is needed. -/
def inRange (n g d b : Nat) : Nat :=
  match Nat.ble n (Nat.mul 14 d) with
  | true => 0
  | false => overlap15 n g d b

def redStep (n g r b : Nat) : Nat :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor r (inRange n g 15 b)) (inRange n g 14 b)) (inRange n g 13 b)) (inRange n g 12 b)) (inRange n g 11 b)) (inRange n g 10 b)) (inRange n g 9 b)) (inRange n g 8 b)) (inRange n g 7 b)) (inRange n g 6 b)) (inRange n g 5 b)) (inRange n g 4 b)) (inRange n g 3 b)) (inRange n g 2 b)) (inRange n g 1 b))

def wave (n g r b : Nat) : Nat × Nat :=
  let mask := tiles g (low n)
  let b1 := Nat.land mask (sweep n g r (Nat.div (Nat.add n 22) 24) b)
  (redStep n g r b1,b1)

end Green14Short

namespace Green14Short

variable {n g j d k b s r : Nat} {c : Nat → Bool}

theorem run7 (h : Run n j c d 4 b) : Run n j c d 7 (Nat.land b (Nat.shiftRight b (3*d))) := by
  intro x hx hb t ht
  rw [band, down, Nat.add_assoc] at hb
  by_cases hl : t < 4
  · exact h _ (by omega) hb.1 t hl
  · have hq := h _ (by omega) hb.2 (t-3) (by omega)
    rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right d (by omega : 3 ≤ t))] at hq
    exact hq

theorem half_need (h : Need n j c d (k+k) s) (hb : Run n j c d k b) :
    Need n j c d k (halfDemand s b (k*d)) :=
  needOr (needLeft h hb) (needRight h hb)

theorem overlap_need (hc : Avoids n c) (hd : 0 < d) (hb : Holds n j c false b) :
    Need n j c d 1 (overlap15 n g d b) := by
  have u : Run n j c d 1 b := run1 hb
  have u2 := runJoin u u
  have u4 := runJoin u2 u2
  have u7 := run7 u4
  have st := needAll (j:=j) (g:=g) hc hd
  have s8 := needOr (needLeft (p:=8) st u7) (needRight (q:=8) st u7)
  have s1 := half_need (half_need (half_need s8 u4) u2) u
  simp only [Nat.one_mul] at s1
  exact s1

theorem inRange_need (hc : Avoids n c) (hd : 0 < d) (hb : Holds n j c false b) :
    Need n j c d 1 (inRange n g d b) := by
  unfold inRange
  split
  · exact fun _ h => False.elim (zeroBit h)
  · exact overlap_need hc hd hb

theorem redStep_sound (hn : n ≤ 195) (hc : Avoids n c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c true (redStep n g r b) := by
  intro x hx hi
  rcases gather_cases (fun d => inRange n g d b) 15 r hi with hl | ⟨d,hd,_,hh⟩
  · exact hr _ hx hl
  · exact (need_one hn (inRange_need hc hd hb)).2 _ hx hh

theorem wave_sound (hn : n ≤ 195) (hc : Avoids n c)
    (fit : Fits n r) (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Fits n (wave n g r b).1 ∧ Holds n j c true (wave n g r b).1 ∧
    Holds n j c false (wave n g r b).2 := by
  let later := Nat.land (tiles g (low n)) (sweep n g r (Nat.div (Nat.add n 22) 24) b)
  have hnext : Holds n j c false later := fun x hx h =>
    sweep_sound (g:=g) hn hc hr hb _ x hx (band.mp h).2
  refine ⟨?_,redStep_sound hn hc hr hnext,hnext⟩
  intro i hi
  rcases gather_cases (fun d => inRange n g d later) 15 r hi with hl | ⟨d,hd,_,hh⟩
  · exact fit _ hl
  · exact (need_one hn (inRange_need hc hd hnext)).1 _ hh

end Green14Short

/- Point selection for multiple simultaneous colorings. Cardinality and
   ranking are heuristic. The proof below depends only on uniqueness of a
   selected bit in each lane, so it never assumes the ranking is optimal. -/
namespace Green14Short

def minus (v b : Nat) : Nat := Nat.xor v (Nat.land v b)

def smallSum (x y z : Nat) : Nat := Nat.xor (Nat.xor x y) z
def carry (x y z : Nat) : Nat :=
  Nat.lor (Nat.land x y) (Nat.land (Nat.xor x y) z)

def fill15 (d s : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.shiftLeft (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.mul 4 d))) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.shiftLeft (Nat.lor (Nat.lor s (Nat.shiftLeft s d)) (Nat.shiftLeft (Nat.lor s (Nat.shiftLeft s d)) (Nat.mul 2 d))) (Nat.mul 4 d))) (Nat.mul 7 d))

structure Pools where
  two : Nat
  three : Nat
  five : Nat
  twice : Nat
  many3 : Nat
  many5 : Nat

/- Count possible positions in each arithmetic progression by combining
   3 = 1+1+1, 7 = 3+3+1, and 15 = 7+7+1. Red hits are masked out. -/
def addPools (n g r u d : Nat) (old : Pools) : Pools :=
  let d2 := Nat.mul 2 d
  let d3 := Nat.mul 3 d
  let d4 := Nat.mul 4 d
  let d6 := Nat.mul 6 d
  let d7 := Nat.mul 7 d
  let d14 := Nat.mul 14 d
  let x := Nat.shiftRight u d
  let y := Nat.shiftRight u d2
  let a := smallSum u x y
  let b := carry u x y
  let x3 := Nat.shiftRight a d3
  let y3 := Nat.shiftRight u d6
  let mid := carry a x3 y3
  let a7 := smallSum a x3 y3
  let b7 := smallSum b (Nat.shiftRight b d3) mid
  let c7 := carry b (Nat.shiftRight b d3) mid
  let x7 := Nat.shiftRight a7 d7
  let y7 := Nat.shiftRight u d14
  let m := carry a7 x7 y7
  let m' := carry b7 (Nat.shiftRight b7 d7) m
  let v1 := smallSum a7 x7 y7
  let v2 := smallSum b7 (Nat.shiftRight b7 d7) m
  let v4 := smallSum c7 (Nat.shiftRight c7 d7) m'
  let v8 := carry c7 (Nat.shiftRight c7 d7) m'
  let h2 := Nat.lor r (Nat.shiftRight r d)
  let h4 := Nat.lor h2 (Nat.shiftRight h2 d2)
  let h8 := Nat.lor h4 (Nat.shiftRight h4 d4)
  let hit := Nat.lor h8 (Nat.shiftRight h8 d7)
  let small := minus (tiles g (low (Nat.sub n d14))) (Nat.lor hit v8)
  let s3 := minus small v4
  let s2 := minus s3 v1
  let s5 := minus small (Nat.land v4 v2)
  let p := fill15 d s2
  let q := fill15 d s3
  ⟨Nat.lor old.two p, Nat.lor old.three q, Nat.lor old.five (fill15 d s5),
    Nat.lor old.twice (Nat.land old.two p),
    Nat.lor old.many3 (Nat.land old.three q),
    Nat.lor old.many5 (Nat.land old.five (fill15 d s5))⟩

def pools (n g r u : Nat) : Nat → Pools
  | 0 => ⟨0,0,0,0,0,0⟩
  | d+1 => addPools n g r u (Nat.add d 1) (pools n g r u d)

def present (g v : Nat) : Nat :=
  Nat.land (tiles g 1) (Nat.shiftRight (Nat.add (tiles g (low 195)) v) 195)

def prefer (g x fallback : Nat) : Nat :=
  Nat.lor x (minus fallback (spread (present g x)))

def central (g width v : Nat) : Nat :=
  let m := tiles g (Nat.shiftLeft (low (Nat.mul width 2)) (Nat.sub 109 width))
  prefer g (Nat.land v m) v

def candidates (n g r b : Nat) : Nat :=
  let u := minus (tiles g (low n)) (Nat.lor r b)
  let ps := (addPools n g r u 11 (addPools n g r u 10 (addPools n g r u 9 (addPools n g r u 8 (addPools n g r u 7 (addPools n g r u 6 (addPools n g r u 5 (addPools n g r u 4 (addPools n g r u 3 (addPools n g r u 2 (addPools n g r u 1 (⟨0,0,0,0,0,0⟩ : Pools))))))))))))
  let v1 := prefer g (Nat.land u ps.twice) u
  let v2 := prefer g (Nat.land v1 ps.two) v1
  let v3 := prefer g (Nat.land v2 ps.many3) v2
  let v4 := prefer g (Nat.land v3 ps.three) v3
  let v5 := prefer g (Nat.land v4 ps.many5) v4
  let a3 := prefer g (Nat.land v5 ps.five) v5
  central g 4 (central g 12 (central g 24 (central g 40 (central g 60 (central g 80 a3)))))

end Green14Short

namespace Green14Short

theorem bit_minus {a b i} : Bit (minus a b) i ↔ Bit a i ∧ ¬ Bit b i := by
  rw [minus,bxor,band]
  constructor
  · intro h
    by_cases ha : Bit a i
    · exact ⟨ha,fun hb => h.mp ha ⟨ha,hb⟩⟩
    · exact False.elim (ha (h.mpr (fun h' => ha h'.1)))
  · rintro ⟨ha,hb⟩
    exact ⟨fun _ t => hb t.2, fun _ => ha⟩

end Green14Short

/- In one lane the sum of the complement of v and a marker at its
   starting bit sets at most one bit also present in v. Prove uniqueness
   without making any assumption on the unused lanes. -/
namespace Green14Short

def one (mask flags v : Nat) : Nat :=
  Nat.land v (Nat.add (minus mask v) flags)

def pick (n g r b : Nat) : Nat :=
  one (tiles g (low n)) (tiles g 1) (candidates n g r b)

variable {a b i j n g r v x y : Nat}

theorem no_later (hn : n ≤ 195) {mask v : Nat}
    (hxy : x < y) (hy : y < n) (a : Bit (one mask (tiles g 1) v) (207*j+x)) :
    ¬ Bit (one mask (tiles g 1) v) (207*j+y) := by
  intro h
  obtain ⟨vx,ax⟩ := band.mp a
  obtain ⟨vy,ay⟩ := band.mp h
  have off : ¬ Bit (minus mask v) (207*j+x) := fun hc => (bit_minus.mp hc).2 vx
  have on := clear_above (b:=tiles g 1) off ax
  have span (i : Nat) (l : 207*j+x+1 ≤ i) (u : i ≤ 207*j+y) : ¬ Bit (tiles g 1) i := by
    intro hi
    obtain ⟨k,hk⟩ := sparseRoots g i hi
    omega
  exact (bit_minus.mp ((clear_interval (by omega) on span).mp ay)).2 vy

theorem one_color (hn : n ≤ 195) (_hj : j < 2^g) (c : Nat → Bool) :
    Holds n j c true (one (tiles g (low n)) (tiles g 1) v) ∨
      Holds n j c false (one (tiles g (low n)) (tiles g 1) v) := by
  by_cases ha : ∃ x, x < n ∧ Bit (one (tiles g (low n)) (tiles g 1) v) (207*j+x) ∧ c x = true
  · obtain ⟨x,hx,ha,hr⟩ := ha
    left
    intro y hy hb
    by_cases h1 : x < y
    · exact False.elim (no_later hn h1 hy ha hb)
    by_cases h2 : y < x
    · exact False.elim (no_later hn h2 hx hb ha)
    rwa [show y=x by omega]
  · right
    intro y hy hb
    cases h : c y with
    | false => rfl
    | true => exact False.elim (ha ⟨y,hy,hb,h⟩)

end Green14Short

/- A proof-producing parallel solver. Every successful reduction contradicts
   the existence of a real lane, without a completeness or fuel assumption. -/
namespace Green14Short

def height : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n =>
    match Nat.ble n 1 with
    | true => 0
    | false => Nat.add 1 (height k (Nat.shiftRight (Nat.add n 1) 1))

def concatBoards (sz a b : Nat) : Nat :=
  let cut := Nat.mul 207 sz
  Nat.lor (Nat.land a (low cut)) (Nat.shiftLeft b cut)

end Green14Short

namespace Green14Short

variable {n g j r b sz u v : Nat} {c : Nat → Bool} {col : Bool}

theorem holdsOr (hu : Holds n j c col u) (hv : Holds n j c col v) :
    Holds n j c col (Nat.lor u v) :=
  fun x hx h => (bor.mp h).elim (hu x hx) (hv x hx)

theorem holdsLow (hn : n ≤ 195) (hj : j < sz) (hu : Holds n j c col u) :
    Holds n j c col (concatBoards sz u v) := by
  intro x hx h
  rcases bor.mp h with hl | hr
  · exact hu x hx (band.mp hl).1
  · have hge : 207*sz ≤ 207*j+x := (up.mp hr).1
    omega

theorem holdsHigh (hv : Holds n j c col v) :
    Holds n (sz+j) c col (concatBoards sz u v) := by
  intro x hx h
  rcases bor.mp h with hl | hr
  · have hlt : 207*(sz+j)+x < 207*sz := blow.mp (band.mp hl).2
    omega
  · have hh : Bit v (207*(sz+j)+x-207*sz) := (up.mp hr).2
    rw [show 207*(sz+j)+x-207*sz=207*j+x by omega] at hh
    exact hv x hx hh

theorem boundOf (h : Nat.ble sz (Nat.shiftLeft 1 g) = true) : sz ≤ 2^g := by
  have he : Nat.shiftLeft 1 g = 2^g := by
    change 1 <<< g = _
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  rw [he] at h
  exact Nat.le_of_ble_eq_true h

end Green14Short


namespace Green14Short
variable {n : Nat} {c : Nat → Bool}
def appendBatch (u v : Batch) : Batch :=
  ⟨Nat.add u.size v.size, concatBoards u.size u.red v.red, concatBoards u.size u.blue v.blue⟩

def HasLane (n : Nat) (c : Nat → Bool) (s : Batch) : Prop :=
  Witness n c s.size s.red s.blue

theorem append_sound (hn : n ≤ 195) {u v : Batch} (h : HasLane n c u ∨ HasLane n c v) :
    HasLane n c (appendBatch u v) := by
  rcases h with ⟨l,hl,hr,hb⟩ | ⟨l,hl,hr,hb⟩
  · exact ⟨l, show l < u.size + v.size by omega, holdsLow hn hl hr, holdsLow hn hl hb⟩
  · exact ⟨u.size+l, show u.size+l < u.size+v.size by omega, holdsHigh hr, holdsHigh hb⟩

end Green14Short

namespace Green14Short
open Green14KernelCertificate Green14KernelCertificate.HitSearch

def Local (n k e : Nat) (c : Nat → Bool) : Prop :=
  k = 0 ∨ Rows n k e c

def streak : Nat → Nat → Nat
  | 0,b => b
  | k+1,b => Nat.land b (Nat.shiftRight (streak k b) 1)

def insist : Nat → Nat → Nat → Nat
  | 0,_,s => s
  | k+1,b,s =>
    Nat.lor (Nat.land s (Nat.shiftRight (streak k b) 1))
      (insist k b (Nat.shiftLeft (Nat.land s b) 1))

def rowStarts (n g k e : Nat) : Nat :=
  Nat.shiftLeft (tiles g (low (Nat.sub n (Nat.add k (Nat.mul 2 e))))) e

def pushRows (n g e : Nat) : Nat → Nat → Nat → Nat
  | 0,r,_ => r
  | k+1,r,b => Nat.lor r (insist k b (rowStarts n g k e))

variable {c : Nat → Bool} {n g j k r b e sz : Nat}

theorem streak_sound (hb : Holds n j c false b) (t : Nat) :
    Run n j c 1 (t+1) (streak t b) := by
  induction t with
  | zero => exact run1 hb
  | succ t ih =>
    have h := runJoin (run1 hb) ih
    rw [Nat.add_comm 1 (t+1)] at h
    exact h

theorem insist_sound (hb : Holds n j c false b) (t : Nat) {s : Nat}
    (need : Need n j c 1 (t+1) s) : Need n j c 1 1 (insist t b s) := by
  induction t generalizing s with
  | zero => exact need
  | succ t ih =>
    rw [insist]
    rw [Nat.add_comm (t+1) 1] at need
    exact needOr (needLeft need (streak_sound hb t)) (ih (needRight need (run1 hb)))

theorem starts_sound (h : Rows n (k+1) e c) :
    Need n j c 1 (k+1) (rowStarts n g k e) := by
  intro i hi
  obtain ⟨he,hbit⟩ := up.mp hi
  obtain ⟨l,x,idx,hx⟩ := belongs hbit
  change x < n - (k+2*e) at hx
  refine ⟨l,x+e,by omega,by omega,?_⟩
  intro _
  obtain ⟨t,ht,hc⟩ := h (x+e) (by omega) (by omega)
  exact ⟨t,ht,by simpa using hc⟩

theorem push_sound (hn : n ≤ 195) (localRows : Local n k e c)
    (hr : Holds n j c true r) (hb : Holds n j c false b) :
    Holds n j c true (pushRows n g e k r b) := by
  cases k with
  | zero => exact hr
  | succ k =>
    have h := localRows.resolve_left (Nat.succ_ne_zero k)
    exact holdsOr hr (need_one hn (insist_sound hb k (starts_sound h))).2

def expand (n g sz k e r b : Nat) : Batch :=
  ⟨Nat.mul 2 sz, concatBoards sz (Nat.lor r (pick n g r b)) (pushRows n g e k (redStep n g r (Nat.lor b (pick n g r b))) (Nat.lor b (pick n g r b))), concatBoards sz b (Nat.lor b (pick n g r b))⟩

theorem expand_sound (hn : n ≤ 195) (hc : Avoids n c) (he : Local n k e c)
    (hs : sz ≤ 2^g) (hw : Witness n c sz r b) :
    let v := expand n g sz k e r b
    Witness n c v.size v.red v.blue := by
  obtain ⟨l,hl,hr,hb⟩ := hw
  have hp : Holds n l c true (pick n g r b) ∨ Holds n l c false (pick n g r b) :=
    one_color hn (Nat.lt_of_lt_of_le hl hs) c
  rcases hp with h | h
  · exact ⟨l,show l < 2*sz by omega,holdsLow hn hl (holdsOr hr h),holdsLow hn hl hb⟩
  · have hb' := holdsOr hb h
    exact ⟨sz+l,show sz+l < 2*sz by omega,
      holdsHigh (push_sound hn he (redStep_sound hn hc hr hb') hb'),holdsHigh hb'⟩

end Green14Short

/- Split each batch into two disjoint queues. The first queue needs another
   propagation. Only the second queue makes a decision. Steering is arbitrary,
   so using a poor queue assignment only affects speed and termination. -/
namespace Green14Short
open Green14KernelCertificate.HitSearch

/- The compactor drops a lane if the two masks share a bit. A skip bit
   selects that lane for the *other* queue and touches no other lane.
   Every feasible lane is retained without a skip bit in one of the queues. -/
def filterBatch (n g sz r b skip : Nat) : Option Batch :=
  compact n g sz (Nat.lor r skip) (Nat.lor b skip)

def separateQueues (n g sz r b flags : Nat) : Option (Batch × Batch) :=
  let tag := Nat.land (tiles g 1) flags
  let other := Nat.xor (tiles g 1) tag
  match filterBatch n g sz r b other with
  | none => none
  | some carry =>
    match filterBatch n g sz r b tag with
    | none => none
    | some ready => some (carry,ready)

/- If no lane requests extra propagation, retain just the ordinary
   colour-split queue. The fallback is the two-way compaction proof. -/
def queues (n g sz r b flags : Nat) : Option (Batch × Batch) :=
  match Nat.beq flags 0 with
  | false => separateQueues n g sz r b flags
  | true =>
    match compact n g sz r b with
    | none => none
    | some z => some (⟨0,0,0⟩,z)

def drain (n k e : Nat) : Nat → Batch → Bool
  | 0, s => Nat.beq s.size 0
  | d+1, s =>
    let g := height 14 s.size
    match Nat.ble s.size (Nat.shiftLeft 1 g) with
    | false => false
    | true =>
      let r := Nat.land s.red (tiles g (low n))
      let a := wave n g r s.blue
      let next := pushRows n g e k a.1 a.2
      let flags := present g (Nat.xor r next)
      match queues n g s.size next a.2 flags with
      | none => false
      | some (carry,ready) =>
        match Nat.beq ready.size 0 with
        | true =>
          match Nat.beq carry.size 0 with
          | true => true
          | false => drain n k e d carry
        | false =>
          let h := height 14 ready.size
          match Nat.ble ready.size (Nat.shiftLeft 1 h) with
          | false => false
          | true =>
            let children := expand n h ready.size k e ready.red ready.blue
            drain n k e d (appendBatch carry children)

variable {n g sz r b skip j : Nat} {col : Bool} {c : Nat → Bool} {u v : Batch}

theorem noMark (hn : n ≤ 195) (hs : Sparse skip) (h : ¬ Bit skip (207*j)) :
    Holds n j c col skip := by
  intro x hx hb
  obtain ⟨i,hi⟩ := hs _ hb
  rw [show x=0 by omega,Nat.add_zero] at hb
  exact False.elim (h hb)

theorem filter_sound (hn : n ≤ 195) (hs : sz ≤ 2^g) (hj : j < sz)
    (hr : Holds n j c true r) (hb : Holds n j c false b)
    (sp : Sparse skip) (absent : ¬ Bit skip (207*j))
    (f : filterBatch n g sz r b skip = some u) : HasLane n c u :=
  compact_sound hn hs ⟨j,hj,holdsOr hr (noMark hn sp absent),holdsOr hb (noMark hn sp absent)⟩ f

theorem separateQueues_sound (hn : n ≤ 195) (hs : sz ≤ 2^g) {flags}
    (hw : Witness n c sz r b) (h : separateQueues n g sz r b flags = some (u,v)) :
    HasLane n c u ∨ HasLane n c v := by
  obtain ⟨l,hl,hr,hb⟩ := hw
  let tag := Nat.land (tiles g 1) flags
  have sp : Sparse tag := sparseLand (sparseRoots g)
  unfold separateQueues at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i left hleft
    split at h
    · contradiction
    · rename_i right hright
      cases h
      by_cases ht : Bit tag (207*l)
      · have absent : ¬ Bit (Nat.xor (tiles g 1) tag) (207*l) :=
          fun hv => (bxor.mp hv).mp (root_bit (Nat.lt_of_lt_of_le hl hs)) ht
        exact Or.inl (filter_sound hn hs hl hr hb (sparseXor (sparseRoots g) sp) absent hleft)
      · exact Or.inr (filter_sound hn hs hl hr hb sp ht hright)

theorem queues_sound (hn : n ≤ 195) (hs : sz ≤ 2^g) {flags}
    (hw : Witness n c sz r b) (h : queues n g sz r b flags = some (u,v)) :
    HasLane n c u ∨ HasLane n c v := by
  unfold queues at h
  split at h
  · exact separateQueues_sound hn hs hw h
  · split at h
    · contradiction
    · rename_i z hz
      cases h
      exact Or.inr (compact_sound hn hs hw hz)

theorem laneNonempty (hu : HasLane n c u) : u.size ≠ 0 := by
  obtain ⟨l,hl,_⟩ := hu
  omega

theorem drain_sound {k e : Nat} (hn : n ≤ 195) (hc : Avoids n c) (he : Local n k e c)
    {depth : Nat} {s : Batch}
    (hu : HasLane n c s) (h : drain n k e depth s = true) : False := by
  induction depth generalizing s with
  | zero =>
    rw [drain] at h
    exact laneNonempty hu (Nat.eq_of_beq_eq_true h)
  | succ d ih =>
    rw [drain] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i hs0
      let g := height 14 s.size
      have hs : s.size ≤ 2^g := boundOf hs0
      obtain ⟨l,hl,hr,hb⟩ := hu
      have hf : Fits n (Nat.land s.red (tiles g (low n))) :=
        fun _ hi => belongs (band.mp hi).2
      have hr' : Holds n l c true (Nat.land s.red (tiles g (low n))) :=
        fun _ hx hi => hr _ hx (band.mp hi).1
      have ha := wave_sound (g:=g) hn hc hf hr' hb
      split at h
      · contradiction
      · rename_i x y hq
        have hp := queues_sound hn hs ⟨l,hl,push_sound hn he ha.2.1 ha.2.2,ha.2.2⟩ hq
        split at h
        · rename_i hy
          have hi := hp.resolve_right (fun h' => laneNonempty h' (Nat.eq_of_beq_eq_true hy))
          split at h
          · rename_i hx
            exact laneNonempty hi (Nat.eq_of_beq_eq_true hx)
          · exact ih hi h
        · split at h
          · contradiction
          · rename_i hle
            apply ih _ h
            apply append_sound hn
            exact hp.imp id (fun hw => expand_sound hn hc he (boundOf hle) hw)

end Green14Short

/- The short windows can be checked with smaller integers. Repack only
   at the start of a batch. Every bit read in such a window is copied
   from the corresponding position in the original lane. -/
namespace Green14KernelCertificate.HitSearch
open Green14Lanes

def squeeze : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, r =>
    Nat.lor (Nat.land r (low 195))
      (Nat.shiftLeft (squeeze k (Nat.shiftRight r 230)) 207)

theorem squeeze_bit {j x k r : Nat} (hj : j < k) (hx : x < 195)
    (h : Bit (squeeze k r) (207*j+x)) : Bit r (230*j+x) := by
  induction k generalizing j r with
  | zero => omega
  | succ k ih =>
    rw [squeeze,bor,band,up] at h
    rcases h with ⟨h,m⟩ | ⟨le,h⟩
    · have := blow.mp m
      have eq : j = 0 := by omega
      subst j
      exact h
    · cases j with
      | zero => omega
      | succ j =>
        rw [show 207*(j+1)+x-207=207*j+x by omega] at h
        have bit := down.mp (ih (j:=j) (by omega) h)
        rw [show 230*(j+1)+x=230*j+x+230 by omega]
        exact bit

def squeezeBatch (s : Batch) : Green14Short.Batch :=
  ⟨s.size, squeeze s.size s.red, squeeze s.size s.blue⟩

def checkBatch (n k e : Nat) (s : Batch) : Bool :=
  match Nat.ble n 195 with
  | true => Green14Short.drain n k e 80 (squeezeBatch s)
  | false => drain n k e 80 s

theorem checkBatch_sound {n k e : Nat} {c : Nat → Bool} {s : Batch}
    (hn : n ≤ 218) (hc : Avoids n c) (he : Local n k e c)
    (hu : HasLane n c s) (h : checkBatch n k e s = true) : False := by
  rw [checkBatch] at h
  split at h
  · rename_i good
    have bound := Nat.le_of_ble_eq_true good
    apply Green14Short.drain_sound (s:=squeezeBatch s) bound hc he _ h
    obtain ⟨j,hj,hr,hb⟩ := hu
    exact ⟨j,hj,fun x hx b => hr x hx (squeeze_bit hj (by omega) b),
      fun x hx b => hb x hx (squeeze_bit hj (by omega) b)⟩
  · exact drain_sound hn hc he hu h

end Green14KernelCertificate.HitSearch


namespace Green14KernelCertificate.HitSearch
open Green14Lanes

abbrev Parcel := Nat × Batch

def Excludes (k e : Nat) (x : Parcel) : Prop :=
  x.1 ≤ 218 → ∀ c, Avoids x.1 c → Local x.1 k e c → HasLane x.1 c x.2 → False

def EmptyAll (k e : Nat) : List Parcel → Prop
  | [] => True
  | x::xs => Excludes k e x ∧ EmptyAll k e xs

def bring (x : Parcel) : List Parcel → List Parcel
  | [] => [x]
  | y::ys =>
    match Nat.beq x.1 y.1 with
    | true => (x.1,appendBatch x.2 y.2)::ys
    | false => y::bring x ys

def blend : List Parcel → List Parcel → List Parcel
  | [],ys => ys
  | x::xs,ys => bring x (blend xs ys)

variable {n k e d m : Nat} {u : Clues} {xs ys : List Parcel}

theorem bring_sound {x : Parcel} (h : EmptyAll k e (bring x ys)) :
    Excludes k e x ∧ EmptyAll k e ys := by
  induction ys with
  | nil => exact h
  | cons y ys ih =>
    obtain ⟨n,a⟩ := x
    obtain ⟨p,b⟩ := y
    rw [bring] at h
    split at h
    · rename_i eq
      have eq' : n = p := Nat.eq_of_beq_eq_true eq
      subst p
      rw [EmptyAll] at h ⊢
      refine ⟨?_,?_,h.2⟩
      · intro hn c hc loc hw
        exact h.1 hn c hc loc (append_sound hn (Or.inl hw))
      · intro hn c hc loc hw
        exact h.1 hn c hc loc (append_sound hn (Or.inr hw))
    · rw [EmptyAll] at h ⊢
      obtain ⟨hx,ht⟩ := ih h.2
      exact ⟨hx,h.1,ht⟩

theorem blend_sound (h : EmptyAll k e (blend xs ys)) :
    EmptyAll k e xs ∧ EmptyAll k e ys := by
  induction xs with
  | nil => exact ⟨True.intro,h⟩
  | cons x xs ih =>
    rw [blend] at h
    obtain ⟨hx,hs⟩ := bring_sound h
    obtain ⟨ht,hy⟩ := ih hs
    exact ⟨⟨hx,ht⟩,hy⟩

def front (m : Nat) (s : Batch) : Batch :=
  let mask := low (Nat.mul 230 m)
  ⟨m,Nat.land s.red mask,Nat.land s.blue mask⟩

def back (m : Nat) (s : Batch) : Batch :=
  let byBits := Nat.mul 230 m
  ⟨Nat.sub s.size m,Nat.shiftRight s.red byBits,Nat.shiftRight s.blue byBits⟩

theorem separate {c : Nat → Bool} {s : Batch} (m : Nat) (h : HasLane n c s) :
    HasLane n c (front m s) ∨ HasLane n c (back m s) := by
  obtain ⟨j,hj,hr,hb⟩ := h
  by_cases h : j < m
  · left
    exact ⟨j,h,fun x hx hv => hr x hx (band.mp hv).1,fun x hx hv => hb x hx (band.mp hv).1⟩
  · right
    refine ⟨j-m,show j-m < s.size-m by omega,?_,?_⟩
    · intro x hx hv
      have q : Bit s.red (230*(j-m)+x+230*m) := down.mp hv
      rw [show 230*(j-m)+x+230*m=230*j+x by omega] at q
      exact hr _ hx q
    · intro x hx hv
      have q : Bit s.blue (230*(j-m)+x+230*m) := down.mp hv
      rw [show 230*(j-m)+x+230*m=230*j+x by omega] at q
      exact hb _ hx q

def partTest (k e m : Nat) : List Parcel → Bool
  | [] => false
  | (n,s)::_ =>
    match Nat.beq m 0 with
    | true => checkBatch n k e s
    | false => checkBatch n k e (front m s)

def later (m : Nat) : List Parcel → List Parcel
  | [] => []
  | (n,s)::xs =>
    match Nat.beq m 0 with
    | true => xs
    | false => (n,back m s)::xs

def allGone : List Parcel → Bool
  | [] => true
  | _::_ => false

def Schedule (k e : Nat) : Nat → Nat → List Parcel → Prop
  | 0,_,xs => allGone xs = true
  | d+1,bits,xs => partTest k e (Nat.land bits 255) xs = true ∧
    Schedule k e d (Nat.shiftRight bits 8) (later (Nat.land bits 255) xs)

theorem part_sound (h : partTest k e m xs = true)
    (tail : EmptyAll k e (later m xs)) : EmptyAll k e xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨n,s⟩ := x
    rw [partTest] at h
    rw [later] at tail
    rw [EmptyAll]
    cases eq : Nat.beq m 0 with
    | true =>
      rw [eq] at h tail
      exact ⟨fun hn c hc loc hw => checkBatch_sound (s:=s) hn hc loc hw h,tail⟩
    | false =>
      rw [eq] at h tail
      change EmptyAll k e ((n,back m s)::xs) at tail
      rw [EmptyAll] at tail
      refine ⟨?_,tail.2⟩
      intro hn c hc loc hw
      rcases separate m hw with a | b
      · exact checkBatch_sound (s:=front m s) hn hc loc a h
      · exact tail.1 hn c hc loc b

theorem schedule_sound {bits : Nat} (h : Schedule k e d bits xs) : EmptyAll k e xs := by
  induction d generalizing bits xs with
  | zero =>
    rw [Schedule] at h
    cases xs with
    | nil => exact True.intro
    | cons => contradiction
  | succ d ih =>
    rw [Schedule] at h
    exact part_sound h.1 (ih h.2)

def together (n : Nat) (t : Cut) (u : Clues) : List Parcel :=
  let a := encodeUnits u
  [(n,t.boards a.1 a.2)]

theorem together_sound {t : Cut} (src : Available k e) (le : n ≤ 218)
    (h : EmptyAll k e (together n t u)) : Family n u := by
  apply withRows src
  intro c fit loc
  obtain ⟨hr,hb⟩ := encodeUnits_sound fit
  apply Classical.byContradiction
  intro bad
  unfold together at h
  dsimp only at h
  rw [EmptyAll] at h
  exact h.1 le c (avoidsOfBad bad) loc (t.boards_sound le hr hb)

def Outline.collect : Outline → Nat → Cut → Clues → List Parcel
  | .bulk,n,t,u => together n t u
  | .pair _ _ _,n,.leaf,u => together n .leaf u
  | .pair false l r,n,.split p yes no,u =>
    if p < n then blend (l.collect n yes ((p,true)::u)) (r.collect n no ((p,false)::u))
    else together n (.split p yes no) u
  | .pair true l r,n,.split p yes no,u =>
    if n < 218 then blend (l.collect (218-midSpan n) yes u)
      (r.collect (n+(midSpan n+1)) no (offsetUnits (midSpan n+1) u))
    else together n (.split p yes no) u

theorem collect_sound {o : Outline} {t : Cut} (src : Available k e) (le : n ≤ 218)
    (h : EmptyAll k e (o.collect n t u)) : Family n u := by
  induction o generalizing n t u with
  | bulk => exact together_sound (t:=t) src le h
  | pair mode l r ihl ihr =>
    cases t with
    | leaf => exact together_sound (t:=.leaf) src le h
    | split p yes no =>
      cases mode with
      | false =>
        rw [Outline.collect] at h
        split at h
        · rename_i hp
          obtain ⟨a,b⟩ := blend_sound h
          exact branchFamily hp (ihl le a) (ihr le b)
        · exact together_sound (t:=.split p yes no) src le h
      | true =>
        rw [Outline.collect] at h
        split at h
        · rename_i small
          obtain ⟨a,b⟩ := blend_sound h
          exact splitSpan small (ihl (Nat.sub_le _ _) a) (ihr (by unfold midSpan; omega) b)
        · exact together_sound (t:=.split p yes no) src le h

theorem complete {n k e : Nat} {u : Clues} (src : Available k e)
    (bound : n ≤ 218) (bits count sizes : Nat) (cut : Cut)
    (h : Schedule k e count sizes ((Outline.decode 240 bits).1.collect n cut u)) :
    Family n u := collect_sound src bound (schedule_sound h)

end Green14KernelCertificate.HitSearch


namespace Green14KernelCertificate


private abbrev rd (i : Nat) : Nat × Bool := (i,true)
private abbrev bl (i : Nat) : Nat × Bool := (i,false)

namespace PackGap8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 195 [rd 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x180e0d0c0c150d070c (Cut.rapid 240 0x1fa528874ebd410a7d3d51507d5cbf442c354a2124cc353ae11150fafd4252a2a515116fd5285b4eba42e875c14f1404da4e90922c6f4852b0de5cc5dfa3ec8b264428914ac261a34c4299484bc4793eb543d43ca6c17cfab931909829324262e4392306386c9c8cc5dd6ed07d6a9c61bd023d53a2048ca75be1c6912761e8a81bd52810fa9d75b744087cbd437b74ee44865212795c9073d48a85f84c3440b74fa0ce810a67f21542cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 195 [rd 89,bl 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xf13121209 (Cut.rapid 240 0x4244e87d215266797c14a70a2d9e275be6710a1846d214a9418469b4851e5261faa51aa56b847ebd5166f0891fa8d529463d4b911ae14e83297cdf1730f4988ab742f9096fbb5227710a122ed698e925e235feed8a856b542b522ed848ff7e899255e287).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 195 [rd 69,bl 89,bl 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x150e0a1511120d (Cut.rapid 240 0x76837b56629b21a8c90f98a4e3bc86ced277690d6a8fd21f0d4c43bc9dd2a521a275d20fe7d0a295295da6ac24439da4ad0d6abfc399c64653a1fdda4848ba1a1fd530f6a8fd27e1f66aa92470d3e5d20fab578bd4285fa6a89d0fe7d7a8f95687190590c3d156e85110a4e97c6d374cf21e2862a7e87d84a961ae10712b50e24cee45c1b54238c34de2050d13649be4fecd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 195 [rd 84,bl 69,bl 89,bl 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1316 (Cut.rapid 240 0xa33ebd50d0fa5a93a20d4a1f5eae90fa7ea1a0fe7d7ab843f5123b9464d87709a7e8da1b61a6f4186d3f45aa130d3fb54379460e26f498fb4189b1366b9eab51f4fedd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 195 [rd 74,bl 84,bl 69,bl 89,bl 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xd161305 (Cut.rapid 240 0x3e8ce9319e19d6e830e35a9094186d499dc76a2a788ff7e8d53b4dd8b8f50e37fbb4dd909091e284c7c849d2ff1325ab3e1a3f43f5feed2d5f2871da3b5223fd6a1f2b97e8ed78a127f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 195 [bl 74,bl 84,bl 69,bl 89,bl 79,rd 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x34a4929 12 0xc0d10101010140c150d (Cut.rapid 240 0x24c519366f1fc24e132f1270f1094d8b54eb3c788fa929f62856a1fc877689b33e121facd06f4db74438deed8ba04488911e438a152621491418cd00285112b5438cd0ea42ae4fe0a537a0c5b8de9319a5c9fc748a5389125c8f156a1cda16aa316a9319a9b4086686d7688d5aa6c6686f488b543a8ca50b95299a5aa4ceef91a62247d318449bcda1bd022d4768fad33b87d1e28111a671dd463b43686d3789b274eecd4183699c428fa2c90217c6736adc3fcda6f109768b90f27d6696a77498f13d48489340b3436bb4feef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 195 [rd 79,rd 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x10161b11151a10 (Cut.rapid 240 0x21d270e33ee3e93adc9390d3e9a21e27d858919f491a2e063f5f6cf09b96f33494de15c85c9c449eab71227a8937095e777d881275a22dd170f22676887cd47eb4521829f21dc275a6871fa4ec9e16df067408926c8e366881368809f2cd1c6f51ea7da1aeb3c85799440a947e9f5521da37a3d0d1fad51f2e34886fa2a44e06ed1c2fb1c2fd0713cbd43ca32eb4ec5c4e8e259cb22746a916511226511679358d18f88b1d6ed868f12a4510da489e254994793e90d1fae33c4cd509f707).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 195 [rd 103,bl 79,rd 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x101516131517 (Cut.rapid 240 0xf13e51310f7c9fa1f5e30b12145dfa789f213b0f45deadf0957a8917cc1c2ccfe2449d41890a1a952cd0e2a4b347886a951d12a4ebd4e145bec4fd5221d667c88786887a6da21f290a1aaf13af521aa545bcc7c83c93a9b6883dc4c7316a834a9662843ca6c7996aa54588dbe52222c3b9029b1228f1bd52f71ea23c25a75c225454a3dae1027f1163b9028f1bd2220c8b5283e92af12755e294688495aa548b2750f03).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 195 [rd 91,bl 103,bl 79,rd 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x130b100a (Cut.rapid 240 0x1e69b24c799f687a74798f73f62e8120e295f67b8fb23e2e2bc9b86a2c44887a94ee26cda11eb54089b102a545be4499424db443d488c5d3a21af33e56a2bdfa2bc579aef978a547d8a58588b7c8f53ae0a0faaf798af8b8891f5c2a9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 195 [rd 87,bl 91,bl 103,bl 79,rd 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x91916 (Cut.rapid 240 0x769f23465e7b1a27ca763b4f991a1c7c89d2a4f61da954388b116a10ca86a6c9120aa90fd48b54df1721e1f46d818fb7c8770f67d5492a21f213e487c0d0d458a92545090f86a2c6aa1a7705d54a3e2ef3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 195 [bl 87,bl 91,bl 103,bl 79,rd 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x1a524949 9 0xc191010111615 (Cut.rapid 240 0xf98b8a58585aa9400a6c7d8fe5e42c7d8a57c9672f2fa3e16af9378871da82a4c438fd49c5c5489b136cd2b8a9789192a63af31ea2a5230b47bdc2ccd1485264388f21e2e484b345dda4c445ceea53d4988b58e8b57aa1df20ee910dea51e28785b7c478953e52f3d87bacc21b2376a5497be50e1f670aa50d1be8790f7dbe52612a7f0ee7b1be252f93fa4c122817c9661f29b549bc869f21fe06870ee8f8587721c2053620522102f9549bc24cf94a86f54a3e2ed7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 195 [rd 103,rd 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1213 (Cut.rapid 240 0xf509d7ab7c4489d41873478fd43bac2550d758a123de64250d77845a1a957ab641524eb45d679b544e8a9809123e9424a87d86886a55eaf1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 195 [rd 91,bl 103,rd 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x15191b (Cut.rapid 240 0xeb0a96b9c6f10ef22e027aa1a5092aed21a508772a47f8a53ea2dead920654852bb4e33ae1ad501f5ff3f5487b13a770f64494a7fa2c3f9b6060f675a543d94a8b2067708b7f9b61a294eb106ff778f510eff7cba47a8e90faef498735092a206798897fba4ef112224797cb8d36d1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 195 [bl 91,bl 103,rd 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xb0f101b111115 (Cut.rapid 240 0x3a444a043ad363a53ad11a274a54749b2459023a52a3d4e326e938938b90eeb68a3c758eb688ff748334f67cb8c4488b2a4f67cba454bad1ef707d499e61d2933b8f9102f31e63e5d22250769bfcfeef0f63bc295ee838a53d4eef9498a58586707f74aa42ba54d17f89b1fed9102ed8b8f923a34c9d7fb450edf0953d90d4384088f4abb62e3a4f508937bbe161de8108323cae26cdea907a9fcf63c4e943a55fed7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 195 [rd 74,rd 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x140f0c0a (Cut.rapid 240 0x7eb7cd733c1d6ef2de0a8585bc35e62cdfe4150d284959de8367ba43d616798f57f90d67b645b8af3fccf2dd062bc919d6b72d8ff69b548c9be838877b8ff5b87f10eff2ddaeed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 195 [bl 74,rd 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x1012171d1015190b (Cut.rapid 240 0xcf10e67b84598ff4fbb41df25709721deb97e85cbe443acdda2a45988b2cdfee17aa349285bc2e2a2ce0a7a90b33c45c15722845bc3422cba4cbd5c24346facc7fa0e9f76a748c88b2ccef27d723be0209f83c1542111264fb051d43dd0e3853e5b9961a3bc4f9de7b13f0713e891feb3928ff42deacd033b84709ddde42c7ca4dbe24dae3dcff20a455057cb7d0e40c92be47588370bbd6ead0fa27489204439b467a2e060facf07d1e5260db194cb5d6623c4796e578836bba4f511e6ba25520dae921e839947fa0e891f53ed5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 195 [rd 118,rd 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0xc92525 9 0x60c141410110d (Cut.rapid 240 0x2043e93ad1232b3232465f29512af71223fbbc26cde3f8ee43b7c77885434817c891598869fe7f4ab5c20c3dc5dde22ea126d021f49d689170da7c8f6913b86321a7ca1d2aaf10620d42434ee68916285f22bc7f3fd2ab70778687d21b275b9be0053719c7720b277784e8fa3892a509ec3e88150a9443ace2e26c42b848cbcd0512a990fa1ed2a59a1dfe9f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 195 [bl 118,rd 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1a1c181d1315 (Cut.rapid 240 0x1052167fbf47f9f282b8c82bbc7f9f2294f97789510ea52b5e6d91260876f9352055e6b8e35bc152a1e7150fa36c14fd1af0d5290b10ef3045c0d6f054eba47f8f33fc13e7d7fc145793f0d5285b88727dff0d09f22cd17fc547fc153a036bfd16b75689d0ee2750edf2bc9f1fe4eaddfae10458ff498894c93ab70eeaf0a17fa7dc221c9f71844a7c8a912930933f93eff0c626c894f9073f84fa04933bbcc499174fbe5decd1fa7f8952bc7fadc80a7dc621cb7748951024aabc26f0d7fa1e464898ba7de625486a1deed5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 195 [rd 102,rd 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1714 (Cut.rapid 240 0x1464196649bfcf30933fcf377a3c839de6c9c61fed145dc2af03fbb5660fe3dc2c41966ff77b5c7f8b340cf314a59bfdc23fd17719d61fae33ae0e9f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 195 [rd 118,bl 102,rd 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x1b160e (Cut.rapid 240 0xb912622c45a14de3bc85254fedf12a215de6f895215ee8f06d3e481a943992c6f1de7b7f8f7859e634431b662eaf049c55de215f21ec4199c6f10a7f5987f9fd2ad722a4a8811fe40b64795290742a7c6c8f2364da4e90a3f49d4252ab7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 195 [bl 118,bl 102,rd 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x1213142011 (Cut.rapid 240 0xfd1f27eb7c1f244bfdfae31faeb22a8688b42467a154a1fea515e294b37fa55fa23caf35ccf2dd3ae91fe09f428df22cdb155295a16645c145bc353a16645b7c45d161b5a2af27c4f9a2b77eb842bd026891615e6d1c67d15f0d4a88b1166d16e7d1168d1de4f5f27989f22dff151de7cc754a3e5251df151ff0d5687f23c2054a9f2bc77addfad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 195 [rd 118,rd 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0xd11 (Cut.rapid 240 0x1164a91eff20eaf22ad71662e5f2df0b23c8952cd325c9b30516e3f8775791efb16e455de254455f35550cd72cdbe4346fa555e3651f19).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 195 [bl 118,rd 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0xd2a5 10 0x190b09080f0e1215 (Cut.rapid 240 0xdf054c14479fefd7187fc144ebd5be0557f9f613acf91bf4f575b447f859bd5ae204b320aef11ef9345d611f0571b347e84a916cf7a8f93f50d07722d9ef5878fd3d6323f47fbd5f61fed12e447bd60ad90ee3ed17578f51a27dbf44e89d5287749c15be3ec7a8547aa1e7d974569bc819de86a959e1662cc39aa51e1bd5f1709d1fda2369522bd1623d665711622e322a48b8299c005163f566877f84ebd44ec147f93a2a5ea82c55aee1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 195 [rd 60,rd 125,bl 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x170e (Cut.rapid 240 0x27452b642130d52b843fdb2275c2f51261f2ef6b87cbbdb223dd623dc2cd11e7b8eb2a59e6b8a95b8b73ad3ed503ba755e1fdde344eb3e51e5b93eed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 195 [bl 60,rd 125,bl 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xe0b1316101513 (Cut.rapid 240 0x275d677b442a4851f5ea126204eea9528b721d3ae914a06d81a1d3ae10875287f21d5ad910e33cf7478a95b8a94fb542be2a23caf6cbb44387f49877a745987f40a4d1ecd0a922c8ba7cb31f5ea0b78a90b7eba4488858690d2e5fae13654a214a576854b3cb735cf76a8931c2913655a1d6b7102d714649bbd9a6f0af35cde1c28f12a3693ad7498749c2af0e270bfd0e1b23adfa951c2a51d67485735c871ddc29d678e13a448bb56e83).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 195 [rd 65,bl 125,bl 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x120c0b0b15110f1a (Cut.rapid 240 0xda4254a42d3ae90f58589567845ab5fed90ef3fd3ae10ff718cf75b542644cb45fe24ddecd043a54b37f8b777842b44e913ad77bbb477866b5df27f88bb5daa06d5293ad77084a8f9528a96aba452b856e09925484a75a2eb0fd4eba445b859f0f03a4faa9479ee45c4e9ec549bc87579032ccf92544abb5ae3d4e312ae93b56e384426167fba44092aeb1d674a759e2129d1095293ae90fd1f52a56b4452bb44eb35df05).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 195 [bl 65,bl 125,bl 70,bl 80,bl 105,bl 120,bl 90,bl 110,bl 115,rd 88,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x180e0f0c0c0e2315 (Cut.rapid 240 0x548a93f4ea13ed93e8e33dcdad5116498a944a941dcef748d73acf76a92d1d66c9ef0d1de549f5ea224e9126d12e5fa76a143450aad1d65b8eb7f9ae3adee23ddecd05689f3ebadaa3d486a949d70877ab5a2295b2384e33ac224b6368933f9d6ef6690d1de4f9f4b93446fab5da3643ea0a1f4778690d4eb844e87d7089f19e7f9f49d68bd43291240da227dc645c8bc3423cae83b45d67b9091c31911f0d79848abc8f07d2ba0e3ba7c86b5dead51e627dd61ddc61129f1ddc20eee135df27788f68b361e79).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 195 [rd 102,rd 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0xf0e (Cut.rapid 240 0x1c41d52e20c6f36bbce512e43a0448845509128b0f948909408f2449dc46ce3146ff449429f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 195 [rd 114,bl 102,rd 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xf1312 (Cut.rapid 240 0x28421ca35688d10ead8c8fd80a040fa7922602226329d1217ac6c8c8812861228d5222c7795c389b475a0cf24843ea1c3ea8d330d23e4043cc8616869013ee322671f27e0ab9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 195 [bl 114,bl 102,rd 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x6a4a9 12 0x15110d0f0d040e0c0d10 (Cut.rapid 240 0x10f13e779f23e672850e986a442ce0a37c3bbac4cc3e1a9d08b21ee91e475a8e1a236df112274ef0f22eeb82aa41174733e1e10a892760a6e91b14ed30f2df86c844e88113f212a4b33e5ba3ac7924ee91d6874844d8913bcbca386c2487887147174088fa04879ddf22249d59921225161c6870ee44a8d3e0018dba48fc143ba3633a8d52fd08d508a32443e9326d778913e4ee2844ea251613a411426d13b334f8731424cc3451922ff1329d59883133749dc45a244f9f55315).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 195 [rd 110,rd 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0xc95249 4 0xf12 (Cut.rapid 240 0x13acf393adc40d4f1f33c3f5f63f4cd79881819092130d75848c25c7170f2408a9948771c61a45dc61dd3b0f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 195 [bl 110,rd 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xc07110d0f110e080c1610 (Cut.rapid 240 0xff12544b345c8fa15dea8699a29d1b0f0e97694e40cfa1f4812247eae4de13a21dfe8910333ae51b050b2329d2206791ca813e8e23bc759df0513b0f5ca5c4483eae52e1f4712e48946889434f53c886c8492c24224d618d0efd32bec20566205364149d1257fb3443bf5123647aa1a79152e93e87f9e4871fae938b4c4f5da22b2f2063fdf73d3590d172e53f6262149b8a787c547d92b87bf5d222c7f9c6d9112551fe719b4369e4818897f9c68582879c5c84bbc2bc3c3d88d33bfd9aa1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 195 [rd 75,bl 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xe080f0c12 (Cut.rapid 240 0x35c3f503170835799e3ce1e33d163bc347193a5c90211a5cb3cee45c0c2b93a40972e52061bc40abe2e102b78f90d6ba1ef90e25c87b3cc5ccf4f24565e4364246442e32ed7486f518e30e293102f342d9a284812e60aef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 195 [rd 67,bl 75,bl 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xa0e090c0e14 (Cut.rapid 240 0x40d9e40c8b7f8f56f90309145966ff8ca347c8ff1cadf21af93c87f9e4891feb946c1440a1a2e60621a8fabc7eb3cff5988d72886b7c86bfdf2fb09e37886c5d5e5b92f6b886a0486a2ef96f87d0daf922c4487d86a04388fd4486d3eacdfed323e3e56e205ae45d5e40d9edd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 195 [rd 91,bl 67,bl 75,bl 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x1c150d (Cut.rapid 240 0x1de830a94184ec3c99bbc3cbfd1608969a2c3ca0c8b411362a5063bc69bfd0f4595c448e553850c0d3645872becff20a8abbd0341cbc2054e0f26ea0536458ef43c7ebfd06f910622da6152eb6e9427b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 195 [rd 83,bl 91,bl 67,bl 75,bl 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x6a494949 4 0xf0e (Cut.rapid 240 0x1ca731670d0f281102e38b9bc8f90d87a5e38e2e7b000512d323479285ca24566226fd40c2c4363e4361ef30794090f0f28d1fa7ca851641437a3566ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 195 [bl 83,bl 91,bl 67,bl 75,bl 79,bl 115,rd 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x354a49 11 0xb0f11050a1111191e (Cut.rapid 240 0x1053ec13644c162e1520f4f293106005427b33846c14fb3bb7c45a1620d2620c769e48b3d81e4aeff24c11d16419ecce21e931ecee0e9368e948a0c54a6c8ba2c86a4cded722e45cde1131739837bfcf3458194818b881859bc46bccee11a568e23bd42570409bc611fedf4499c27616d7102773dabc228d73787357841c2c1f5161b4a951a34ce2345088146a6c4ea1a27606778795987972a0c4648bc8dfe818fd7da1e8b2b8830f26e914418dd43d165716641c2c194ba358fb3ca34eecf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 195 [rd 127,rd 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xa0c0b12090a0c (Cut.rapid 240 0x142671422250626cae3d8a1498be2a49b37b5c4693620a954185a9424699c74a065745b3c3d91641abc284f64d8e941846bd4e945adc11a7ea851628502057309028d11aa14aa9c469a634d2a2562e1ead3818fb7ca1c1f4f20f289102950f5829f51a69841cf2358674a9d2ed22ecd22e81c15429f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 195 [rd 103,bl 127,rd 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x1b120f1d (Cut.rapid 240 0x1dd2a612845490742dde48420d2a74a4446a86526510e3b4f21bd1a22d421bcb51de7923477936a12b8e93b4509f6ef32c6c256428b9ca779cc808eb3a60a2847d235ca41446bec88bcdba235da3a48d7ea044a88d4f90b3f566202f58b8fb548ed818a10791ad1648526b53ec1bd2681a5ddeb9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 195 [rd 91,bl 103,bl 127,rd 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1314 (Cut.rapid 240 0x21f033bca110b3cdde3bca994994878f3549ca143297c874a85de73206285da25ea177c6c758771a646a247d0f235a85e61accd778fd415d2811423e49f7989734cdd8889f2072f1f31f45e0ae3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b40 : PLift (Family 195 [bl 91,bl 103,bl 127,rd 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xf1015160f1410 (Cut.rapid 240 0x374c2488ef50ca4438a11253f1b0df3bcf612edd8593e43a0425e2e45d3e47d0ee31175385f0b9859bdae41d171030b578254a146c5c3752b0b6f90708d83a04b94f83d8df171f63ee2e932325a8817d8b94bc2c508d38d8d3408975ca7ddeed11722eb938d3e24437cdc4a9ca7c9cce324e34c8d226fd8fa1e81539212cca928a7311a8caa6194a1464e994a0493b8d5e28433abc469dc1e46f1ed7240a5ddef3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b41 : PLift (Family 195 [rd 118,rd 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xd11110c (Cut.rapid 240 0x25c2ce123e4ff7e8872326f72b9c7f88b37b5c3b8933cd2eef10e19c6f50840a1d6a1bc7ea1dcedf08d4e88111ab33bc4590f035a9190f2ef849037eb3c1c52e10efd469424248094138b94f29f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b42 : PLift (Family 195 [bl 118,rd 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x1719170d180e12 (Cut.rapid 240 0x2549f34ce313e0e2877c8b567b7c464c2424e220aa9888fd20aa98090d106a9083378ee43acc3c88730a5421cda254f29f90b9c43dfa21d6a26c9f10ef722aef79850a7c877f884a848ec3c8ebec54c159e1524ebd5052431d09d6f8b321c775a87784c342890243bf5cee910e22e6f6b885a85be4f87da7de620c778832fb5c1e45093d260f2814d9bc9791934c37a6e3e28dde971de771f67ea0a41662849057ca3287117909194389b82a7c1f8a21466f8ba0a26d321f53e43c05cee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b43 : PLift (Family 195 [rd 90,rd 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xf1316 (Cut.rapid 240 0xf7216a721c979be25c9377bb476a0a7c8732170d275deb712e5b9def31f2224777787314e3ba7438c35661126f236719dd52e708306d419166f19dae20c418fa8b5b8635388b10938acd0eff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b44 : PLift (Family 195 [bl 90,rd 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x37a492529 12 0xe0d130c13131213 (Cut.rapid 240 0x41c14fb0835bb4c0eef7216df40dda8490d242814290b12e22516e708b40b3c551ce67a15fa2dc1e4732128185b3cf3728769ce2130d5ba0479841acd0327dda714e80040100c6d0d11b6f8877bbb42a89d389fae721af333d22276e720227d02cf13a40bcd52dd1033ee2210e894cc8b21ea7102993edf23ec7ca06f7142ef7687dadcef0954b8ef0f7984595e4f88b53a8422d6e2250efb7f8fd3fc951323bc343b902f916e0ea814b8a33788924479146813bbbc4354240a7dcecd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b45 : PLift (Family 195 [rd 102,bl 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xb141017120b (Cut.rapid 240 0xe73944f849a7e0a7f89f166ff768f312a408e32053ee73fe22a11ca22c44a0453a55ce3cc4fbfc538852053ee750c247793e799fe3cd221deff44c0439c658d853bac38b9ce67f873c6c75bfc75c35321ce21ce76ec6c27dba27dd67389739cd377c34779ceff488ef1f6d70149c61ae706f47c4dc3d6e4fb7502f9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b46 : PLift (Family 195 [rd 84,rd 110,bl 102,bl 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xc101115 (Cut.rapid 240 0x1ec8b9bc85a2e770ded72bc9f0958b8958587dc060ab72425347e4344fa3b092887b9bc9f8b8989dcb71126f27e0ae70de44c89be5014853e21a4ec850157bcc22e5a8def78c87d9cc4f9361bd4681808449267109f51a0439a4612cf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b47 : PLift (Family 195 [bl 84,rd 110,bl 102,bl 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0xd2494a80f528d2494a9 11 0xa110a040c10171e (Cut.rapid 240 0x22c1168167b949f11113e6b47dc637c6fa1438887698795bc244f89f10687248df2d89f51b94004de878a78f88b4f9316fbf42dd0eb540be44088b6789f24239a3640d3a40b3e1221c8112641c00402df439cf1b0016fa1e848957e90b7bc344f91f43b8df2912061cd2222d6a1c6f3728f37e89f38c3ca06022bc9f12ab70734ab9ccf8486f8df8da1a570e52da1e7e8970beb75aa04378815b9cc424b53f56e10a37244fd4fb8df2a1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b48 : PLift (Family 195 [bl 110,bl 102,bl 116,bl 92,bl 108,bl 112,rd 82,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xd101b160f16 (Cut.rapid 240 0xe22147180a447ca02990837796640916a10e706f7d88773a05f234c40b9c7d9cf0912ef91f64b9cf014c8af2dc40b9c4bbcccf07973c04204b21ccd218532448973cc45090b78d8b771be54208716e679cf01389129914e4b9f279901435ce1f43ca0d6e22d9ea15a8cf09512a71205cf0905d3f4e2f91121ce898c92a28dea2561b111f2678810b69d1470d73c0552e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b49 : PLift (Family 195 [rd 76,rd 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x1d1013100d150a (Cut.rapid 240 0x3b425e1a7ab943d48a9294bbbc8ac35ce465cb091de20a8b27dea86b644a8fa40c44bcd1e25c794e8e6868837f89740ba412e8326dd21eb033bc36b94e22461b52ee55689f216ef20b03448859ce891cf071feeb4abc48c8ff7a840954b574846bfc8296af1205120dae739482a055a06141bfc38c3438a3cf10d641a052af92468c87cba4ef8788120ee511e7fbb5a63b5f63b483b944bbbe0a112ff3e441c15e2d1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b50 : PLift (Family 195 [bl 76,rd 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x8131b161610 (Cut.rapid 240 0x891d2d10e93c9121d2f33bda29b1123e5a21d6f940a5c224817887c911769e489205d21d48d204f33fd1108f6e9d277be43fd0778bb5a29512e1e2f9448f96c87d9de751a46e89377be5a23c47dbe420c877ca5473a6d02ad01a642878fb75a0446a25e209788a05d29d1e23c5a21d729408d1468d91023eceae98e8d916ae9888d90f64bba4d17684391a3790d12af131a9c318de2e91a40a6c4aa7c73ab5f291).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b51 : PLift (Family 195 [rd 118,rd 104,bl 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xd0c151e (Cut.rapid 240 0x2348ac147fb4c44cea3fd1af115e7f8f14d9150f6f13ed22ad1ea4d95e7f91306d7fa6de220c479f6f148a541b479115429cc8a9f5fe1b4751061b4fe3ca547e9b27d0f21cd327ca155e1b4479e43ca15361f4850f2749d41a5063da5522a1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b52 : PLift (Family 195 [bl 118,rd 104,bl 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x1c160e101413160d11 (Cut.rapid 240 0x1110fb051c620a428eaaf0f73a90a9b1ee7d6e87308182abc408f73aa6dcaa10ea348f521c78a454e1267d089975f291508e944cf524439502874b83c8ff34c4444c14214792ebe536b50a91a63a4a46ec75022bc691fa81888a90a93c4ea23af140abc44a1c9b828e31c6fd3d429d0e43d3657b75f2952161cb35408818e875206222bc871c69b828e31e271c4c40c744a88a3489540c24ff7cab443843bf52216ae31fadd394225df054d8d920a4ac9f21dfae33bdfe2547baa5ea8d20a38cef1fef1568a2abc41e0a4153643c75ca214829f45486b21db272a35ea99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b53 : PLift (Family 195 [rd 108,bl 104,bl 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x121616181b0b (Cut.rapid 240 0x2344f86d1ae857cb744dd197789121a7d4fbb4368fa1f2eb358d73e4f23cdd223e9b236d72bd091f60ae50fa72857be5ba11aeb3d47d82aa44b8991fe8b1d63c5da22dff2f2e8f911b214bcd6132a90f17ca2e2640c4cbbce51224c916f93c897464459f2dd21af143ab44b8fa4d8994390d3b84dc0cf308d4d8e943532ff45846a5c9b28421c8f759ea997289723424cda20cc63d4ff45a65de1d674a65111123ec15521ccff0f2eb26c44a1df23ac871134b9f502b5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b54 : PLift (Family 195 [rd 90,bl 108,bl 104,bl 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x1517170f0d1710 (Cut.rapid 240 0x95404f91167c92a990d77783da44d74aa843d44ac2441dae75937014c87d3d497b5ceb548811f2731023d91eeb35c82a6d42e522e2231739488a55421d6815489b7cb747a93d10344c1513255d614e4ea2477a8435aa44088334a5441a65ae26477a067ca25363e5133dc7c90295488dd3950ef106d1fe77a743fd0d549d622254890e63eaa44aa860a23c43a54779e4a10f62552e9176876a5441aa4ef20a25e16e512e3fdd70d4c84361eeb21ef53fdf2e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b55 : PLift (Family 195 [bl 90,bl 108,bl 104,bl 102,rd 91,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0xd16111a0c101b0e (Cut.rapid 240 0x1054293a3e87d468f14aabc8899e7cb5c4abd47384ac450146bac439d63edae24e127891112af90fb0554876a0aaf3ac3c8f182b5d09508789114168a93abcd73d44bc243ed0e3fbad32ad0e309584a05f212a40be5e23ad170eb889d284b94759e23add284a541e4f14d95e84a7c21295579366bbe542404f12323dd0b15ef333e023cde28d1d681047a148b8f245dee8d2555e2148b0f222e268d05189a2e8f10f78a55ae44c957abe411e5d0aa8d0be23cfa817589f22e8d57c1552dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b56 : PLift (Family 195 [rd 92,rd 118,rd 79,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xd0610050b110b (Cut.rapid 240 0x1e41f4817286d379073cbec1ed2a328f20f2d1365fe21dbef106d166ef9ba4e8b9050633fa560ea10408facd0e29d20a79a560e1f70b4662e415de9712a454f23fc8cc1d9a2cd0e3660a8d1057588710250a55fa1d48da1c1553295415e21e4508f2958491710246be59a254811e5cae7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b57 : PLift (Family 195 [bl 92,rd 118,rd 79,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0xc9524a0d49495 9 0x150f090c0e0f09 (Cut.rapid 240 0x24483bc44ac24488ff11b191e70757936d90f23ad1a42877a5c3db4cf13e84d88f489d48d1d6851fe839f5421c7173bc719e3070af5091a698eb3cbfd2a41cef3fd3ad11a234ce7408d13c846b453a34c3f4ff42dd2e7488004ef3fd1ed13a473a544b9a67390b789f532233171664bbbc91800c64da5991975bfc7f87b84b9c84c1d42cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b58 : PLift (Family 195 [rd 115,bl 118,rd 79,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0xd0f0a080b0b040907 (Cut.rapid 240 0x1d7050faa31027184dc1428dd68154b742760a275d241443a6478a124ca544a90e3ca35ea474f90fb050fe16c7f918de991468172ae4788794e8810814a881234faf10ca45be5223a4445fe1ad02950e5435e27d4c8791d47ea048d1f43f8de4151a995c87f1e28123478a6472c4499c1542cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b59 : PLift (Family 195 [rd 124,bl 115,bl 118,rd 79,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xf0e1211 (Cut.rapid 240 0x1c638d5e4db741224d90e38d5e7fbf4dd4ab4421457a35ca1058ba6c47bd4af6eaa48387ea84974a8df46ae4374f1848d9539291e68f46cf13fda21def122edd34d221de97235721d672a349734d32cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b60 : PLift (Family 195 [bl 124,bl 115,bl 118,rd 79,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x181311160d100a (Cut.rapid 240 0x50bac4d9e220483c1552dd083abcff8287ac1552d90fa6e8ff3ad1a37423537055084d9d6e53d53239447bd487c148b9de87bf478bfd2a234874eb44414fd4a87e90782b651a07d4ba64509077da041f60f0572ae43a483bc5023a4d14e8f120278a048bc452243c85bc44bc157220e7f26a8124a38cd23950311415423c48b9114ab6443dc675ae480a1e839fe88b451a10d8ba0ea13c4d30be50a5d32cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b61 : PLift (Family 195 [rd 121,rd 76,bl 79,bl 115,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xb0912120f10 (Cut.rapid 240 0x1c6b912e16687116975aba429c889e2af568af548d30de8723c485de975cb94768f55488725d6a41c9507b8babc45a5c549ca4aa9c7fa1d5ad911e20af743869bb505394f553878ab49d172e53d52ed11424388bbbcf747879234a120ef11177cb4d5e1077293c7cc5c38a2c50bbd2ecd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b62 : PLift (Family 195 [bl 121,rd 76,bl 79,bl 115,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x325290695283492a83494a8694924a1a4a4925 13 0x1216090e100c090e090f02 (Cut.rapid 240 0x25c3dabc3bcf624cfed70012bcd7789f6873ac37cef41d260f6af8580054e57a55fe0de485fefb1fef156b647a8ef3e9d21e2af4a87b1ee9342c37c5c35c8f4abfc004da38cf68392eef50b34578fe478d73dcde2350e0018c8fe85b94ef4bae485800c0d0b4795e1fc3fa9c4387f3d8a185abe0e0be1b4de8722eaf23dee1ec9777839916284fe378d33dabc8f0f22cd1aa709526de26991a877fb442e49b8b80098c6d205ee1ec6f6b83db5cfe3fcd73dd1e0f6d73bd2e2267d90d8388f8b8b385b5c748e52cd1ef71f2df3fd0eb5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b63 : PLift (Family 195 [bl 76,bl 118,bl 79,bl 115,bl 91,bl 103,bl 82,bl 112,bl 88,bl 106,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 93,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 195 (gapUnits 93 101) :=
  orientAll [88,82,91,79,76] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=79) (by decide) b0.down (branchFamily (i:=89) (by decide) b1.down (branchFamily (i:=69) (by decide) b2.down (branchFamily (i:=84) (by decide) b3.down (branchFamily (i:=74) (by decide) b4.down b5.down))))) (branchFamily (i:=110) (by decide) (branchFamily (i:=79) (by decide) b6.down (branchFamily (i:=103) (by decide) b7.down (branchFamily (i:=91) (by decide) b8.down (branchFamily (i:=87) (by decide) b9.down b10.down)))) (branchFamily (i:=90) (by decide) (branchFamily (i:=103) (by decide) b11.down (branchFamily (i:=91) (by decide) b12.down b13.down)) (branchFamily (i:=120) (by decide) (branchFamily (i:=74) (by decide) b14.down b15.down) (branchFamily (i:=105) (by decide) (branchFamily (i:=118) (by decide) b16.down b17.down) (branchFamily (i:=80) (by decide) (branchFamily (i:=102) (by decide) b18.down (branchFamily (i:=118) (by decide) b19.down b20.down)) (branchFamily (i:=70) (by decide) (branchFamily (i:=118) (by decide) b21.down b22.down) (branchFamily (i:=125) (by decide) (branchFamily (i:=60) (by decide) b23.down b24.down) (branchFamily (i:=65) (by decide) b25.down b26.down))))))))),
    by decide, (branchFamily (i:=112) (by decide) (branchFamily (i:=115) (by decide) (branchFamily (i:=102) (by decide) b27.down (branchFamily (i:=114) (by decide) b28.down b29.down)) (branchFamily (i:=79) (by decide) (branchFamily (i:=110) (by decide) b30.down b31.down) (branchFamily (i:=75) (by decide) b32.down (branchFamily (i:=67) (by decide) b33.down (branchFamily (i:=91) (by decide) b34.down (branchFamily (i:=83) (by decide) b35.down b36.down)))))) (branchFamily (i:=108) (by decide) (branchFamily (i:=127) (by decide) b37.down (branchFamily (i:=103) (by decide) b38.down (branchFamily (i:=91) (by decide) b39.down b40.down))) (branchFamily (i:=92) (by decide) (branchFamily (i:=118) (by decide) b41.down b42.down) (branchFamily (i:=116) (by decide) (branchFamily (i:=90) (by decide) b43.down b44.down) (branchFamily (i:=102) (by decide) b45.down (branchFamily (i:=110) (by decide) (branchFamily (i:=84) (by decide) b46.down b47.down) b48.down)))))),
    by decide, (branchFamily (i:=102) (by decide) (branchFamily (i:=76) (by decide) b49.down b50.down) (branchFamily (i:=104) (by decide) (branchFamily (i:=118) (by decide) b51.down b52.down) (branchFamily (i:=108) (by decide) b53.down (branchFamily (i:=90) (by decide) b54.down b55.down)))),
    by decide, (branchFamily (i:=118) (by decide) (branchFamily (i:=92) (by decide) b56.down b57.down) (branchFamily (i:=115) (by decide) b58.down (branchFamily (i:=124) (by decide) b59.down b60.down))),
    by decide, (branchFamily (i:=121) (by decide) b61.down b62.down),
    b63.down⟩

end PackGap8

namespace PackGap9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 194 [rd 75,rd 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x1a0d0819160a18 (Cut.rapid 240 0x812027ea344688d7391d77c141c48d758811068192705235ee464a9235e62231d77b642e90e498931525d8890322cef4c84392b3524b4110e4a9ef1d4688d82bc44a9a21c48d45902264a52030544488a1a8177bd4879c675843a0ad120a434d643a2de620687415de1de532030320c54bcc68a4deed50877e85919c914687b9fa8d688817a9aaf908d40d0d3b9034091640c45c14408814991d81bddde226fd1fc3fa1c3daac3f9de7ea0481a352aed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 194 [rd 87,bl 75,rd 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x15161b (Cut.rapid 240 0x1b6f91fad507f6d87b598fd7cbb43cdb23e5e218ddaa10d23c4d13a8d143a741fcfd768fd0bb053e47ebb5562227cbd47c8fe7ebb502950fe3adea6a8711fde2991b6255d66a881a0421df29110f0176843d02956c8b30774e87355922db1ae33a55e28d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 194 [rd 71,bl 87,bl 75,rd 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x10130e0d (Cut.rapid 240 0x2124cbbc769fa42de2939fc7c8e71fc4c9cde31b1e28b1b26b84a9dc4ea1ddb03152898a92e8a9358f24abac888a0aa50b2028d82a3a2a49d295a2202e77a8f91ae8d788ab1e6a96a8f93c50376bdc0a98ebddb2789ea11941a55da3d5f2df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 194 [rd 85,bl 71,bl 87,bl 75,rd 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xc0d0c10 (Cut.rapid 240 0xf11da3e44abc4cf1b11a3e4f139c3c788f139d2639c73bc5224c9fc49cfe1da99254ef030f219d1a489323b52adf102418932265b3b88315293378ed2446da64fef7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 194 [bl 85,bl 71,bl 87,bl 75,rd 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x140d08140e0b0811 (Cut.rapid 240 0x3c4911b28b1da3f417dee8d4190e45a94475ee3cce76a9e221c489fddaa1078c14ed3d87f3a8f146a74444f9414f6468df7a9116c8870ce7f76a54459ee6a9ea21de2991523bc54bc63649d0f3988088d79b650f11a43bc4fd459050d13d62e2a5ce6f1de4a99c7775820a691431d6c891155da265e31910a3b8ce37bbc56bf44ea346c8f13baa5ee3d484bb42650ef10f56d8ad6c9da3b437bbdaaf70a91329578b9cfe93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 194 [rd 73,rd 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 14 0xf0103160a100f17130b0e0a0a (Cut.rapid 240 0x2a51252bdc3a85952a8c2c8e9548a56892ad3152eb0529124f1f2e93fd4619a7b0fa8917cf969886ca489a1af711aed21b01759dc2254617dee42c449f30169a1c4487cc6c54c3ce60ea4f1127c8815999dee1a218dca893e5463d4d120ae53e5a608168bcc3f502e51530175a3c2c9021bc40956161647c9dcb30be817e82c9025f0b26f4682e9cc7b1d27705e2785d2fa055212c6697c409013bc9c3b9cc40a1dde971da3dda27287297e462a44c91b76b960e204d109ee51e2db3d840b94a93442e9dd2e113878ad72c7c7eb8cf73b487c05f27f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 194 [rd 75,bl 73,rd 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x7100a10 (Cut.rapid 240 0x2da95a34991f28121a21dde7288144c2c204ff0113235895a3512132a33fbdc3d8d13e5014694a33455bf502e307b234ee4a8ef40885a64ab23566ed03bacc43b451a0f643b454a9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 194 [bl 75,bl 73,rd 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x35234a4aa194a1a52929 13 0xd141713120d0c0b0b0f (Cut.rapid 240 0x731127710169a1c449f21c6f9488f9395327f06f3d8f723491202990d34c87bbc51a9d3b87e9a6f743acc0fa1d50aa5089405de993b83aa943b5021d50a993781dae544aac77923729f2993f837ce230bb47c9fc750fd52a743bc009d63a56800bb4f16b87f3c5ca80a250ea31da002469d4294998fa24de001488d3469d43d94a9d3b8df34c79bdd0e1f2ab12a993fa6c7e8817284491a4c9fc75858a31ca890f94c9fe0223444966990eaa57b8b32643dd09405ca3dda2a54e9131f263077529cc1dc8152a8c42c8d7bacdda8f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 194 [rd 87,rd 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x16140f12 (Cut.rapid 240 0x3a8917193a771ee1cdae3ba243b8f97b9ae7f0fe3b52a4887f44aac3b8be264da3b5663b5f20fe9526512810ea91875368ed1caf7598711da79bbd123dc3a90348c2df2870ed48893bb5324d8874e9ec7b88abc5c6166f13d5124553a44459bdc3f8ee3ecce3dbc5da1ec4dc55b28d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 194 [bl 87,rd 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x3252525241a52495 11 0x8060e160c131715 (Cut.rapid 240 0x78a8c51c0c0dea338800883178bf1f146ff1126f4d91a264468da4492b7caac349da3a956408914387546accfef70789d54615aa32cdee21c2951610dee2961e9308156889878f11f4e93aa8cee10e671563dd6675166911330f3fbbc8789d3f89921dee3dd563c47887f6abdc43bb546d709d3b87b3f8831fc44a94810714189d568ea72a1d461226f0a53891a8713245433bb51a7f559070014c91af71dc670c219d124e8833aa1c3d9fd36df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 194 [rd 67,rd 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x1010050e1c (Cut.rapid 240 0x409161fd66ed216e51077283fc1dda79abc799cad70f940ddaff0a3102fd39426e2303768b33f901146fd39468c0cd34492623290bcce52b5b2ef07f4581850656922ed12640bcdf226c40912a308940a4dde14649bbc3cd2efd12e7f0fe3a9129b728ef0fd4bbcda2f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 194 [rd 107,bl 67,rd 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x1a (Cut.rapid 240 0x8f31c2c47bfc4b899599bc47840a252ef315e2851e4b9ec28d122cc51b95da3bdeeab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 194 [bl 107,bl 67,rd 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0xd0c1011190910101516 (Cut.rapid 240 0x112ab1ee41448c55d69310b4c90524eb3498915584dc4cc8474c2df293112245f2234daab7b9fc45e161dc3f8896994727558eb498f31267491f759e6d93b5fe20c6f14b0b3fc4488952bcc408812a4821d5363acee449a2930a9448ed4051136aadee8f21620a93759c6224e3799051e6cd8384c9e66f089878910fb01729b2ab132205e682a4dde0612028940bcc3baac2650223435aa5e612e16937ba5c25cde23c917f830a5de642c768feff1da3abcd3242c1d5364c92259bfc3abcd1a09772b64859feed3d876be47bb94d112e48bbd56af).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 194 [rd 82,bl 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xb090c111211 (Cut.rapid 240 0x9772bdc72b5c1d5a2ef06b338e97b8749caf7438d141c749a2f73bd2e13ae96bbcc81887778e37a882a3c87688752749374bfc478e9438e34b87510e896fbe424dd23bc38b950e3a4ff206f74785187143b94f71d20da8772bbd2e23c43a2ca310e976b88328c51a3c970f2ab10d3b875408f972a1dbeed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 194 [rd 118,rd 85,bl 82,bl 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x15170e14 (Cut.rapid 240 0xe51b2ff1c644dcaaf102235d21dc98abc206328f1fdcaf70ee4b8816c8fd719192444bc0440cc5caef2162bc51a062e25c85a5477869ca216975988d28c85a5dded708d3e4c62343cc0cda225ca06b44a4495a1af14452a1fc3fa35661127c92ea32068bb3459bdd02df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 194 [bl 118,rd 85,bl 82,bl 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1614160e1311 (Cut.rapid 240 0x3fb7cef3c43dba42a43d974698888940877abc439ee7f46b643a55ee31ca479ae234991b2814b8d92043f502e557bcc1cae341d2e12ae322e83b955e10311ea94b87f59b64e57b8e91127bb95ae22472c04f70ee1fa814bb8ddf0522a699d272843c2c2050f016f83f8ff78b7c438871bcd6234874988d3f87f3aba47eb95ee3bc37b7c3e87746902af0e99187d3792640a5dc6f9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 194 [bl 85,bl 82,bl 106,bl 109,bl 115,bl 103,rd 90,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x1a48d50caa4925 10 0x1819180a040709 (Cut.rapid 240 0x3dc731ec69a1c698e90dae57ba3c749c6102e310221e16f772a5c25d9a275d2d70009dc77a3c91abc23c72a6ca36f8017b9be2e37c1dd5e63146578a31dc51a5dbe2cc976b801106a37b9be161dc51b5c3babc7f083749ae8f7f87ba3c97799072127887f09e977289525dd6d70f96692adf3d8ff3dc4895a20506df1eed720241df2e54380feb36c8977490b72bdc72843a448d19a814bbbd26ed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 194 [rd 102,rd 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x100a0b (Cut.rapid 240 0xeb0a18c8fd1fe4682c1c898b710e7f83a124d5fa82b9c7e96f171154151a7e96ef3119405ca7ca2f0b21621e0250a0aef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 194 [rd 120,bl 102,rd 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x6495249 6 0x50706 (Cut.rapid 240 0x52742c3cb85cb1321c3ea8c4390d40d0b7083cadde6951cf05).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 194 [bl 120,bl 102,rd 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x1a492a1924d4a9 14 0x7090911170c1306111712 (Cut.rapid 240 0x35c4e86b489fa41612af0f2415fa1748d25522416122553aeb11a11a798a87f14b0b848389426d10e6112a797e86b488009847105d3888770cb489b9c59c653adf1fa3f8da488913cc809765e1f4710da488e26b1762642c4092330bf435a447f438891d6424fe610fe810724087f2ea4430a852a20436a4546146e13c9271121c53a5b102fd28c009ce979198b80193bac7f82b944652d4ac8bc8e0e425d648c97c65e649c8390e8bc8cab819234652d8590322eaca1c465e681cbc8b9197991741a069524ee90ce3ca8df649e0ad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 194 [rd 73,bl 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xd0f040511 (Cut.rapid 240 0x102459a25993aeb3647388d11ab739da2f11cecd09d13a8d1fda2f71b2488877e87d5190b6b8164de2f9c4557390b7b8915b89d0baf73fb942443e87d278ee40a8dca3ec85bddb2404a124482a059aef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 194 [rd 91,bl 73,bl 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x150a1311 (Cut.rapid 240 0x2066d1b2788f366b4420db278a2c1070310679922fd1c7095799a244f3759e2951b220d012459ab30614191f2330b798870d2953642e8f24a95c9d8187d10e9159848a1c279e49523f057188320ae310e4ac0c7baccfee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 194 [rd 85,bl 91,bl 73,bl 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xc0d0b100e (Cut.rapid 240 0x3f47eabc308f240cda409663f435a452adf048b7d2af1103434b37b9be205ae294950f2ad77b64959176888159b347b8f74790335d0745cf757917246fd42dbe1847ba24570da489ac3e8f2e37790739c59bdcfee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 194 [bl 85,bl 91,bl 73,bl 79,rd 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x1a492a5 12 0x141012120a0710110d (Cut.rapid 240 0x4ab7c4abc4819073be4640e2e41de64b4a385b947b8f73787294472c5dce3dde63cc5791c79bbc729c4204ae44a6c51907599fd0e1caa112aad2bcf6d51e635de23ccb36a848acdce8d12239e123dd3a1dc8b2cc4eb45e2122ef6684e9de28e163fa1cf30fe3353a7b146e772a6475842cf25708742e5a42e46739849d6f86f0d63c9ec518617ea1c8cbcc006468988344c47a8cae4e87735b9dca40c439eee511ad12464391979bbdb2a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 194 [rd 108,rd 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0xa130a0f0c08110e0b13 (Cut.rapid 240 0xa91c279a04839de79a7c2e8f78688736886c1cf729c943cdde7b8f320a88bde8221a59c1cf7929bc3f61e394eb83925799037b90f34c28dc279c8dde7d1051faf38789f838f315a937ba2c938eb5b89f3ce1e3ce0e435037bc2440e0e2a5ee2232f48d0b22a8cbcddefb11a3dd0e2a4708e55487956c3c85bbc79902af3d8b3222f72bc91bbd562a47b9b430a0477acc8b5b8f71eee3102d3152a320279accde10220cf25d1fa7d0f23089a38512294d66d0d61e4ba712353f17).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 194 [rd 123,bl 108,rd 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x100f110607 (Cut.rapid 240 0x2948d1030b1522a60a528a9468814cb9c5491a52bcc308d135912204fe8708b8deef368ee4a8450ba529843f9bd52ab0da15a6b20d5240c7f728a968916b70a3408ee3cd522b450bcd163f5a293).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 194 [rd 113,bl 123,bl 108,rd 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x150e120f (Cut.rapid 240 0x10f13e45e06a904f90f689165713e379adfa43e12af20e47c6f8b83799cad10e8ba45ded30955b90541d174fbac7e8b78f903404266470542dde1f60e1253c92a2a5d2f387887a033d3a44fa1f2113f058bb942a49f87890a7dce839de2047ac444f8a140c062ecd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 194 [bl 113,bl 123,bl 108,rd 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x1a9a4925 12 0x100c121013160f0a14 (Cut.rapid 240 0x819ae27c87779ce3bd6ee508777b34244992348777b4c0faef669a672827d6eeb13eef8a814d024cb96027f09f3cd03548f3668ef698f32129f7586f1fa28e0648e0a9f146877284fbbc43bce2a39c21dded3079175563f53e43b9477b36021decd2021f5023bd0e4cb9616890f2002f390801828e7518ef698fb21ae710e414fa7d9164cbbd9a49c82bbc77919798e97dc3c779e67d92183c7c838e187c5415c99779ce2460f011df0b7290921a84c3c90c1c87a0aef1218390d8792f48ddf15256253094f9de3f50959c7dd693).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 194 [rd 78,rd 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x8130f0a050d0804 (Cut.rapid 240 0xce2a4966b9ec68b9cf3166394f63ac918bae5739e6991523d90f798fd73a947a87ec5cdf4a8ef458fd6887d0be6d1e6d12262e93c8b72a1c8187d549030f6fb1f5174a9663bd1623e87a2cfb45c8fa65cab708b549661f64f729a2930f1294958690140c3cbcc3ca4d1372852b7ce97a8fb1f6953a5fa1f475a660a9f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 194 [rd 108,bl 78,rd 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x192925 7 0xb14120b (Cut.rapid 240 0x8920e7d1ca850e5869fa435564153e951560fa5d1ac45c4d6e4f8449233eb950e10a692ac30a7d2aad139404f343cad8b90b41606216d722f0f0fb07729de1e53ea50011bf0345dfa22dea2561a40e0a8d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 194 [bl 108,bl 78,rd 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0xd51a495 12 0xb060906031317110a (Cut.rapid 240 0x10af51d6a52b44f91afd0ba2dc993e87b14a8727cdae508712a9f7e89f72842bf43689f3eb96021f48d8a9fc27c6ba022bde64fa35fa2a47e9a70b5688fa7c8fa1dca8913e7a845d3e27e0aeb528a9061829ea3e64af15690f14a4f984879f443d524fc948b21e46b45fae30a521546116fd6987e93ea52b5d6214448018aa35e243d1f0030b22e89a1e21e021c63e16616ad05d3e8e21f4f2a5215ca93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 194 [rd 115,bl 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x352492a481a51a9255 18 0xa070a050c070a0e0e0b110b0b090d (Cut.rapid 240 0x9923434dea728ad396027f04cc15e21330566840c149972a16236028914a758a5152e97e84fa4a68a35e20a37c9021fd32850d68990e47df282ab43ca95ca434408013ebf44cc150910ad104fc15a31f1030b66a4c548cd829f225622408692056e2b5261192a8933896e1b4fee54c8ad1ea891fc599a293468d152bdc2a4ef7a9ee7e827d2a27d1b053d446932ad7884a4894fc148123482a659ae30a92cc72adc2ea7e0a2024461ad14687ba4220e02e53454a2cce9166f11054fb34d10930030b14af73887b00293779a61ec3ba4cfe5bb95329d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 194 [rd 82,rd 121,bl 115,bl 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0xd46935249 7 0x100e1211 (Cut.rapid 240 0x3c80154a4c005ee6980175a74275a6f51a6d121e42482c8487b453a47c389430f4988ec5c8ca64d17bb941b4779f44fab47d90788a362a204ef235ea2344f9e44fa1c6ba551322ef77e842502d346490913409430f10e43cd6d18e90327c46b460ad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 194 [bl 82,rd 121,bl 115,bl 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xd0f120f090a070808050f (Cut.rapid 240 0xe913a50b94d1444858e52ec1471be438c937299a811d2719056c8d968a34689057883f60a9522e8d11aad6c8d711a40b641f55268b8d9a0bb0520e505eef91b2719177ba05caab0f91c67d7292a568558e391a1e813e444c159a0e2e51faf14443ecbb054e8d113aeb1fa82b651a9f0d34e89d7a84f9de68a74415dee36686b10587b8c8cbdc8785d389a677832a1435a1c7d0e68f5ba75ca99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 194 [rd 91,bl 121,bl 115,bl 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x34a549 13 0x120e0a04090d0d0d1118 (Cut.rapid 240 0x3ac3f9262953ae91177ab8c468ef52b64204a56c8fd1024cb344fa7495295d21f43dc49bee3a8128234e2e006127da948083593d264ea65cb0b1d63347f24dd210f3ea4dca2b4f504f9ae2ee571be40ad7ba2a1be022753ecd7584ca75d23d423a8d789fad1718404ba409327f23e27e12688ad4ca2ee30515690a930e27e90345d092e87d5287d1fd329d72852c5c3ec0ca913a3eacc4e90346a2c3e9073dd1ad11022067d2068b3454ae507d7587d81a7db305).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 194 [bl 91,bl 121,bl 115,bl 112,bl 106,bl 118,rd 75,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0xd55 10 0xf130909060413 (Cut.rapid 240 0x951faef04aa249378b5c49ba41fe021f4fb45c47a65eee515213e8d7899a43c98c1c3ebdc87c5dcae31ca43d4a46b647a856b7cfe2b51235d267b8f1718448ff0138c4cbdc3dcfa937286fab49522a49b344c9123f91f23317719172167d49b953e42c4195a1bc4385d30b7dca4fb8c0027172a4d4af9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 194 [rd 82,rd 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1012 (Cut.rapid 240 0xf73ec9937c45ca97b9a66fba4869fa27dbee11a67ba3a3de1ad110790a127e8a3828fd4166611ed310ea337e162ddee21c511364396c4fa0e02e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 194 [bl 82,rd 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xb1b170c0c05110b120609 (Cut.rapid 240 0x266b6890ce3f9be69c8c58a6c44907588894ca8c1ca7f288335f64c9a27f34cf6132f10fee583a4c3f899788731327f668952a5a67b8264ff2341c3f9a67b72adc849ca105265e2669ca5b8783e932225a2f1132cd1f63e9a24cb94fe48c891e30751831c1c7ea247b0f599a02836fa7c4a91a4c84c9fc4c9c2774981f509828809fd32e55b8f11321fd62f51eacd3944cc153eeb099789ca20a1cd32f120a4cb961e3c4fd518f1344fd394f512580a6705758879dc3eadda61ca49addee2347a9117ea7dbeb3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 194 [rd 105,rd 91,bl 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xf0c1412 (Cut.rapid 240 0x22a3a64a8b8891b5321f61a770e14792612c749d4ad3daa474a0a70a547887f749ea1fdc2b31ea1d5e27f90d295e63a4f18288f1fd1f1ae45e02ff1d247e0a3f5630f70a2c1d447a64a57981fcbb210f6951e47da1dc20a27d10e47cfefb23f1711f28a2c59a660ae5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 194 [bl 105,rd 91,bl 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0xdea52a49 14 0x5070e0e0b0a12050c0f (Cut.rapid 240 0xfee93843a9321460a1fdc2e50fb1e68b5887b829c211e439b43bc1ceb0eeb34c887184fb10f0010040251828b33edc28b10545a64caf11fa749ca1f5c23ac4fb642885184b94e90fae18288298482c25e20fee51e22327f72b85f6791e23a4758eb7494e2e20a74b3423c7f6dbc5323647bba4f14587ab6c75ba5f68d1256d905749056c8549f4fb7090b3cc7d9e66908b050fa7db85caa1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b40 : PLift (Family 194 [rd 112,bl 91,bl 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0xca95 14 0xe171013080a0201040b0f (Cut.rapid 240 0x19d66df0fed70fe18d06af11741a3c28dae47a940ee3dabc8f69906990fb264d12162cdfe455b6df4786d2cc74b7cfb1663fe2a3bcb382c5c7db6d5e8d099344ef478f11f6e5146fd0bed36ba4c1268b6b850b94f17791712a394dafb0ff69b455e2468d2848090b72b4c836fa1c3f47ec1c3e8eb688a56f9e47ea361e828839d6831e4829fa8d7d887907419f45191f41cb6991fe8b1fa729ea004fd83bec444f24693541b7de29f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b41 : PLift (Family 194 [rd 109,bl 112,bl 91,bl 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1c0f0f18110e (Cut.rapid 240 0xcd3a4e51ca888cd5894a790f63bd3e5288f1ca9f41c143f8f50fee54f8af1fcef4387f0ef43c444393f0519a7aac4a53c8df1fc870fe9f41bec4f8da0fe5b3d8d227c91a1e221ec3d89b44a1c59a7e0a15e6f87f6b9ec7aacc3f83fb5e9a1fc9b9d9e715588599dc47bdc4fa1c3b8634399443a0d32f121a4990ea10ef6690d22f056c90f07b21d3221df6af35de2455057b8f51668690f8abc5be8d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b42 : PLift (Family 194 [bl 109,bl 112,bl 91,bl 115,rd 78,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x1a52a4a9 8 0x17120d120f (Cut.rapid 240 0xe91bed934422b01434fd6890d10afd6c8a174874bedea254ef40c7ea7c9dacde21decd10d7b9ded93a477bd45993ef1858288f675a540017f926f13a5aeb319a21dd2ef106749e29f82ac46b8d1478955786ba3c3d41f50ee569abd321de8735d4a0712a61e7920a2a61e83135578a987bc478a1e8195e264d175a353ef3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b43 : PLift (Family 194 [rd 88,rd 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x14 (Cut.rapid 240 0x7c849bbcf33cc3c798499e5df050933bdb26b8f96da346dbec3788b46bac458996b83aa6c3f912996d8991e68b75bc449932d3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b44 : PLift (Family 194 [bl 88,rd 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x11100f111414121519 (Cut.rapid 240 0x13c7dabc4c922d31361525b4592226dd64148f1168d27cd7010e93c52a3953e3c47cb953227c951aa91103749d68d2662a2aca927e027f1061cd1a3edea4148fc3cd779879235de264265b6265a70b7887cc05d6890749cafb3f8548ef4fa35163e478ab474aa47ca65a61f71511b0175a4c1aa9124d5a2555e222fb34c478eb49c15520df054d8db1b4245d2b30fa1f5263fbe5563a41fd524dbacdb3451a07f41b6c47df2e511ae934ceb4cbdc4d8f7465067883ad029b1d69f8289b1ee93245561527d15f17083bcc7bc15368b07f4f836bccf74d86d55b451ad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b45 : PLift (Family 194 [rd 105,bl 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0xb0d111018170e1311 (Cut.rapid 240 0x1e2a9142284ab46bf42a48ebc60a1fef1078a1562e17ea5447cb138dc2748b32a47987d82a3a40dfa8b6ca948a8eb3dcf36c91d4444850d45c15e22149307f7ea54a970ab42cd32116990d6a94688b5688d2148b52884b8d2af51421b52a5786d1d275acc71a54f224ca52849542874a54f9488d9106e3126f754854926e1122eb14ae93dd16d513212a790f274a45013a852a3c9103ec154a8b6c8951f29123e997188aa548e9f2a10eb829f2993f875c142faaca12b41fe0e75a644cbe526e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b46 : PLift (Family 194 [rd 108,bl 105,bl 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xe1d180f12100c (Cut.rapid 240 0x284b17ea1440840a863a285c21f48582b9426c488894fc3cf227ca91ff1943d062243dcda9155875885a09bc7bc9517083578b33f9f542d5058bdc7a9e67bc3d06126e12c5e255ab4418879ef1d0fafd508779846f5586f82883548fd1ea7e86d3de328341516a520aa087f2a43fc14fa236415eea91ee3ae0aaf8b9051e67320af72448520a27dea7f688e91eaf343c7b8db7ac647abc4839035289f75c15168d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b47 : PLift (Family 194 [rd 87,bl 108,bl 105,bl 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x141615161f (Cut.rapid 240 0x2c4749e27586d916f146c147c9a27087188b58b850a46bf4405c208d44b6ce11a21fd32e378ab47b86b718834295a38d1af5162455c63a6123843eb8dfa28450b8cb1758611bca0aad0543deed514221d0b3a87c9b6284952069982c54399070b3f8828ff071e6eb083368fa20cd640cfef97b8951077c87d489364caacf10fd37a123e87d4ca841f53e215361f52a0d67d4cc15c6e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b48 : PLift (Family 194 [bl 87,bl 108,bl 105,bl 102,rd 91,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xd0d141a131813 (Cut.rapid 240 0x3d41fc9350b5449856be41f5423dd56d53f89907d1b556d53a88287d2b4d63fc04568f2931e2f745b947487aba4fe385122b5c61ded5202e114ae9206284fee37e88a86f3448b82a3471a54225b63e5c670ab5e228452a2c70a0a1ce167524ce3085a2afb6a9c22147d7c87d829fdca2344688d498ff151e2468e582c0446b8dd62b422d1af538c1fe0ad10fb52ba4528a58e8b33ae0a22df2e508b20e0a879f6212730868f1126f0da7f55b55eea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b49 : PLift (Family 194 [rd 70,rd 106,rd 87,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x17 (Cut.rapid 240 0xf70912a5ee751d64895221cf78a843a2dfae310e254e63789f3e843c5516d9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b50 : PLift (Family 194 [bl 70,rd 106,rd 87,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x131f201a171c (Cut.rapid 240 0x4d8b34ab64fd1ee852a4599d6254809626c9c69f879e45487b21c549fa9f828951c69f21c759fab18ca0c85a022156271842ac44fb8dd621c3e8eb0b21a3ec04438fae37286f264877b84d1d45d20e7d6c89f10e4a87b42a2c4f89f9b8ff8794f4ce467d08525563177ea84308fa45cde1b2913d83ba443acde955883fb943ea14839f2911b532085245c680be47b2cc6d43b4c1d221ddf153f8912143e9fc7580877c1c4ab4d091e6fd58881bbc3bc3c8ac9c509033f4fb0771877c547b0de2562e6d6c8378faf912a424419bd361f51e4c9b5eeab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b51 : PLift (Family 194 [rd 88,bl 106,rd 87,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xe1315 (Cut.rapid 240 0xeb364e120ef110a41ceb7888bbadb222d1b051c28aa0a4162e116e13450a27c419d26c9e2ff115749e30b4147f8837d8fb8bb84f34abf4789fa1bc792ac4aa0d0a3ace91f2df3643dd226cb6d1af5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b52 : PLift (Family 194 [rd 109,bl 88,bl 106,rd 87,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x140f100f (Cut.rapid 240 0x59912f1364859ee6cc343e5561e4ab166f14abd4438750711fce143becca264893c44cc14de214409b44c9f475508264fb153e43f9b48955b943ddf63c87522448a1c719129978ab42255a3a423d12f182889216f1166f77a89508f8b9f6f5415b28d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b53 : PLift (Family 194 [bl 109,bl 88,bl 106,rd 87,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x110f0e0d19131c16 (Cut.rapid 240 0x7b912e50f14a95a3ec71a85ca4683c5ca8938c4455a3c52a3f443bd51a1f47da360ad979a7c38c7ca360a2148d7e88520a37df28d7a8264fe404eb070ba891071f5c6225eef303e9d6160fe7d809c63f5eef972aac0de7f4c89f44851c2c41a7c40a1cea225013d444836a25ca7eaac3fa1d0a0d720e7dbf512ab0da3c61a3643c9f6897ea7c3f5127185d3f4891fa6d6ca1d2a3ec35a0c3a912f1101728e378a64265e2875687906f8a9fc2a60a21c8ba55fa890f33fc8745b8c116958fb869078bbf52a82b651ae1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b54 : PLift (Family 194 [rd 114,rd 79,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x19549 8 0xc15120a0d (Cut.rapid 240 0x40c6737ceb0f2a5089709f23ae0aad0f9759f419c809c6df7ca444487142db642df220c891d420e0ed90021f4f29370a8c2b8ce939be405ae26505838e320e93798f1454448793ac043c8a58291787b643ca4dc2404937ca2c2643ea0f056d8449f4519b5c228c7741c8594243b7c78b5df27f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b55 : PLift (Family 194 [bl 114,rd 79,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x100f0f11171204 (Cut.rapid 240 0x15a528404e346bd522df14a38dea415d6414951f6a57e8718fd70a54828757c9c2ad78a8c1c66dbd4718e375c151a3ccf90eb7d9e24060ae1568e90fb70bf4eb37d4aa9021d16f5468f31e6fd0fd709fc7fa8d2a234e108d6daa4589b620dc2a3083106fb3c56220dc246a2d5a1f7151ff1d11af510efd1fa3f51a7daa47fa8d4a1fa54a94952360ad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b56 : PLift (Family 194 [rd 82,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xe0a0c1418 (Cut.rapid 240 0x28c11af73bdb21c622db2ff20a365e6ef69a1c7e9a634c7da8c8b6c8d934dde2a4d30a91fa8b82b65ee8f07ea4da61faa32a5d224c779668511e3fd26a91fea310579a2db2d710a698589bc77598db22ca94783f50efb03abe50ed35184391ea32143783f5fed933aa556df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b57 : PLift (Family 194 [rd 86,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x34925 4 0x15 (Cut.rapid 240 0x364589564c86caacfeef1c2044a8d56ef0daf76ca1c0055251877a8d5628dc2254b11464aaadb2d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b58 : PLift (Family 194 [rd 71,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x19 (Cut.rapid 240 0x20a950d955962fd0b16c9a6f50d355932828d92c5fa2c4ab265eaef0d955846bd5b6f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b59 : PLift (Family 194 [rd 126,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x2c44a956ef1de384ab6c94687).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b60 : PLift (Family 194 [rd 74,bl 126,bl 67,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x20aab264eeef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b61 : PLift (Family 194 [rd 85,bl 74,bl 119,bl 126,bl 67,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b62 : PLift (Family 194 [rd 84,bl 85,bl 108,bl 74,bl 119,bl 126,bl 67,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b63 : PLift (Family 194 [rd 73,bl 84,bl 109,bl 85,bl 108,bl 74,bl 119,bl 126,bl 67,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b64 : PLift (Family 194 [bl 73,bl 120,bl 84,bl 109,bl 85,bl 108,bl 74,bl 119,bl 126,bl 67,bl 71,bl 122,bl 86,bl 107,bl 82,bl 111,bl 79,bl 114,bl 87,bl 106,bl 91,bl 102,bl 78,bl 115,bl 75,bl 118,bl 90,bl 103,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 92,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 194 (gapUnits 92 101) :=
  orientAll [90,75,78,91,87,79,82,86,71,126,74,85,84,73] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=103) (by decide) (branchFamily (i:=75) (by decide) b0.down (branchFamily (i:=87) (by decide) b1.down (branchFamily (i:=71) (by decide) b2.down (branchFamily (i:=85) (by decide) b3.down b4.down)))) (branchFamily (i:=115) (by decide) (branchFamily (i:=73) (by decide) b5.down (branchFamily (i:=75) (by decide) b6.down b7.down)) (branchFamily (i:=109) (by decide) (branchFamily (i:=87) (by decide) b8.down b9.down) (branchFamily (i:=106) (by decide) (branchFamily (i:=67) (by decide) b10.down (branchFamily (i:=107) (by decide) b11.down b12.down)) (branchFamily (i:=82) (by decide) b13.down (branchFamily (i:=85) (by decide) (branchFamily (i:=118) (by decide) b14.down b15.down) b16.down)))))),
    by decide, (branchFamily (i:=118) (by decide) (branchFamily (i:=79) (by decide) (branchFamily (i:=102) (by decide) b17.down (branchFamily (i:=120) (by decide) b18.down b19.down)) (branchFamily (i:=73) (by decide) b20.down (branchFamily (i:=91) (by decide) b21.down (branchFamily (i:=85) (by decide) b22.down b23.down)))) (branchFamily (i:=106) (by decide) (branchFamily (i:=108) (by decide) b24.down (branchFamily (i:=123) (by decide) b25.down (branchFamily (i:=113) (by decide) b26.down b27.down))) (branchFamily (i:=112) (by decide) (branchFamily (i:=78) (by decide) b28.down (branchFamily (i:=108) (by decide) b29.down b30.down)) (branchFamily (i:=115) (by decide) b31.down (branchFamily (i:=121) (by decide) (branchFamily (i:=82) (by decide) b32.down b33.down) (branchFamily (i:=91) (by decide) b34.down b35.down)))))),
    by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=82) (by decide) b36.down b37.down) (branchFamily (i:=91) (by decide) (branchFamily (i:=105) (by decide) b38.down b39.down) (branchFamily (i:=112) (by decide) b40.down (branchFamily (i:=109) (by decide) b41.down b42.down)))),
    by decide, (branchFamily (i:=102) (by decide) (branchFamily (i:=88) (by decide) b43.down b44.down) (branchFamily (i:=105) (by decide) b45.down (branchFamily (i:=108) (by decide) b46.down (branchFamily (i:=87) (by decide) b47.down b48.down)))),
    by decide, (branchFamily (i:=106) (by decide) (branchFamily (i:=70) (by decide) b49.down b50.down) (branchFamily (i:=88) (by decide) b51.down (branchFamily (i:=109) (by decide) b52.down b53.down))),
    by decide, (branchFamily (i:=114) (by decide) b54.down b55.down),
    by decide, b56.down,
    by decide, b57.down,
    by decide, b58.down,
    by decide, b59.down,
    by decide, b60.down,
    by decide, b61.down,
    by decide, b62.down,
    by decide, b63.down,
    b64.down⟩

end PackGap9

namespace PackGap10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 193 [rd 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0xc090f171a1016 (Cut.rapid 240 0x36c82b94488e98a9fc294d7010a53e483308fe12ed53abdc3e5b63e5de1eea574a2482897408ff5282e902a17cb64245ea245f23ddb2226971f2a1255ba20641a8491255e2284408d29572b3c74874a0d16106ef3a512478db0837bb74e90c641bbd423dce9112ef4d87799c834aac440474c2d4a5888f25daa4847eb6cb12563a11e4ac750120c4aab455a45f21f2368e552a3c569078ea543a902972260ae3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 193 [rd 82,bl 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a49524949 12 0x110f14160d090f0b0e0c (Cut.rapid 240 0x6c99a728cf1b2021e709678ef41db2971e6678b129d016688fbccff6c8cf405ca8b1362026cbbc6dbcc8594ee9394e64b858bcc748bc748e979cdc79c847999ef545c3c798b1415c642453cfdd21127b21c9b0016c9de749c68f278f338cef3a4e638d2e3d48f9b6f310e2c5feef3a5160e68772c0c42d123e4e953886ba5623a4f53e449d0f47bccff6c8ff71b4c1d51e4b8729226343844a44e53d881b944b9d4f34d87fc4c409fe47bcd161f222cea8f20ae335494a1a6ab3c6ebfd06f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 193 [rd 77,bl 82,bl 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xe10111515 (Cut.rapid 240 0x8f0893cbfc7f8b17783c99aef39c6c798b1739de7fa2c779b2226f9415c6971f20ce39a35123a879a2c7c9ce799cd630f08d23ef96c8e53e54e16c8e93c977184f25c8b4483aba480b8c74bccef58c0c4b916469311c7151c689828869a47f91e8d11e758888abfc8f588e33c42b9e247b350944c80bfdf229cb124c849d48085941a25aaf7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 193 [rd 102,bl 77,bl 82,bl 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x16140e (Cut.rapid 240 0x752363dd1e8d0f739c7bbbc40be526ad0799f28d6c8d349aac8e844b9e0a3c51a22c80a2469a1e8d1ce917ca9c478dd36ce7538f7364e73bd26b1089348f74687122493106d9408f339c82bdcea97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 193 [rd 72,bl 102,bl 77,bl 82,bl 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x101407 (Cut.rapid 240 0x23a751b69aa3a810f7838f64b99e8d0ff7e9ce77843c25ca484db11313789d222444a5c749e3131e2ff425eed51e2818e9878e9699eef9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 193 [bl 72,bl 102,bl 77,bl 82,bl 87,rd 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xc94924a49 10 0xe070e15170b150c (Cut.rapid 240 0x3ccb13a458a2ca105d2c552415428f1e677a4c3a8d633db6225d297162004b12ad1e5092a1fc7349849a04754b8931528b1e697899f44a8f74989523a79a9d16234418fe950f369a4c5495a8b3e83a8f13a54e8b2348f2363cda69320a748e93cd62a139bfc3dcea8095a3dde61e6a721a3e5e23cce6a12b4409aa9784853a2c7990177a5c44c0cd38e850bdc285bad37fa1c4a87f112679cd1a1ee8d548871cc799a54e0d98e9a47ba028d2052e0e6a710e9524d62f5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 193 [rd 88,rd 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x140d16 (Cut.rapid 240 0x103049bfcce3dceb2b0e67fa0c3e60677839c0dfe911ee3fcf9758893e6070122e8190d3bdce275b66a886a960a1270d27b037f8ff1cdf30f0578685714b037f93a435e21ac7547887b74419b4893e4e6f3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 193 [bl 88,rd 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x180a11070d1219 (Cut.rapid 240 0x2941d54a15c8f1fe73538a70ca754d9e43e4a53c91a1fcfa1f4eaa90930ff6bbb49d908831ae51889e210e7720c9b80a64769030fb0f1af312883b4a299908ff0eb0f1fe8314a274d2f315281b5e2248602264d50db0578a2410d979cf0105d399ae34a753246866a5c999ee81a6dda0c69d1fea76a9c429c9d468eb4c89d0e67fa9d4a1d6a70fa2ca7493225aa2247b7684788739a9c930e63f5fe6aa25f291).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 193 [rd 84,bl 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xe11101a0b (Cut.rapid 240 0x20c2344b9d4beeb112235fe235d61068d7a9cc1128f5887f4c91ad713243c83405f20e2896a841a648d1067588b344b91a0e68d2543acaa3ce127ba3d627d0ee4ca22174449d5aa0e6a7106931ee7f225f234c69a0c869fc8a8d3449f2730deeb1ed62911224b9012c51e09ed319c7e9cd12a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 193 [rd 74,bl 84,bl 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x194a4949 7 0x101e1b1810 (Cut.rapid 240 0x2745786112966945122bd4248be438ca30509b38ca226cc20d651106718837f98479bc5123dce28d0008e33498484c451219af335ce235d421fc41a243fbe43f9ec3fa5d22ed10635c83769267186d448f139487334d73fa64113093f55e1fc439153ebcc911fe837b8869fc31906af87848c35a606d438fef30fe8335c4488f3da46061fe2260b0f10e47bcc3da45d6b1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 193 [rd 59,bl 74,bl 84,bl 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x3524355249 8 0x120c0a090a07 (Cut.rapid 240 0x126224e70f1320027b4e92214a7113a529e4478a54eac44ea4448a64b62744e88358a948780155a24e70314e1a448b553a4cbac5393a4c922d3112395322247fbe5227f0b14d8529e4829c41b606b14e9123e4e54c8f91f2ed38d22af).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 193 [rd 109,bl 59,bl 74,bl 84,bl 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x1c0d10 (Cut.rapid 240 0x871065f0a12664e7f08d3e9221e6f144abc798873a9223cc833688321289244b2971365393a284fe7982fa6ca53a87f4187f15f1f4889d225af030e23e88d0673eac5360e6b14187325c2cabd130f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 193 [bl 109,bl 59,bl 74,bl 84,bl 69,rd 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0xe080a1211100e0e0c0c (Cut.rapid 240 0x3e8fe1a5122251a21d62f311221c4da2562d71361cd127511258a0c4d9424c90f3ac4cb35123dc86c3c40cfeaf4889b264892267f9d6a110620e1eb136be443c2fc0c734d8894192611248bb52e1cc4d94af710e49bac41abcc621c284e68f07575a1e9b0e63a88979a5c4ba4c509628336bbc1f43aa74a5388a53c8a51263eb5449be52224c7f4c84d8479cd4a7114a4d9e49113a992c90509b3d9d61e49152b54f9318469c4529114d9e43aa843f8934da64dae5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 193 [rd 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1119160c1418 (Cut.rapid 240 0xe6ed10e4d88f7595e2bd0f398174e6eb26c41abc4291e41a94daf90e6418734984190eaf318793dcb136bbc3cd325290910f0d768591ee8198daa1e5f2294266066d2667189b49a064f0fa6382b94212eb8187fbdcf13ae1a435de47505728af14a3e95e174e63533ce57ca044147d7f875415d66baa489842a065b1c6975290f25d360fe87c24e63cc89bc48ea1e8988186be55edb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 193 [rd 62,bl 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x3255 10 0xd101114080f0b16 (Cut.rapid 240 0x8b20629469235e6db059468976a94a4850d88bbc23d4a46897295aa294f2444d24144b8754db54e2e513615d4a348974483191aa711a1dd0ea510618cce9b25cc2f908f52898a023dd5a7a9851aa909e21cb613d1639952538279ec779b6734e83d0e69d498779d67cc347cb74438f989c04f54ba041270d7b9d67993121e49c35de10643d370d1264db75f21644ea043d91aa90023fcce41a2deab1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 193 [rd 86,bl 62,bl 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x3255 7 0x11121d1210 (Cut.rapid 240 0x1073d43c932eb3c44d88736c0c43de67fa2e1e49986a068b1ee6686d2250e234f209334912873dc369e622ef0f21fc7921d321e51ae50f13ce2625c388c31d44c8788b7bcc5363dcf3112f1578ef668ed1168d116997ab6c398997a9d61adae44486a659aa9036a1c35a2c2e9fd3219a591ad120e6990022348653a6cf2f9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 193 [rd 68,bl 86,bl 62,bl 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x11121c130915 (Cut.rapid 240 0x3cc79bd47f8cd19aa579a2e8b10e20c6a2c875478ee21d023b4f514acd45c0c415d61ad4a3d59aa923a44d9a928a725ca514a6690f1f1ac8f6e86b21e2c8d62651f2119b310b2817a8409aacd80be42c84ebacaf35841a9447a6caf7b8a53c8319ac8f4389723d9aef0f1928a58c881bb66220c7691b52965eadb0799eb17459058195226439a3443c74ed445ded7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 193 [rd 56,bl 68,bl 86,bl 62,bl 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xca549 7 0xb0e100f0b (Cut.rapid 240 0x7aa345886933516a91021a4f54588b0da45bd51aa70e57aa0208b7baa4e56ea64394ef1af03478fe3bcdb398009e2691ba7345a7457a1e7584f1cc6d81879c0d1621dde3dc57917193d5b61e5ca9b226578754d88b2050e3bd9a08394a05ea97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 193 [bl 56,bl 68,bl 86,bl 62,bl 80,rd 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x15130f140f1718 (Cut.rapid 240 0x1112a4b1204288cd78875a9d020e693588850a2792c536264f110e6b95e1de9766a041d536b132c342e843a047ca661a4e84ba059a2a49a12e812349d1f2cd23a2053aa52cc043486d235521168d0b29d215621ae771628308b41904439364788b419953229c6513a49897418a54796502f50f24c841a64851e46d132777c87b90e9914a79728751f241a64889e4b14583986141a6485548ff24c35a74870cd3fceb499dc4c9164ba0c528eb2ca3d02dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 193 [rd 84,rd 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x3524948349495 5 0x100f18 (Cut.rapid 240 0xad3fc2c4e6474d2f512a0030d588b121af97193d255ca6a8890ea7ea84ad3d5b69127a89a0a4a848a24434e68f58bac4691244e020d6811d48d5392111a95678004ee4492a7f23c33a0d62d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 193 [rd 68,bl 84,rd 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xd29249 10 0xa160706060d0c09 (Cut.rapid 240 0x2bc318013388357b5c7d8f36e9056b8f335dce8b0f33f848b3d2e44cfb45882c4cfb3cc7186739c2d5e38cf310e837b8911324bb3428abc33a6c99b5c8289158c4e1edb22643c8b7f8dd66867578ad75be48488f905899ea516d89b23a917188b7589d2028b6a91d0874eb5498c15af03136415ea7f95e7599a2bc82a2daeef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 193 [rd 76,bl 68,bl 84,rd 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a549249 6 0x120f0f15 (Cut.rapid 240 0xcf102002e71d6cf3bc341ddd607743b3dae415c7031c673bbc102e3569baf90dd2bc94bd5212e87ca16af3584a61688bd5ee2be0a43b9443dba3d4dd4d887b750621e43e16dd38942106e310e9d11a7556b6c20c877b8cf578d710ecf458fe20686b3dd695).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 193 [bl 76,bl 68,bl 84,rd 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4924920da5549 14 0x814090b180f0c0e1016 (Cut.rapid 240 0xcd3a8af478f533506970f943a9c374e29d13a49ab475a5221caf308870f6694ea54005aa1a5ce3559e1de06868cf7785d1ea8cbdc38a1dca3d43dab5b607b4ea043d87f848cf34bb52a434398871dc735388b49800802e70c6e33fab5f2910539264d8774e9961a435033be02136db7a8f96e841a6c67a443cc33a0dbaaf3ac819071ecb21ec8334a12d74aac433e0620421d03091ee697291919f0910635d0e69778832bc3aa6c1c8d2870e63dcf6911292e8873488740963096d841abc1cc7b6d87b4a8933dcc69116294a0456a1df2a1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 193 [rd 102,rd 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x160b120812 (Cut.rapid 240 0x33a9c75a4c295ba75c044187f4a9ba1fd5a99061498dd3ae02810eb5387d498fe910759961a808eb7a898b9c4db6ceb3e84d89b479f445a043fd06996eac4264c23b4e723edd9096218c7a9948f9ccff14a8f3552240843b744090eeb3560289).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 193 [rd 114,bl 102,rd 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x64949249 5 0x111513 (Cut.rapid 240 0x4b9cc00a121fe3a33dea873ac7babc3dd0175aa4206523ac485c6f5309da80a644b8eb8084994e5d1b68d7a8af3ad5a36c57bdcfa29ccf1fc8fb8d2a910fa21c7babc9b98a3a849d6a1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 193 [bl 114,bl 102,rd 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x64924a4a4324a492a32492495 11 0xa100b120e110d1116 (Cut.rapid 240 0x1ea830e6ad404418eb56a02990ce41a02b10d37a88b328011a6a51348546481bd5014495a07b55cc447bd5194352a9115e84856b6ccf8186375848a55a6a10ff88932548732bd4225c67a0cad40913212972bdfa44c84cbcff6984b9f44051e0d51622506a51622852e204c28709530a6caf7b8008fa3994aa90e69913639a8436ce68114a4d89b39ac61edd0ff4191156a022b5521843dd5a894050244c38c812a5eeff10287bad420050d2b48b1dc2a428a05eee33bc86bac89b6d22d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 193 [rd 88,bl 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0xc120e110d07100b0f (Cut.rapid 240 0x4dc342a5fa14a8180b8c26e1ae7152126810fa2ca2ca986bac88a028cbbc1d677cc4fa4c477c25123ae3225284b9cef3ae1a3ae022643faa4e7222eb1361cd3244b6deacd0af3dd037790d2071114309237196d90d1d6f51fe8945919107094abb4878275d7294647b9d63ace7174090f1370d1ee1cc9d23de7214592b06775c3420dfb2121f111fb194a8fd1368cbdc8cc3db61fe75bf47e9eef51eb211ef190ff459264cc0552dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 193 [rd 84,bl 88,bl 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x19292949 7 0x151611100f (Cut.rapid 240 0x39c225cefd3d482c64569fa3ddeb111b624c52a25cf0914a234f314eff75c0410145b5ceb4d47bc75020022f99af71ef09405321c70908ea3def211c623c8b20def0152b74829ae528cf2947514256c161233c20dea52bde22294529ac52cbcf721a52c1602e51de72871285d63de4214aef14af715aeb888408e2dd22448ab612d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 193 [rd 80,bl 84,bl 88,bl 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1951a494925 10 0x30a08110e0d0d0a (Cut.rapid 240 0x20636bbc9520684b6c759114062e4a8f7445b6dd111465de6db5433c00ab2f7348cf0029b206d729476bacf214af709eed4c89b20a859c67b87b41dda3cc41c0d9eaf35c7ba0aeb0ea5399e40dc620c36a3ce37ba963246479266021ac792f687474408eb1119ea519e99414398872560621c954bbb612e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 193 [bl 80,bl 84,bl 88,bl 124,bl 120,bl 108,bl 116,bl 104,rd 90,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xf120a0c0d0b0f0d07080b (Cut.rapid 240 0x1ce8b112db20e449d63d92e9508599e4f9386d9f4ad398ed8192ee50a7868772423c90ee556b5440852a2dce7788b768eb6685d14a792523c8ed84a1c73bddca1da90a2d031020b240b559aef44c0436c7a9b50d255da36dba0cf3dc6b579ae75ab475a54dd3d5ca0db35e62890db98a223ce4236d22f52b490c34951de435ce76b344462e3de1a3ddb6dd1ba19f3d20a9d4a4ed5692ae58483c82055e2b5d66b97a42438a57b8eb82b960299).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 193 [rd 117,rd 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xd255 11 0x90a1209090a13110f (Cut.rapid 240 0x42446c047c88d2865e6b25271a7a2229d33d0138e5e790e14e94e11b19679c695246475e648d03424fb6a871c5c67a030f7c90f21e8d88ba4465ba7d886c4447c65cef711a868a511e8d808752944b8f232a748d7488d11e29caa816e82d1d4850932f8e61fd5e9d0d68d508e31c6af4a846abc469328497c735690133ca711e869fc4453225d029d0fe0051e4f8973db8cfb05).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 193 [rd 87,bl 117,rd 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1d0f120d1812 (Cut.rapid 240 0xfb1c62861642ce33ee5e6b071528e33e8f31fccf38d1a0faf335440c453ae913a7a88d8087b329ba0fedd388719f6755088156840a84dd0feab38cfadb0d61f5b2678869c4689f47ea84ea2b47da346e88d7c9f4fe102a11027d4ec143f90b12f033cd9e1dc3f9843b8fe9920a88b44889f483c25c61dc3e9f67f4ea5411a4ecccf6458a111a2354247c3ce6206fb3f90b0c31141468b5430be506f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 193 [rd 107,bl 87,bl 117,rd 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xf0c0e (Cut.rapid 240 0x3a52620e36671064a8cf030f93c8f94a852c2dd2d320243cd624cf2235d26d9cc8187d7c8789a6e14e87cc3d26809b267a2c39cf11f6f94a90739c99bec59c3db63e5d27f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 193 [rd 82,bl 107,bl 87,bl 117,rd 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x14140f13 (Cut.rapid 240 0x3e42752f010616e9a212ecf38c80a74fa43ce30508321e97388f521e4592f013eb6c3b8fa79047c9ce64585b3652e1570134473878f5699ac2f8e63cd0b9f91647da681880bee4e1021cce29d87ba437881a5d9e71a543e91622c7347455c9c88bd51e266d138c1ccfad91d506f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 193 [bl 82,bl 107,bl 87,bl 117,rd 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x3692524832a949 14 0x18050e0f0c0b0f091114 (Cut.rapid 240 0x751ba2060a9d29c00401818ce4592ecf07cbf52ee30e74c85d829f27f09923c9d19e972d8a12b450a74458dc5b998a720a9d33e1e415fa284fe7308c9cef73a53243486ba5aa1f4958887da16e914edb21667a54869f2749e2004958cbde3a3a4db2561291101202991d2819a90b0ad1f502db948db3de3a0fa9521ef7888e9255f2f512e1fc47a3e3fbecef4bcd6214509d429cfb50a747d3c8a1344428be39ab43f94e6c99e33c7ea5d3a7d828a11ea41d2e7d0e6ad6d87f0fe8187b87a9c3487b3ea7412f2781b3d2ae1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 193 [rd 117,rd 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 13 0xa110a0109050c0a0b14100f (Cut.rapid 240 0xfb21287c8d1d21229d3f2922a7ba3284879809294641f8c64cc0562e7101408d94054a2033b14e458b33eca56225480c5532ff21e22c50a1445ac481234990de47a9602568949c72124e87a0f0d4fc1422d628ea1e34c3fc4c9338d3e56847912a521602e112194a2a44d0580921415b220b2741c8abfc94c3d4e11e3f8de8d2044493347a95ee0f53f9f562f31094152921270c553a4cd295390f2b48cbcdee3fdb207b84ab482a7dc643c45a7d6317).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 193 [rd 123,bl 117,rd 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0x130b140b0c0f09050c0c (Cut.rapid 240 0x5920cad0813561220da22054e2b51611e4b164832b5322147b11d39a3c4c9fc4a895309a2215328312a8b34bfc1ec8f1567f22c4ca3a22daa58a0cd20e24191ed514e812c441a6447a34e6f508f589014c88f7c8810fe9984868a2c7ca0dfe21e22d06b17a9f4878b12648d808469327322d5a0fa7323c3e9fc3e8d28b1126f79847ac430a3506af0e60d139c3d1e4b8893d83e9134496667404f3458511c5013442bb8c7fa2439ac48e9f2266167fb6506a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 193 [rd 105,bl 123,bl 117,rd 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xd2a4a49 7 0x12151f0a11 (Cut.rapid 240 0xfb41d0f0f57db54295f67ac2c22e006562be1b0f74858abdf64845393b0f7ac1489a2e2be0e45c58c1d1308f90a130b6b88287d89b64a70735787352ac61ef910d42d157488f206424a88aba48aa548ac85c27a839a255e4854a106a5106af58bcc41512415262025b1b5c608ba29245b1b47cc3d62264b1415b2ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 193 [rd 108,bl 105,bl 123,bl 117,rd 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x13130f (Cut.rapid 240 0x3cc589c62c60ef520e11a478fb052c5e6af1e27990f8593f20e89abc7a90b0f7cb5c718971063eabc40c3de6a50991f441a961e3d4f98d899578a50fa3d506b141516ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 193 [bl 108,bl 105,bl 123,bl 117,rd 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a524a529 16 0xb0a060512090a110b0d0d0f0e13 (Cut.rapid 240 0xff15acf4044f895415fee321e1fcbe1fc971068b12ef50cf45bfcd2113469627f212971628b3e90921e4188556b846d90f58bd4e614e731aa3e666216f987a367f10229c67a54d2204fa8b6b87f8f30033347d3a3fcf35899e3ce028b1e67199e3ce029752889274879e6cf1e7010a515a9541612688fae30f34a906b157bf45887f25c2028b7f9a5ea0ad83a5c7f8d28b1621fc970f7085894e1dccf0f0a719e6f266367f0f92a83bb3ca72749534a2dae4744cab4d71167fbcc7fa127a89d15a9929dc30f398469e6236027f2249d10f918f979b3c41ac484b8d5ef1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b40 : PLift (Family 193 [rd 117,rd 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x151b1015121315 (Cut.rapid 240 0x234a514e58c744789153837a3ca72cc343b8e32c4f7478750ea489954ef512235cf24696607346b3ce33b94ee90d74e909414978e837a3c9322c7da44244ea977488b94f1d1b44ba75ea24c8b0de9108b3aa5e1a710fd738914747dbf4ca3789d3c86b4b89f0e6751ead746a24578f78786f0f24692e692bcea3c5ae25cf148a543f87b14e2e3e48ec143d8e71720b253083cb3c3fa74f77d873538a733cf737a8467a0a7b90512182cccc212a469ec978b87f22ef77d88d538910f248c54f74584b9e612ad).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b41 : PLift (Family 193 [rd 123,bl 117,rd 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x6a925 7 0x100b0f110b (Cut.rapid 240 0x671130f20c4bab4509063c4d2ff08b23c68a34973989706d4ba0cbef50ea44e1e56906af0ab8ea1e2246f1d28b112fb1f6d141a94418e921b415590d738890da224eae9699090658eba5f61d24a9131d1a20063a6d78915434fd5091a0a2f1212fb33d5a91).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b42 : PLift (Family 193 [rd 105,bl 123,bl 117,rd 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x15 (Cut.rapid 240 0xa73fc5893afb13e2444f89556c25fee320ae70e657844ac522f108ac0d0f7094a578fb48ba4485c6495b242d0743d4ef5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b43 : PLift (Family 193 [bl 105,bl 123,bl 117,rd 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a9525 11 0x16120a0818170d1118 (Cut.rapid 240 0x3fc688e73bce13d45b87868c3ce639ce3384f53f8a5384f54b8f535c7fa0c39d6267a94739cc46a4516284f512e20da2e357bf42c52229c6b9231b3385f1a47da36d70fb8da12913f892921539a30f398fb123094b8731122256267a451612ab120ecf57bc42ad1b398fe14a671fc73878a520e8bbd52e11a3a507171ea6f57882bd4db1ea2b48d57bbc46bfd16d91ae2b5c207944b846b98666244245d2611be4a3d46bba62e2c448a5c4e9fdf63c44babca512e25d12e13d4002f16791291688d71c69f244892549d2b474a5e121f6225e2b11d2d91f678b3d1703).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b44 : PLift (Family 193 [rd 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x6924aa49 8 0x1015120f1a0d (Cut.rapid 240 0x1fe1c6831de78c755e9520a70891162af2367f91e0cecf5590571b852a00181a1e8d9167bbfd1afd1c6265221d6121eee73c5fe1d499578ff1c6af829031b68292afd70ab46c9ee39d623c46cc150a40cd31cef70d2f14a90334c39b6439dfef746bd4779c6384ef1054488d58ba4e38183a62a891e6749ceb11fe27e0ae3698f34547fbd43691a43dd21f48d799c7056c905435eea5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b45 : PLift (Family 193 [rd 82,rd 108,bl 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xe1110 (Cut.rapid 240 0x893e44b8f755c04879ee2adfee9202448971e6d33e90174c540dee95592efd1d27ba3249441a647fa2da620c359f52e5587d46bd422dea20c8b748831847b9bc8b44840ba437c04fb05).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b46 : PLift (Family 193 [bl 82,rd 108,bl 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x18040b1e141316 (Cut.rapid 240 0x1f4488e33e829c871b0de538fa6714ef71ae3ea2d0afd20a10682c6cf734d32458b1112a7468d311b053ebd4888a77f8a1708a70ea7d7e8990539adc2d32ac9711653a35ea2644cbd4258ea2c89f264be22c8d284aaeb2bce10754b9f60a9d1a64b9f2349323c43fe2b212e8e13d4495d6789eb2f0f9235d73d358992066f34ca11e243df23e5ea9723626246879e2e11f278abc3c51af56d84c90a3ac34fd232699e3253d5eead).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b47 : PLift (Family 193 [rd 86,rd 112,bl 108,bl 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xc924949 5 0x181413 (Cut.rapid 240 0x2264abf44ac0c5389367a024b8a77386b1c71350bac009fa1ce4a12b1f498994e9097183f8f6399943d96c819bd4ef10ba898f53591d14f0d4ab4c738ff1a69d24e3e539033acaf34dc6678a125c93a3649dd687b4e0305).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b48 : PLift (Family 193 [bl 86,rd 112,bl 108,bl 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x354924a192525283492a9 15 0x80e0913090a1209060c131410 (Cut.rapid 240 0xa72627d11689227012843f84580157bc56221ef16790734d4e7184499c8321a4b1f471a1aaf82834a9c7388f41ac47d95614d2ecf38c40cfb678835890571abdfa951e2448891f66240d427490f8084b8851d5a67d0fa3a90aa11ae9586873885558654b9f44bba4008518a8fb404ca42a247d9563cd2e9507f43d4e3ea85fa0ea952248183fabcea40ccea11130182a74225a627495206275a675a250182895163031ce4bbacd386841ba420d163cd2e7d1ce6788371a54378017d873739061227355a25faa50e34b85387f58bee0638c9d788e31124292a0d65f3ea9da6f5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b49 : PLift (Family 193 [bl 112,bl 108,bl 104,bl 106,bl 110,bl 114,rd 84,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x6a4a5 4 0xb12 (Cut.rapid 240 0x39c8188b7583eabdfa7aa34244af869fa9508f1dd1a69a740e7033dd1a4248cbdd062067b8017ea0c87b9c8d45882c35a6a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b50 : PLift (Family 193 [rd 105,rd 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x111b10 (Cut.rapid 240 0x1e2b307f7d932264fa9f10d7fa2c71901739d678b54308957d84f9e4fa4c8772b4951f47145b844f9664acad4592a1946e964599a4990da793b8af07b38a7c8b15e48a543fcfe48ace32ed087d252b5989f8b8778683f9b43e9ecb329606e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b51 : PLift (Family 193 [bl 105,rd 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x11141810120c0d (Cut.rapid 240 0x3b43ed421f44abedbafd09550c244348ca55ce5091907f7da85aa2844a8794fb9dda20621c849fd2a40966a109b45a35d20feb30fa3b47d2664e8aa7c3fcc23fce627d0f8aa2dbaeb06da02a16a88187f1cd668d10336966a17492107b8ca543f90f39acc7d8ff21a9b2d8732391a8b6ebdc818dd3a53330875b5434b8481ba5f621a5b1e4a18489540cb37689f2b439acd3215a1dc9b7496cdd23516f1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b52 : PLift (Family 193 [rd 80,rd 106,bl 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x110715 (Cut.rapid 240 0xaf3dc3b6563de2e951e2184319f4fb75bbc698879fdd6b310f78b6c758788cf75c94a6254c23e88f7d8b376c0c3ecd23c8414e681b5c8bb8429a6c81abceb8c887a06d726c829337dbadd2e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b53 : PLift (Family 193 [bl 80,rd 106,bl 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0x181010170e0b0d0a100f (Cut.rapid 240 0x4ba1edb40c3cbbc7fb4c558ab34e02910d353a7235caf26c878c8cf3485996c9784877202710b2ad05b3f85b3485b84a55223b5591f6690957da4420e914ac24f21e4b30e61e4fe4888b87b6cef1230344bc408b90b4c53bc47d92ee58c84bb9612116538d37dc65094092216cab25c28a32d312af11e2dd348ab13e97448f112a891173ed2a44c647db75013cb844b91626c918185589f4bc0d5e3ec8d2127d9e43aa1e1f53e977588b1f7037b8b3202405231708b70855a252303698971168d20426c459dd1a910fa1f5ae758eb849e5cae9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b54 : PLift (Family 193 [rd 86,bl 106,bl 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xca52525 9 0x110c1320121414 (Cut.rapid 240 0x4241073cbb5221ed1141502f110e465da1e45182843c2502a11d621de239c39aac43a5c7592e7984a642ccdb50857c0459c2443bc532dd042a7c39acdba40533738810feb35088288935a7c82acc954b8fb102a10f697578810010652a2ce0b0914282a2482a65e20fb4b9022ad2250c650903ec3c3e9fd56509ce1ac27a1c7f4b9a41fd5609e874ba65ca0ed44881358f52ec844a61b1311622c818c8731f53240c31c85130504b9ec7734a55a6e1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b55 : PLift (Family 193 [bl 86,bl 106,bl 88,rd 78,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0xf11130b0d (Cut.rapid 240 0x40d090e225cf2e520a4bbac1e4e23e87ea4479205d20d68b1fa9f44b4c21e7b9d70110f7b9d63adcb094c81c4794fb4c4fbadc20fb909fa87b4c8688159bdc4bbac40b95d23ad0945c75a12951e21cdeedb0e1788e1699d6b31020eb40c260a88b9542dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b56 : PLift (Family 193 [rd 120,rd 104,rd 87,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x100c1d (Cut.rapid 240 0x3b433d0a3ab544490a43dba990f97e887a647bb5441be5ba38ccf8e8691d483a7c44a0c67a45da9512a2447f7c8798287b9846b1227f6a8e3408391364b96449216793a82a9ac2a9d46e9fd32ad).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b57 : PLift (Family 193 [rd 126,bl 120,rd 104,rd 87,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xe0f19 (Cut.rapid 240 0x830fadd1ba42a7c3ddaa0eaed0ea4f906b142a843f891768d33756234c811da85aad121d49120d9e0d644a0c428834ba7c448e13c9d444a45c6951c21f2a137488b4d05718829f6699e5daad).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b58 : PLift (Family 193 [bl 126,bl 120,rd 104,rd 87,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4aa19254a41aa5 8 0x171313141310 (Cut.rapid 240 0xd5294ad0ad36c544c8ed569e4829c277897719053edda850e35295a33dea6a883075a0aac004ca2655647bedda9114a1a55a20cad0ea2950656c54da106952b4f21df0f1f2ad00277919719da83428fb07b7d8758cbb522f70ed4a8ed569153684a95b153c8e30b19cbb50a10e1ecfe294c2448eaed48b4c508ef23ae33740dc4971841bddba851ee20dc66d2454a38c749de7b91d71c14d53d48f8017bb752a3bc6e87982b8d5b09).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b59 : PLift (Family 193 [rd 88,bl 104,rd 87,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x140e0e0a160b0f (Cut.rapid 240 0x8d0837ea5439882a0e1220c419b5fa34d22a50509b442c343ecd344942fd528eb424f1106fd4ab8410b2d1fb3750884a560a40cfd7d89106542a7c7f88586a55a627c83a55e2ed21e2560a0f2853f5421d29f11976a55a626c215069f28483a55e2d51f67b8f21e62a07545a6c38d123ea7c4784f3ec9213cda957e8db1368b27c4590f30a55e2dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b60 : PLift (Family 193 [bl 88,bl 104,rd 87,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x13110d0e101b170f (Cut.rapid 240 0x2030d20244c548aa421d2fb48890a55a6485d627c9584bb4679420577da7d12fd0e3106f7368850eb093f5b61db0d3fc76bc4e34f8f13dc84b8d2a1ee8506b50912fd09f428e33c8db30c254add07cc25323e5421124cb6cf9788819a685097759a69112a40d9e71c2448912fd12a1fe819b6897683e4fe9971bc5c2ad0359e5d20f2e333dc22544192acf4884a902f13843fa455a19e29c5c3ddfa789bc8a90a1fc75489fa7d1e24f9b67793345c429f5f2612064050a489fa226db78bb542d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b61 : PLift (Family 193 [rd 75,bl 87,bl 105,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0xd549 6 0x90b1013 (Cut.rapid 240 0x9b354768914c88e80176a6d2ad1093bb5224d89b6e8896a88b10f0324c4ab8c4abb5c2ad19e3bdc61da71a543facc49a7c4a93ea56e89127cb30a167a95aa12acf166dd0f13cb555aeb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b62 : PLift (Family 193 [bl 75,bl 117,bl 87,bl 105,bl 78,bl 114,bl 84,bl 108,bl 90,bl 102,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 91,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 193 (gapUnits 91 101) :=
  orientAll [90,84,78,87,75] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=104) (by decide) (branchFamily (i:=87) (by decide) b0.down (branchFamily (i:=82) (by decide) b1.down (branchFamily (i:=77) (by decide) b2.down (branchFamily (i:=102) (by decide) b3.down (branchFamily (i:=72) (by decide) b4.down b5.down))))) (branchFamily (i:=116) (by decide) (branchFamily (i:=69) (by decide) (branchFamily (i:=88) (by decide) b6.down b7.down) (branchFamily (i:=84) (by decide) b8.down (branchFamily (i:=74) (by decide) b9.down (branchFamily (i:=59) (by decide) b10.down (branchFamily (i:=109) (by decide) b11.down b12.down))))) (branchFamily (i:=108) (by decide) (branchFamily (i:=80) (by decide) b13.down (branchFamily (i:=62) (by decide) b14.down (branchFamily (i:=86) (by decide) b15.down (branchFamily (i:=68) (by decide) b16.down (branchFamily (i:=56) (by decide) b17.down b18.down))))) (branchFamily (i:=120) (by decide) (branchFamily (i:=84) (by decide) b19.down (branchFamily (i:=68) (by decide) b20.down (branchFamily (i:=76) (by decide) b21.down b22.down))) (branchFamily (i:=124) (by decide) (branchFamily (i:=102) (by decide) b23.down (branchFamily (i:=114) (by decide) b24.down b25.down)) (branchFamily (i:=88) (by decide) b26.down (branchFamily (i:=84) (by decide) b27.down (branchFamily (i:=80) (by decide) b28.down b29.down)))))))),
    by decide, (branchFamily (i:=114) (by decide) (branchFamily (i:=117) (by decide) b30.down (branchFamily (i:=87) (by decide) b31.down (branchFamily (i:=107) (by decide) b32.down (branchFamily (i:=82) (by decide) b33.down b34.down)))) (branchFamily (i:=110) (by decide) (branchFamily (i:=117) (by decide) b35.down (branchFamily (i:=123) (by decide) b36.down (branchFamily (i:=105) (by decide) b37.down (branchFamily (i:=108) (by decide) b38.down b39.down)))) (branchFamily (i:=106) (by decide) (branchFamily (i:=117) (by decide) b40.down (branchFamily (i:=123) (by decide) b41.down (branchFamily (i:=105) (by decide) b42.down b43.down))) (branchFamily (i:=104) (by decide) b44.down (branchFamily (i:=108) (by decide) (branchFamily (i:=82) (by decide) b45.down b46.down) (branchFamily (i:=112) (by decide) (branchFamily (i:=86) (by decide) b47.down b48.down) b49.down)))))),
    by decide, (branchFamily (i:=88) (by decide) (branchFamily (i:=105) (by decide) b50.down b51.down) (branchFamily (i:=106) (by decide) (branchFamily (i:=80) (by decide) b52.down b53.down) (branchFamily (i:=86) (by decide) b54.down b55.down))),
    by decide, (branchFamily (i:=104) (by decide) (branchFamily (i:=120) (by decide) b56.down (branchFamily (i:=126) (by decide) b57.down b58.down)) (branchFamily (i:=88) (by decide) b59.down b60.down)),
    by decide, b61.down,
    b62.down⟩

end PackGap10

namespace PackGap11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 192 [rd 109,rd 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x130d0d0b (Cut.rapid 240 0x3a4789dc7489d789ec3c5424a9cc11aaf3dcee2247ba54de39aac379033d83dbc4fea7077c255e1bc837b819e46f187837ba41fd12f181a6c7790d6a9ba7a8f7768549f43b90f33a25e21fc3fc3dd2a3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 192 [rd 84,bl 109,rd 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xd081713 (Cut.rapid 240 0x21478a24aeff0853bb9ccf039b3c6e9bd223c4e93d51a1cd2a1e27f9cc7b9bd12a706e95c2d9bdfe3c4869cdce1eed91ee818e6f167886bac9bbdde68f0f73d46f8583f9d4399a66f206225ee6995dfe12386bc5ce1ee7f79a6c6a87d1e70d789d248c897a82b8de3bbddbaab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 192 [bl 84,bl 109,rd 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 15 0xa080e0b0b11100c06060b070912 (Cut.rapid 240 0x2741fdfea319e4391a44a9c0ae7f799fe9b15e1cd36518ed69878b3c789d28f28c9b819dc538ab11ae73fccf518a3478eb1e6dd146ed146f58b8f11fea310b6ea9c6ea3e068108799c76a8499318f3578873fc21c7736912e721a7b8811f4897890d205b2cf5187f0ce3c4fee7206418ed699bc6a98c219dc3f8f1439b5360ee1de625f11e3bc546d33c8955bbc75a2a8690b7a90d445ba3bc3493244c846f9d6225ef1111f097689398c7f2568d3bc40d0d79a6de23ac7b08379abc44a9c869deab2123fe2e77896bfe0640ceb86a6dd295).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 192 [rd 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x100f120a0d0d100917 (Cut.rapid 240 0x19af93d4899138aa1af10f6fd11a4a8f74489b1f28d1ea3dde21bdfa892cc747f8df7c9e277884a54899c88d2127e9e2892563a6721a4344e912fd689aa6c89b0fad9112cd7c8896e88d11a3b8ce89789d47b8d57786e9ddf23742ca543ba25e20853b92c294ee597484dbc43f90a28d122251ae933c3c44889768596a890bdcfd6e83f8f6670fe37a9c38cc67774a442328b142449fc449edee22e2e25416d2a7f1129b338348f2368ea38a2c7f1277d9ed4ef3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 192 [rd 121,bl 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x3492a9 8 0xe0a111008 (Cut.rapid 240 0x106e91367891e718e336be4465aa295ba81a2e374e37c88d0ae9b1c61a8b21a20e8cb560634cd98b9f2811c645443a2eeb3e5d21b5b2112479cc830a7319fc0064e1c6326987d7ea1dba9508f33a2e20e0e1b50eef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 192 [rd 103,bl 121,bl 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x140e13 (Cut.rapid 240 0x44bf40fa957eb8c388878c9faeb0713f481c65d6d50837590f0c2837b84e92a837ab6440dea50c879fdf6287197b9f2344f9255fadd0eb3e446c35021d66ec0cf914f0d4588d06f719d66311a75a0d2af1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 192 [rd 139,bl 103,bl 121,bl 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a492a5 9 0x120810080714 (Cut.rapid 240 0x37c7b9f277843a044da3d0d24641bfdd6d12325582cc64d175b5477831a0dead904cbddaa26c4d9124c9224ab4df2dd1fe3fcce40e1e40c8b80846bfd063fd22e9095474ce18d0609b81ba43bb4c0061a4a9ea40dba40dd2634884db74df0c640b4e02ed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 192 [rd 127,bl 139,bl 103,bl 121,bl 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x12110e160c19 (Cut.rapid 240 0xe30836e8f590a54748d36e843bad023a443b752a3642bb7443ba5170d1aa7888b2548cbc44ac45ba1dc2350e830f69143dd30306c9ec874590224443a0c3750e674a83f887698ab7eb74818837eba4eef90ce3a4ee404ae558d912ad323e85a0d0eef09539916164671d5360ea8f258de2747b8ee9b3d86f88b759de7519d01439562743aa0a6f1ec4eaac778717ba1d06d1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 192 [bl 127,bl 139,bl 103,bl 121,bl 109,rd 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x10110f110f0d0c (Cut.rapid 240 0x10737c7c8d11a6f921aed979ec6a841bbdda106f7106ef7c8d53b4f997868bbc345def91deed91a1c688e977883a46ef6a820d2b0343441a02ef7690f26eef12b07037a45ba1f4419ddd2f77caac83852ba481087749b6060dad94a8e321e7ab643ba3e2adee4561ee97c8f537c80b8ce9689470a352bdc3baac1b4d5418a531a1ddf0b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 192 [rd 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x90b10080c0c (Cut.rapid 240 0xa91eaf921adb1ce719d6435b6f10a986b5422e023e5ea1661a3acf94abb4818ff33d161131110f799037fc652a1fef11fb196d87fbc479c055210f031fef70c70f10d2ad9a38e3ad37cb747fa2e3fe1a1be0644cf53acff7c87fb7db6e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 192 [rd 121,bl 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xd254925 9 0x16060b0e070e (Cut.rapid 240 0x9b3d5091fc688dd345093c5163fc9c2949e3e4c68b8529364f21a631eb17338fe3e5170f10e18c4099c8b52bdc33e127fc0c4352752a12d310e2148d0013d8553585539a3da22350233c8f4a952111869e31f1528f0f581a1b0f09b86bfc46b3d16eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 192 [rd 135,bl 121,bl 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x19180e080b (Cut.rapid 240 0xf1126eb156e90eb8bb54789eb0b09b14a8d6887a9cc3fa6d52424eb4a86314a591d516e711a1dd2b1473f54886b752a1121d67e224ee736884d8a94999c749cca38b8ab81882bc47a8e9819237195ce71ba9345bfc448f14692a424eb232f545b3c3acfa12631a259a1dc46a2c6e98d4a22d36f9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 192 [rd 128,bl 135,bl 121,bl 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x110e (Cut.rapid 240 0x1ba3b47eba517171d6788cf3b8eb1d2ff33d170d1d3030d36e8ff7487fb7ceb66be426dc642cff6f9ce11643bfc8c9fa46b3dd6d1216739fe1f59ea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 192 [rd 58,bl 128,bl 135,bl 121,bl 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x192495249 6 0x100d09 (Cut.rapid 240 0x2128911f0d0ff1fe4dbe5be3ddc63dd09738014250d3e4e71facf75b446884493645b45d6d50f7688f76d8ff8188711ecd0fa9b7cb74375b686bc437db640dfe40e8ee9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 192 [bl 58,bl 128,bl 135,bl 121,bl 72,rd 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1e100b141514 (Cut.rapid 240 0xdb3ac938d1254a975bfccf0fd1fe8f68b7c3fd524a9b6f71be3c486bb536528318f68922c559e28d1ce8f66851bf47cbdd031dadf3c5fe3fd291fe5145d0533dd63fcf709b6c9ba66be48cbb47fbc47c99eeb8e9648b9177b9d66f8f11d646dba78ca48dc5c719d7052adfe2947cbad9e36d0737ceb1c60dae93c5461fad136dbe25446b45d6ff9c86d957071b6f71f27a9d71707d6db7c3acf53762e37e0a374d155bfc3d5e275b3e3a67).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 192 [rd 115,rd 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x192a9 11 0x5040f08140e0a0f (Cut.rapid 240 0x49d1b3dc91c3c44a042949b86a2c1d47aa1301518e9294f5112cd87bbc48a544494a21f0d6a90d7899a6eaa4528751ff016f8548a939a961e1e68a8f352c150d668730fe7bbcc44c3e12d1075246361d5015184da45ee3fc7fc05be0028a8a999bd61ef910d405524a8848a986bcc1e51a4d87954c05a2eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 192 [rd 103,bl 115,rd 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x1111160a (Cut.rapid 240 0x3dc33a1c7ba9481b8c7f94adf09181909122fd718a979b541f5ee21dde1cde6d91fa3fe0611d8ca94808a98ca45eedd03b9cdfe84bc4458f91f3036e87d1171d20628d021cd1683206f36cbd48ca1a7a8812a5aa19c31a1de220c2a61af310e54c05a2eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 192 [rd 111,bl 103,bl 115,rd 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xd495 8 0x10080f0b14 (Cut.rapid 240 0xdd07baa5ba911d2a5067779b2788a9126ef669a3050dd126675492a1262b0b64995c412461fd271d68bfc404917792aed0a585956126cd21eeb0ee18cce18cea9b2462e244671eed11ee812543d926777f84b0013199c752450ef9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 192 [rd 119,bl 111,bl 103,bl 115,rd 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x3495234925 7 0x715110e (Cut.rapid 240 0x879897c7f8d12fc547f8d1438d166be4146ff6a83a91a9b0ce7f9f48768887002f338cd566a24438877b88b9bc2ca4c418ea873fd463ccce18d16a500149863438876a8cd21c74a4e0a15ce324dfeeb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 192 [bl 119,bl 111,bl 103,bl 115,rd 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xc926a4a40d2a495 16 0x6070b0f100707040d0d0a1215 (Cut.rapid 240 0x689cc548dd68c6c6e8cf0f02bba42bb7552a30e9374e3379170e6265c7273da2c004439ec89116f9002a574884a94893e5c620c39a64ab057459d48cbcc4aa1dbb030a92543ab44ae22e4e24cce3cc7b102938b90eeb1d26e8ed3761a409162452a3a41c506dd1d70512226dbb0b09b6eb55523344d877528fd489373e88343ba420d9a4050edd7c91719af91bb0b21e498dd21d06ff688dd1d6465ba811d23a5d620400a947d6eaa45290d375191a8e33a64e88a2c6ea544450d21b197588b52b45e6f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 192 [rd 103,bl 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x110f0f (Cut.rapid 240 0x1eedd44a944591211a7eb4506eb0be3c4de3447cb64f1339f422cfa19cf1448590d28b20506f50713a87180877b45068704abc4419a5fe44d093e84697c7312a7d7a8f50e63fb7522ab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 192 [rd 67,bl 103,bl 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a4a491a492525 17 0xb0a0407040f0c0e0713100c0b0a (Cut.rapid 240 0x3a4771a66e956375268107d499033cd368b10640dba3cdb269a544d926d11d23a4ee24c6c9baa340916146dd156e97c8e91e6749b23cda6ab4a947404869fef30279b46741a4c6aa8da2f70a326d163c52a24ca326df20fe558eb4dbcc75c05a2e7050a044d9ddf24a84d87d5599c7568b7c1de4e7b9be20c005063a5e680b4cdf106eb2787d2451612c79a8425a54fe3a436a24ce002d30e7498956999c345a6751aa831a7011aaf34d87487d1a2899ca3a670da750cd6ac0483519031fe8e922d328d56ef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 192 [rd 111,bl 67,bl 103,bl 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4924a49034955 13 0xb0512090c050f0e1115 (Cut.rapid 240 0x3e9643ec0444a44202f93e9fc005f2549a23b5b6778ef508ff1fe734a99c2c8f9152a5808f9489dc4288124c25a14fa1cef51526dbfcfe0a5499645299a753ba8c4887d3f8ceab1461d4911222711e2e36e0e7b8733c5ce1fe1e51d49b44448ab3eaa41bd121bd1a1bcfa3da547e8897690f748f578b6cce1570b1a2ff3e468b9c4e873559e2db3f84a895346aa25662470e77a9a2591ba789b224c733c448b8df27d0a51eaf987a02002f91ecdd48ba4ee9b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 192 [rd 115,bl 111,bl 67,bl 103,bl 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a4694928c8694a4a5 13 0xf060a0c0704080a080c (Cut.rapid 240 0x409423ea8c23486b4c78a8c2c9ce1e112a9808d13a83eaa444a55223c5169b000a2c7fbdcd348a0221af1002dd3361e1122cc3d0114a3759a755190143d561d50111641da6910a5749bb0f4d9dc3e4fa3347d1c489558011cc002dd3c5fe34475849f4f50eacd5187512a9112a779f2788f9668a3688736ec3c7c9a254c0477bcd367f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 192 [bl 115,bl 111,bl 67,bl 103,bl 71,bl 83,bl 87,bl 107,rd 88,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x19249232494929 12 0x90a0f10070710050f0000 (Cut.rapid 240 0x13d4cd2446e8ff7c9f46d8db7aa8c37522224faab0ae0046ea5474aa4d10caf949956254d17986e88316ca4379446aa64751e2f30fa44aadb69b0756d8893186d9fe698ff35662590c70d1f449db67fba53614a3fdd24359a6707d3a536185222259ad34987d26d563d4414deff19a93112ab0836d90f415264dd077987ab64e90eed11f2d355a6cfeef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 192 [rd 87,rd 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1d1b (Cut.rapid 240 0x8907b4e91281112a507144a2225c89408895284bb8c893ab6c408e3528ea38c729a4968e53ea3aa51d51305079478e34a87f4890b1bad322a8fbf512f90ea3bcfe12e83a45c6394f10f2ef3a53ad5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 192 [rd 127,bl 87,rd 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x110e1016 (Cut.rapid 240 0x3a53a26c954981e4ce9337b7c1dda614ad90be52a4cce8f13a8190169a1c1b643c74ea11e751a62226e0a408877c844b9c87469fc788e91667f1d2738d873878918184a9ec49a1c599fc448892a93a73102670ad829157c9e5bea7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 192 [rd 115,bl 127,bl 87,rd 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a94a48354925 7 0x1a181814 (Cut.rapid 240 0x4e9c6274e312301469522748919a753893677a5c6f8931ada623e83a16df2164dc3ce6a70972f80054aa3136d37787d13af5334a526e1e770e65190114a49c2dbe2130169a1c1e54e10e66a04794989728cd34483cb7c1b61266b4cea8f0751743ac4cfa11200503094385d126693e48d205ea35483a34751ba813e5221e44262a5d0f2f94d8752168d126813e59a7f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 192 [bl 115,bl 127,bl 87,rd 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a9525 9 0xf161315130f (Cut.rapid 240 0xcd6cbcc2953adb20ae31b61f4cd71c1c818f32f8f33791e3e4f38f81accd4b8e66997c6f47c7a99a7f8383a54b05354f987a9c29c4bc05ea1d31525c894d8a72254a3c4fd3d5b60fe45d261d54ecd3d453a94538758ba6c2a8931fcce26cf269a1df2df0895285722b073f851c5d1e26c00327518e6a53b87ea12e310184bccd51ea84be48aa03054b8a31f2df40c8ea0a7cb4d0eef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 192 [rd 107,rd 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x15 (Cut.rapid 240 0x831ddaa30bdc85a027507bb7502394f1468f16aa2440906468752048d44846a5de6d9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 192 [bl 107,rd 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0xc0d11150d130f0d1013 (Cut.rapid 240 0xf51127d0897c8896aa446ea6c1f29b3d4feef1127187719db2364d57783e88d668dd52bcd050fa3952266be438886c75366688948b55ee8f03aba501499123742059a931f2e314689478f11224dba46a9324089b7cb747cbd46e9d2cd3fb9c828d90c6f77f9ce0faf707d66c14db3fcde3d47ba449b2a23c9050faf97bb34fe12af51f29107d468f925526cd294528ea9b33b7c49c7bc4d22202dd3a4414eed95290b404e33640a6f989bdd3622444b74448eae94061222487b8c48bdd0120ad97a8931e6d938c489e6f70df7cc059a97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 192 [rd 64,rd 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x110e11 (Cut.rapid 240 0xa53344787ca243f9c50ef7039a24dd4054a7aa9c414f97ab7c2250e25cf97a94aef1126f877a951e4354e2548943bfc2c8973287b25ce24a88d3e47abb512af047bec46bbc599130b76917434ef7f9e6d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 192 [rd 56,bl 64,rd 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x160f (Cut.rapid 240 0x7ba5c46a1c08d47bfe067710f11ad782843bfcdf0ae8591a21cf6d776a547f82f9cc9b21dda6abbc265ae3dcef43acc26d4e43d2e57857a350edb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 192 [bl 56,bl 64,rd 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x140a1515150c121515 (Cut.rapid 240 0x1ba164daa5136852346689713643be48a444ba46a541852e5287f1de874e8f915aef4291a3fc21e62309e2f91e6235ae77c452a690fe12acd4787b2555e4b8972bc7cbbcff3b8e52cc1dcda3da55ae9921a0be3bd4a772cdd21ca23c821dc8f2c945ea185114a87f29c875689514aef2cdae3bcf91aab3809e443d4e11aa51668712a1fdb69b7b821df26da6dbe12e9b11e3e4eea52121e68f8ea1dde1fc77a3c529dc4a9f2a70da877f895101829dae50da4a8ff3bbe4264fe0b27746b6d5e414849fe445e6ef2164060ae52cdae89).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 192 [rd 72,rd 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xca4a5 6 0xf140e (Cut.rapid 240 0x23c20a9caf0fe2cbbc14e636a9f2e515e37d0e3f8e34b90353b6c3fd0e478df19c105fe7353885bb4859d4669ea8d4b8ff3facc2e8008dd44bdce329df21bc7b1443d975da95).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 192 [bl 72,rd 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0xb0f11131e0e0e1311 (Cut.rapid 240 0x14a318a53bbbc37caf46b6c3dcff46acc1760a469da9511a14a59778a735dca13aaf0fee71068735ca76d85397c21d4e49a94ee3b419caf7c9447b4a8d31fe6bb7c7f11af7599e41851e3f87f0be1cd4aef3b84abdd1709d879ca809dd5e1dd2e07b84bb417c97779ca25d67013dc3ba75ae991de4a90f6d9ca21e7b8df3ddcb3152a2639488bbe1221e79b9cf77a8a737c3f8874abddfe1017c9dc235062361e21de6951e687b6c88b955e246771be3f50b4bacc7ea5425cf76ab94578fd87b6dae89).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 192 [rd 68,rd 120,bl 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xd520d292529 8 0xe0a0c1110 (Cut.rapid 240 0xdb41c3960e87a9c1fc46b6d0e0b27f23d36f705f438a33e51e3fb9c394db4d9eadf1364890539c00b550eef1ee1fc3fa9c538fef76dbfc37c46bdd66414ed7292709e004be37a5ca30def743db628cf777b5c445ca7c84c8eadd0fe7d102fd0feed0e33ba35b6af).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 192 [bl 68,rd 120,bl 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xe1118101112 (Cut.rapid 240 0xe514ed71baff3cc7b87f53b6c7f88d6b95eed0fe1f4f54ba0e59b9c334ed4a8a712ee33e8a76e83fa1d5af9083b9dca778a748c3e95a234b31525c7f9eedd6d8811ce8d1a43de32ed59881444ed4a87392aed12e73b8c879fea71114a8ef3e88156bddf2910af26e1a36c9d7a8f52686b98d0b1fc7b9ae9b6e8359eeb30ee4bb6ce21fc66a5cd756876abd2a99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 192 [rd 72,rd 124,bl 120,bl 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x34948ca495 7 0xf130f0f (Cut.rapid 240 0x953362e838e53f89533b7c8f22eaf0ed334fee71ca6d99a38d2a9715a4a89534d12870e536e363960615ae58783fcf2ed334e56f8ed69a9c698894041fe26ad15e7d72800a247d2b5aa2559a42c0088f31c644391947b4c9b0c6408ff599fdbaf7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 192 [bl 72,rd 124,bl 120,bl 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x19254925249 9 0x101d0d0b0711 (Cut.rapid 240 0xa715f0b15ee30fd5291157bdd010591c68300237d0e4d95ee598a3234dea5688780bb47ba26d51017f95e1aca321c7da55be13661137017bb7419adf478e73f92e25472a255e2943fa6ccd2bdee1ee9b1daaf80a6423602295ee5787f0837ea0669bfcdf14af76e86f897778a33f88969a1caf768df1be37e3e85a4c1fdba56bdced4059a81).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b40 : PLift (Family 192 [bl 124,bl 120,bl 116,bl 108,bl 84,bl 104,rd 85,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xf4924aa9 13 0x100f110d1303080f0a0e (Cut.rapid 240 0x7b8af52b6c4b8a72270b73b94408592b5ca1fd663bc3fb9db62247fa9ce34abb48193112f0d6db544a8b36b99a40dba4a456bb50b166f7728e73747bb5494a1671b944b95e00100c9cf734ca32bc976bbb612991ba7782c8d394a3284bb5661ec3ca523b612e70af1fcb2d5728ef206dd03ba9451b5dded5089bb439a95ce0ea9b2bca58291312e9b09ea506351b5daae544825d66df40cdd04854af777966d515e146d76aa0a1fc9b73b953301).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b41 : PLift (Family 192 [rd 104,rd 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x101516111b (Cut.rapid 240 0x7310515275499bc0ae9d51848a34a9499014d9dc3a90f1f2f70ea38c25c64ea5c3a5ee4e8ff44a1c51901358611adc618501498e520234ca3ad89c6690f828f48790f8a88d80cbd120f7728a380a248aba477c253a1c44ebbc74c2c7cb4cea8f1d220a80b7c448f37cbdc359170f4685b22c749cd368587bbe48ec244791140c15a6a7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b42 : PLift (Family 192 [bl 104,rd 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0xd529 11 0xa11090e06120d0a (Cut.rapid 240 0x3bce54c953111523cd9a09377a45da3b4a172c24668a70a340bdce3224a91529b6e8dd13689285daf909b458715995200144bf5da2644da7426d122255242c9b4ca3dcb0114225c519b5de28cee424498ea48b7d0f6d8f335c75136991e63f6028928446a45161cc879277bc34ff23c3b8df38a756624c3b8fd47a24378ee4b9d552e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b43 : PLift (Family 192 [rd 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xe0812040d0c0b13141019 (Cut.rapid 240 0x1cc7c9d29b1d2a3048a0c68a2526345363e449b44eedf1d2d70d18f9ae344e9106d97f8d123ad9778d126c3a506936fa1c286127c90f13adf74877a7487b8c5490d8ca1226df2f76887aa047710f74a6c7d285b297071a46121f4a1225f22168921e9d122e37481c522e32129d082c3dde38a25a2264409dc1d50ea1092c750f77a247d081448813ea35b2af0fd7687172881848a1205f2184811e6a16c8f31223965e57c5cd747cff085bfd22df748f9206f5063234359c522f704396d2244c9333bfc7fbcda2a7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b44 : PLift (Family 192 [rd 104,rd 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x905050f1b10 (Cut.rapid 240 0x13a1125099d263dc774db7c2e85711293668e37490138e0a3cc54a0dee8f1c63a5124e87b22c448de837babc2445518c71c2c712228d66887b8cdf8290b1d415d1b0f3cc24d1a9174a9c448af0e6eb37d03126f734cea225e60e244abc30a6c44a4cce225063dd2287).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b45 : PLift (Family 192 [bl 104,rd 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1b4a925 17 0xd0b0c0b130e0c020f140d0c0a (Cut.rapid 240 0x43b4c21da7090b36fc041468f21da6f9049aa4f986912508ef22447aa602cd053a061210221d32b3808771ee44abc40a9c44a1df24044989380a3c44b5d52dd1191ee26deb214583d502a71ae53a860610edd0673088740bd485c0469936a17c820cc62babc3e8d74489350a1dde146d72628c9ba485ea2650520af780a3d52d914e15e539b60629c5390350c6453889318a72ac9c53a6cfd0f248a35161d4a711e9908390a22336028914ea1001005261dd4e917c87520221e1621dee8911e9d20248a9c48a4d6624220d9ad924dde0ee4d87749b7c7184699d268f35d52e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b46 : PLift (Family 192 [rd 121,bl 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1ea95249 14 0xa0b050d16110808100b18 (Cut.rapid 240 0x26cef08e438e921ed9338ed1ca265661ed16e910b40b64464004031d6eaa484b45ee8f10e4d86ca2c449116caa51ed7116285ca1f2752742190f8591ad94083e90247b6447bdce35489d1c70f1361f51af7688719bc3993a871c69377a5c3acd3509ba42447a85ca22469a84816c90d1c68b2cdd24bc818e9415a71f12ef722e5988f1ccc62248d3788b3dc3da2a70a188a12808e57c88908d77a75d208b448f930a3c9d1534a5425149d80889222658c88d7aa05b23e5c6af).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b47 : PLift (Family 192 [rd 118,bl 121,bl 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x694924949 14 0xb0910070d12110b0f0d08 (Cut.rapid 240 0x1ee3a5be235ae8f29c41abc2852e4794e35cef919bc7b8e54b8e340d4e37e461d2971be245ee8f2be2e7b000c7cdf538731dd5e14e814b91e28c7aa02245d221542af3188f0e5448e5809d239542af3d840a5c2051250abc869caa7132b337c2c3746fc363a3da163be121be77a246f9de9980840a25b240c31b948b1aeb3102ef50848a2cb30ea1b5066b88980922ef74861204890816f88177a85f28720e2cc50be4e57b8a1142e56f8890ee91285de93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b48 : PLift (Family 192 [rd 67,bl 118,bl 121,bl 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a549 5 0x1113 (Cut.rapid 240 0x47c6e8e98fabc2168172c1c4888911e911a6816e901245d20028f205caf714229d22345121eefd40b7c224731128f19a8168840a0c47c0450c75b2ef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b49 : PLift (Family 192 [bl 67,bl 118,bl 121,bl 127,bl 109,bl 115,rd 82,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x34a4a9 11 0x907111010150e1b (Cut.rapid 240 0xaf1df01364e329c224a37b88f6c89b7194e344e9374ef37caf1b23a5c6a731c5c6f88d57840b64e34b8df044b94e3469372f1d317539ec28c6e9caf747875364e30ea3ddb2719ec574b84b9124691ed938d5e001669eedd122e9112e553c2c688a1142f71a2ef4b8eb0ca71bdc6e9d30f538548dd4490b688e5508dd4cbdc509a2ef47828652570fd94994489a30d0de244eee306f448fa1e54e1b542264ee73075688a30def74486d5493250a3dbe93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b50 : PLift (Family 192 [rd 77,rd 115,rd 76,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x8070a010d (Cut.rapid 240 0x11a164a93a89544872a25166f11234d2687093548892027545a3c7b8ed1ef01718590f3013a526771de2b486c54e3122f715aed1db017c9ca7f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b51 : PLift (Family 192 [bl 77,rd 115,rd 76,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x3492929248354929 15 0x306110b0f05040b0c11100c (Cut.rapid 240 0x3940025f244cd1cd52335de245a67721c6692a7f04e96454b94e63bdae668731f23ab34448892b8c6d73f8de10944b950ea307140921459f250c489fc3ba3444e0228e130b728e31ae772b5523b46bbc4cd77a5c3c4dd394e642c72c044580139bb5ae3e50e3bc7c90d3e656593cc77b5c869d59a3c5010ee779f2e9152dd48a3c3789d3b4f70ee46bacbe152235d697348ed1124e9da591eae51d4e6216976b840a5c748d376a3d223b4d31e27fbdd0eb3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b52 : PLift (Family 192 [rd 121,bl 115,rd 76,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x6a495 15 0x19090a0d08120c0c0e070d0e (Cut.rapid 240 0x1ba375e22a5c641dde9b0dd788950fee5499663643a52a931eeb37f89b2cdde8708b59b5c2a50393a2e3650e1ccf521ccd7788d26c254b63a5a687166911d26e8e9449f2cd7b854bacdd6ba3c2cdd266840dba5991e4e0f2669ec7c9057292a599be0e0f69d11ed98b84eba4cd166d912af16b88b1fc204b62ce1e7b1ba6f7b84a8e21c4c21c436a3cf126b643892a7f27440a250eaf07a95e439b44f729161fc5790e714089110e1bdd2af11ad75987ab8c75c1c66bdc7bb5d5200184b9457b64e9335de97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b53 : PLift (Family 192 [rd 127,bl 121,bl 115,rd 76,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x6a35286a9 7 0x60b090a (Cut.rapid 240 0x4a848acceedf0954d9fc1ed5a1dd2280abc374e93a873002cd418d300277808e93dd228f1664192224d5a002d380a1c6989551841bdd66d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b54 : PLift (Family 192 [bl 127,bl 121,bl 115,rd 76,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x1a49252521a524929 15 0xc1308180d0e0b0f090b1108 (Cut.rapid 240 0xdf12a45936478913babc6f89b2cdae122df23c66a5cd7122205a6af8b9bc3352e478009cc7f2068f25c749dc47acd5e318df0774899a971eeaf0e63952e1cd66d737c2c122971363a5228f7b891102971ca394ee9b2cdbe24685a3c86a5c7bacdae34d0348c1dd362cc9d0ca8169c5c3b8e959c2d5e7b206002e50feaf838ad45dee1dc81254f9395be4bc72c8c519be69c5dae1ca6988f6bc44d93a509404f977856bdcaf12256b7cef35ce51ca395ee6bace168710d919018b8e50ee91858e51222a8fe978388f24448936e57b8973343ba45de93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b55 : PLift (Family 192 [rd 72,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x9 (Cut.rapid 240 0x21c75a0e7fa9c3a4552352e3fbdc3b8a1225ca59b7c5092eef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b56 : PLift (Family 192 [rd 111,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x1064855a9508ba6d123c94221d02f92cc28536e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b57 : PLift (Family 192 [rd 64,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0xf710eff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b58 : PLift (Family 192 [rd 68,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x3950711ef7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b59 : PLift (Family 192 [rd 60,bl 68,bl 123,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b60 : PLift (Family 192 [rd 70,bl 60,bl 131,bl 68,bl 123,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b61 : PLift (Family 192 [rd 74,bl 70,bl 121,bl 60,bl 131,bl 68,bl 123,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b62 : PLift (Family 192 [rd 86,bl 74,bl 117,bl 70,bl 121,bl 60,bl 131,bl 68,bl 123,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b63 : PLift (Family 192 [bl 86,bl 105,bl 74,bl 117,bl 70,bl 121,bl 60,bl 131,bl 68,bl 123,bl 64,bl 127,bl 111,bl 80,bl 72,bl 119,bl 76,bl 115,bl 82,bl 109,bl 85,bl 106,bl 88,bl 103,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 90,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 192 (gapUnits 90 101) :=
  orientAll [88,85,82,76,72,111,64,68,60,70,74,86] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=107) (by decide) (branchFamily (i:=109) (by decide) b0.down (branchFamily (i:=84) (by decide) b1.down b2.down)) (branchFamily (i:=87) (by decide) (branchFamily (i:=109) (by decide) b3.down (branchFamily (i:=121) (by decide) b4.down (branchFamily (i:=103) (by decide) b5.down (branchFamily (i:=139) (by decide) b6.down (branchFamily (i:=127) (by decide) b7.down b8.down))))) (branchFamily (i:=83) (by decide) (branchFamily (i:=72) (by decide) b9.down (branchFamily (i:=121) (by decide) b10.down (branchFamily (i:=135) (by decide) b11.down (branchFamily (i:=128) (by decide) b12.down (branchFamily (i:=58) (by decide) b13.down b14.down))))) (branchFamily (i:=71) (by decide) (branchFamily (i:=115) (by decide) b15.down (branchFamily (i:=103) (by decide) b16.down (branchFamily (i:=111) (by decide) b17.down (branchFamily (i:=119) (by decide) b18.down b19.down)))) (branchFamily (i:=103) (by decide) b20.down (branchFamily (i:=67) (by decide) b21.down (branchFamily (i:=111) (by decide) b22.down (branchFamily (i:=115) (by decide) b23.down b24.down)))))))),
    by decide, (branchFamily (i:=104) (by decide) (branchFamily (i:=87) (by decide) b25.down (branchFamily (i:=127) (by decide) b26.down (branchFamily (i:=115) (by decide) b27.down b28.down))) (branchFamily (i:=84) (by decide) (branchFamily (i:=107) (by decide) b29.down b30.down) (branchFamily (i:=108) (by decide) (branchFamily (i:=64) (by decide) b31.down (branchFamily (i:=56) (by decide) b32.down b33.down)) (branchFamily (i:=116) (by decide) (branchFamily (i:=72) (by decide) b34.down b35.down) (branchFamily (i:=120) (by decide) (branchFamily (i:=68) (by decide) b36.down b37.down) (branchFamily (i:=124) (by decide) (branchFamily (i:=72) (by decide) b38.down b39.down) b40.down)))))),
    by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=104) (by decide) b41.down b42.down) (branchFamily (i:=109) (by decide) b43.down (branchFamily (i:=127) (by decide) (branchFamily (i:=104) (by decide) b44.down b45.down) (branchFamily (i:=121) (by decide) b46.down (branchFamily (i:=118) (by decide) b47.down (branchFamily (i:=67) (by decide) b48.down b49.down)))))),
    by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=77) (by decide) b50.down b51.down) (branchFamily (i:=121) (by decide) b52.down (branchFamily (i:=127) (by decide) b53.down b54.down))),
    by decide, b55.down,
    by decide, b56.down,
    by decide, b57.down,
    by decide, b58.down,
    by decide, b59.down,
    by decide, b60.down,
    by decide, b61.down,
    by decide, b62.down,
    b63.down⟩

end PackGap11

namespace PackGap12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 191 [rd 111,rd 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xd2495232494a0d2a4925 9 0x12100d15131412 (Cut.rapid 240 0x234919bc2848f2764634cdd2a4a12762e7b11a7d9da708194de671024eb5cad82a4c7c800a0440a8c47a14792760a9f0f54650f468fd50b6c1e43aa34933b83ca1e932454e202a121edb1427b21e933f8e11e43aa34828eadd47801414dd284d34f83fa7c20516ad11e7507f49b5cdeff1fa1f6005fe465da7f4e87f498731fd1a4043fbfc3393f05232ed0cef9428699fc674890119c338ea7f2023fdea791ea9111980a151eab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 191 [rd 107,bl 111,rd 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x14171b1517 (Cut.rapid 240 0x3d455be40f2ff78851a35ea21cab28451a34d30f3509fca7250d33087721c8b171ee40505759de1523fb74ab1468d7a88723443869499fde243cd34cd177c9f43cd3a1fcd34f87920a7f498206166d9feef50c2424cd936dee758931b67fa248d788ab0fe8d7aa9c235ee75946414fe285190877fa25a6ed0933be1e23446a0aef1424153ef18188969882a4dd66f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 191 [rd 119,bl 107,bl 111,rd 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xd0e0b (Cut.rapid 240 0x676da8c3d9b69d1e6a1041bacae339ee931177594641cfe3385720a6745da69f0f1449057a86f45e328f0f2338fb3f946285160fe9f245a687).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 191 [rd 123,bl 119,bl 107,bl 111,rd 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x70d100e (Cut.rapid 240 0x28421542db15a3ecf141a4c4247d6d8f576aac499b67f956a71da244be2ae3e24cfe08b48b7441bacd37fa1c20db26e8f11521d632dd235b60fedb375568f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 191 [bl 123,bl 119,bl 107,bl 111,rd 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xd494929 10 0xe090e0a101b1609 (Cut.rapid 240 0x244509fc50a2c235c246dbaa31067dbac2154220d4a3b5463b48948b4c28db622ca3708a322dba75a3c7694621dd60de004fe571c2769dc42a1da611c671e6699de1e28c1e5baeb34e2e1e23c5c2769fca320a3b506414deeb83a7c78848bb6067d9d6146fb1dad30d34fbae2e1d6d311b7688775a848d202f12ac78a4475a7e0e374509baa31c227de23d51651c9d1b09f245c21ea916ec0c1be02eb7f849b74f106749bae1ea7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 191 [rd 123,rd 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x6a869549 6 0x140f060e (Cut.rapid 240 0x468a540ba4408fe11e814a9115694ad90fe235e21f5e629dfe0e23fb64439fe1ed1e004fee9768df266005da1d4fa7f7ca440e6ff53873438813fa844152e184d94790924e4adfedf1f4fea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 191 [bl 123,rd 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 9 0x11110f1412170f0f (Cut.rapid 240 0xed0ead323c3ba06274ce275a69f0e619e1e122ed69b5c214794a88510e429cd421b2851c2879a68d4e876c0d0f48a9c2024eb84ed8388f21dfe0ed839fea10e13e4ed8389d7fa454e7f0ed44c54bcdae07970a7476a44384e53faa60e3a4ad1f2910d1799f2a987a5c23c7f8094e0a153bf446c05b60eaa9828468973fc045487919d229308f9e438c6d22a77c88da5c8a9fc48a9c930569fdf67fa75c2097388fe25d52f915250c14e16c8e12047491741e32910e64660e3fa85dadf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 191 [rd 83,rd 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x121616 (Cut.rapid 240 0x34d011a66ea02910e21cd0d3c88d769aa2342461e797fba47d9bad90ff6e9a622c48a1eff46b446d8736a84296caf2028b1cdfea11124e91610ea1224e641c81bfd221d64fc347e89f75bfcf2e1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 191 [rd 123,bl 83,rd 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1112 (Cut.rapid 240 0x24d1633b5c459be770f6285b62348343dfe285e6af1b679a3c212db3fc8cbb5423660a122d16e874bb5f6345a687).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 191 [bl 123,bl 83,rd 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xc92549206d494a5 12 0x120f0d1111160a1317 (Cut.rapid 240 0x22caf0f29f21c3c8a9419ba244d1859d427cd721df211a8f21c69a7dc235c47b84d50f97db6cf33fe2a36c8f35487bfe02004ef0e969a7cd71d2af85a2427c43bfdd645905202db122f93fdbe93075bfcf3548fb3fc7dbcdd20837dabc9f37dc23fcf368a743cc799e61e126df10b79abdf6465011e6d1828a911ef36e8ef1be4f8fb57b84d550b647f88382841abdf6464f9112e115ee93451a13e9113ee111221c0080291779176f90b6bba4d169848bfc438d342a7c4286f3fd16d737c3d8674286f102674488543abd42ed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 191 [rd 80,rd 79,bl 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a5 7 0x100c070a11 (Cut.rapid 240 0x21ef120aef1013650240444abd1af3092bfd01454fe4542a8da48bfd123fd266c86753b84448ff49a0245db23fd4ed50da1ed221de69a052e41c83bc400a0421e0ed520aff3f86520ef120ed50feff2050aed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 191 [bl 80,rd 79,bl 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x6aa4920c955 11 0xc120e0e13100c0e11 (Cut.rapid 240 0x23e8594e5118485a04288c23c88740ba429c7980183bb512f1029dfaf1448931e2a73cb8487891a1e814b9ba0f2d507983b84ed78b64212538fad53b43ea0479788ed748db0a61e4faf33b5b221ef308d8388d7fbb5a22048292e890dd25e123e94e415be689e5c29d0d179837bbc4ebc40fef13cb65aa1e43cb4489205f21a469a043fda68970ab429df278816dfe2762ee16e83ea2e68bcc195bef91e2e13b52e36cf93b51a22487a2ea723ee11de2049d1962e00480c5c877fbb5a691).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 191 [rd 106,bl 79,bl 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x6952495 10 0x19140f120e07130e (Cut.rapid 240 0x25c0fe8744bc43f8ff7694ee90579fe16498931fe8953b847987f2bd063cd2e87b640faaf35c79a5d021128d20cd3045579ae793d887a5d269d10222497438d725d26ad0298de976c8a73d89d1f70b0ff74a9d1a35c4261e9749aa4578db1126f21ef34b9ae3fc378f33fb5c3f8dea7468ed1daaf0fed729cf621e41516d729d263fc7f88cd1e027f1fe164009a4e93fbb47fa4c3f8611f43c9bced779fe8920ed91d61f7017fa9d0ea1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 191 [rd 109,bl 106,bl 79,bl 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x1a52524a49 10 0x17080a100b0f1215 (Cut.rapid 240 0x21e670a9418f250b7c3fd52509fc7788c8017c8756c9c4890926956876995421d5521c4789c2694ea5c7b9124994625d2225c4bb852a1fee10fe3cd5eed50a1c43c3b55e43cfef14a87f4e86f375520e6af08957a1c6f9fd42216951b23fa443c5de70a7492889829eaa94ba043fc7f709e224c3fa9d2229c15482bddfe7f1da40512af508972bc0fa734b8fef71ee1be367fa9c7ba3d521bb1110f44c04829bae10b244bc44bb453a8d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 191 [bl 109,bl 106,bl 79,bl 82,bl 85,bl 88,rd 102,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x1a54834a5246921b4a524a5 13 0x10060b0509101306090b (Cut.rapid 240 0x1fcf110268a7478800a04f14ba441bdbe1c432bbd2e0cadf3fcfea11fe22ea7232004ca19512ef122ff508ff2444487577a5d5a07f509e2ef112ff4a800bccff0a922aa13fbbc00200a84953d9fedf08b9bc194dea91fe79a5512224eaaf15e455fe9d21623d0e45cf61948f3c4de1d701245fea7468ff0652a49d0fa91216ad4bbbc24e7f0d267202a75091a15b174bb7d26e1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 191 [rd 103,rd 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1b0e (Cut.rapid 240 0x3c421ef134bfc3edb228dca1353d9331d1321bd1ae511a509d4ad81b847c84588d37c3de224ca31028b7e8a181b5c21ea322dfa3ce06a5142255e23c51aaf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 191 [bl 103,rd 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xc9a492948c9a492925 8 0x12141a171718 (Cut.rapid 240 0x67156379cc459a44e875c64653d48977a3c4484f11675a74529d6894790b3bb9c5589339d0770877c2c40a0e24e1ed97a88121e17484c14379e5ce9375a5c1bd1225c774e801494009bd0921e849ca425fa9721e8b0be1e71f37bad26082933fb5c25d32689153f84198481294990f5394c23c53284907689ed3a1ec4c9bdb2af1ce1b30f7a839b9d077080116400c3c750ea1d502e70aaf323e22c5f87a4dd63ad0b36c374a13d8f1408f13f50f46bcd5e28c79bf41d67aeb7f842a6445a4c87a35aea7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 191 [rd 103,rd 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x3252949241a494a1a95 5 0x181620 (Cut.rapid 240 0x3c481837b5de200249956671d60a7ea543c4fd414ce3c5ae12a74c1473bf4ea9d1f608980bf5ce4060aa51fa1230b7883fa5606dd0ff50849994a12343fa55f66e9ce82ab48094224e731de7f37c4ac0d561e4869bc4aaac8d82800666519223fa548385b3d91a4c9f5e24cc3c8014aa2c3aa8dcee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 191 [rd 73,bl 103,rd 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1e13 (Cut.rapid 240 0x538f16ba2c8f88fab5e26c91f3bdca971de05d4abc5ae7f0955387f778771bc8f73bac3a8751b63c91774a26f508332943054e9055284ec15137284e875869fb1f3652a36c9523e80c155adf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 191 [bl 73,bl 103,rd 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x6a55 9 0x91018161e1211 (Cut.rapid 240 0x7d3740db6f8fb72c0483c54fe1ca972024ae0a72a3c8aabd121fe8f22eaf35c2260adf4e83a8753cd2b0d0ff759e281b74379be819e2f50eb80c1479905579057fbf41ecba3ce22379b6e553a344b8f5394ad12e2555f0b3a81ed2a36cfae520675b754e39447a5478ab5b21de6f9ec3a55ef315edb21a82a2aff12e4cdbe415d6e74ea64275be20285becd311b053755e6b8890ee9d73a944b872a5d121be974e8df6c8ef1ca00301468e54eb7cfeab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 191 [rd 82,bl 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x1aa925 8 0x170e17161418 (Cut.rapid 240 0x11e55be447b6c57bcc22280a3d124eb9c7391a4643ec246fc0556cf07b09e65478913b8d611edb15ef3202ff0df3bb9d3a23cd70f77fb7d261ee1be071948447923090de1cc574591f010b622e4222c459cc81879fa23c811cd227767b744143f5beab22e205ae57b75f20de4189d6eabde620db620a7baac3988f40891204eedd67b6419cff000a0ccedb6f8db5789d12619d128f1d61d5ee771d63a9bdce41474aac1dc47195eedd1ee72a348788f7bb9d9ed1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 191 [rd 103,bl 82,bl 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x1c12180d14140d (Cut.rapid 240 0x12a4e8a156b64132df39d5a0e97ea451ad11164a895558f7498af82848aac6b922937c87d0772c8fd56abc739ee5395e3f8e93ba441848b7ba0678b5d1a3dc7b9012b4e63dcfaff1d27c9e245602af037a2c879cc429dde2d707742847bde2a91425321cc42a44399461bcfe19c7f15c6f45b5d02dd1324043fb451a1f6120ee991d44a8faab0ee8d4880fa73559ce750e61bd16990749dc6f458e61f46f3fa35ae2844e9a4509d49906f39a355ee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 191 [rd 85,bl 103,bl 82,bl 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xcaa5 3 0x1a (Cut.rapid 240 0x20a4abd44e8275bef546b443dc737a8e73e8468fa9723c469fd221269921edb3e5aee50fe415be738770011f5ee7f7f8991ee812346c8777bbe5aedd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 191 [bl 85,bl 103,bl 82,bl 112,bl 106,rd 84,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x329540d4a95 9 0xe09120c191b12 (Cut.rapid 240 0x364d112257b945386f6b83db655edd047a2445a74a7729ba39451bd5056883a8f54eb44122f73ad4e22aeb4eb741f54e0e65d4eb95321fe48847a349913b05205d6dd20ad106f0d28f758f10ee78bdd22e549b9c1f2dd4887f6b81bc7d9f5ead914e7e87f7bb75023447ab641bdae57b94539e2578a721297002405ea8f0e643cf6af7bb75320a7578af7e83e9fcaf7bb747f9fa0013fbfcf57bb444887f6b90157b951adb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 191 [rd 85,rd 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x19 (Cut.rapid 240 0x24dae9d1f237d4a3dd0e850e637cce43a44889326d877a1c91768f73bdf2113133bcdf70a5c3b5223b5ea212f7439c27f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 191 [bl 85,rd 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x694925249 9 0x141a170d140d1d (Cut.rapid 240 0x7350bbc1eafb2861a215e29f000abc978590e1f687528509e2df25c3dd0e7f4987d88750c344ba7483bc53eed13e25d322947b8974c94b373281c52e994e9e2f307b5792e0831ed5e651cd4a35c254fedf0d697498509e26b12e9528d3e0e6a115e94875124571de65868e6971de42d5ef143b8428d0e4f89912943473508651e46f78a1d5e24c9921d2edb1221e61e13a8310e3f88748994797d8871fd290993b4fb439271b10e73275ba10eed0fe9495c438871d4fe6543470a7542cf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 191 [rd 78,rd 112,bl 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x181816 (Cut.rapid 240 0x40b7ce53c4206724907b38893488a32550228c7224cab27c93190954f905499561cf0540c243d85b0d6974f87f0fedf55a248187f24dca25da625c6b12e937584b8e63faadbe691d61d669cd4aa2bcca2bcea37dea2bdca1ce972be0a99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 191 [bl 78,rd 112,bl 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xc9494a4949 9 0x81b150f0a130a (Cut.rapid 240 0x49a5dbe3b47f6995f0912e404cf5188112e8957bf40c28d7688d6791200139ca14390615c7346b3c438cf2b90b39a254621a9345855bb43bc37c2d56890ae32956934b825cd28d0735092e87252932acfee515e13e1cd0eaf1ce9742d1222c43a8c0e6874cabc41d3297769290da9749bc40ab6f9adda0e67f91f78a1cab4487fbac89881339013bb7d2624c873f87dabc73b7d9e91).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 191 [rd 104,bl 112,bl 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x151e (Cut.rapid 240 0x799b6971a675a7c4892e518244ab4b9ac756993ae70214fa48a4dce559b624d4adf0ff122a512299768f13f44b90ef76dabc0fe916f87d1cd3a3944090943bdc43bf546374205fadf09d1fdee7ebb450b955ecf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 191 [bl 104,bl 112,bl 108,rd 86,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x69246a4a529 8 0x12160e141519 (Cut.rapid 240 0x678e64e9567c8db15ef93b46b86f57a35e28914a1daab809e22347baadf29119e13a6982855a245590f0910e4f92669769f20fed73acaf468ab1cd4aa10f521f093ad2e39d1621c3b9849333d2210578a24004fa3b90e154f60027344891358731dc7b30bb4cf5787aa7c8cb3caf4ea64788d31b667abc67a8c9d25d4236ce73e457a12ed040b7df284b3d221ae8b1e29721278abc3592667a4475a0242e1278a7532dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 191 [rd 85,rd 108,rd 82,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x192a4949 3 0x16 (Cut.rapid 240 0x94e339cd9e6b8769f28f1f2877b9be911ee6b87bc2c44bf59e21dde11efd6fa140ce731dd9e43d4e19dbe9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 191 [bl 85,rd 108,rd 82,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a8c9492a0d524925 10 0x130a1213131a1816 (Cut.rapid 240 0x7543c21d5e45bcc498ee3f4f943a443b50a3f55e51a0a6f0cf7e93a33e1e404813846f8e9679c29d829e46f87322c44a75c21bedb33e1e33c7bc2c6795e415bee17d845a743bd16cf36c45b8442902ed8ca0c256f7154f393830bdc758817bbb445bce323cc40be5fa19e6710ef71cca385b7443916578871de8b2b88ea1c1e5263f50e910f37ea2cca0016e9da27dfa85408009da70c5c70a1c1caed57c2cdb39a840012babe16378f63bcf743843bbc285024ec5d3e0e6af29c8723c40a7df229cd713a1e49d8ba7dc2d3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 191 [rd 112,bl 108,rd 82,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0xe130e120d0d161214 (Cut.rapid 240 0x10304999d5629d0d7d915435cedf0a7508a77d9ba73bac414e76f86789950c34731128f72a2c4389f448869bc86a7d4e4589f22e7388f85a0ea748b4c265da3ec4fb4ce7448df1cee567a8c728c21e4de39532808e52646ea4461768e5184439fe9107dbce1a795390540c6ebf5090e6e5678914244686f39b947dbf512af1ae1e5ce20c7d8836ec255e1ce7d1ce7120a559f619dce897288310619c7727cf2fb07b33aac449d2e76f89f13efb0a74fc144fb74e77583c9eca71063dabc8f1d20fa634487d3ca7da69d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 191 [bl 112,bl 108,rd 82,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0xd292525 7 0x10170a0c15 (Cut.rapid 240 0xa3093428ed4e88b4087529ccf0d3539be9d3cba45790b428717287142d3a29c9d69a646791610ef73fced69885395091fefd57a844e8ff4cd1f53a1609d7fba50914ef97b8005f222c8f73b944fbac4eabcdf8090913e3a51adf0f6212754f8f73fd0ed3768e90776fc0427dfa85c259e91).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 191 [rd 149,bl 82,bl 108,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x14 (Cut.rapid 240 0x23426516e507fb3d22df1c2d30756d8ff67abc0fef76d8752059ea30ff5599e70a744f8f115e4cbddb697).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 191 [rd 32,bl 149,bl 41,bl 82,bl 108,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x1e (Cut.rapid 240 0x9eb7c3867ad3073a7abc4259e3843f8eadb0ea40b3e7aa3156678e770834aaccf3867a9d13e2767a97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 191 [bl 32,bl 158,bl 149,bl 41,bl 82,bl 108,bl 86,bl 104,bl 84,bl 106,bl 102,bl 88,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 89,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 191 (gapUnits 89 101) :=
  orientAll [102,84,86,82,149,32] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=88) (by decide) (branchFamily (i:=111) (by decide) b0.down (branchFamily (i:=107) (by decide) b1.down (branchFamily (i:=119) (by decide) b2.down (branchFamily (i:=123) (by decide) b3.down b4.down)))) (branchFamily (i:=85) (by decide) (branchFamily (i:=123) (by decide) b5.down b6.down) (branchFamily (i:=82) (by decide) (branchFamily (i:=83) (by decide) b7.down (branchFamily (i:=123) (by decide) b8.down b9.down)) (branchFamily (i:=79) (by decide) (branchFamily (i:=80) (by decide) b10.down b11.down) (branchFamily (i:=106) (by decide) b12.down (branchFamily (i:=109) (by decide) b13.down b14.down)))))),
    by decide, (branchFamily (i:=106) (by decide) (branchFamily (i:=103) (by decide) b15.down b16.down) (branchFamily (i:=112) (by decide) (branchFamily (i:=103) (by decide) b17.down (branchFamily (i:=73) (by decide) b18.down b19.down)) (branchFamily (i:=82) (by decide) b20.down (branchFamily (i:=103) (by decide) b21.down (branchFamily (i:=85) (by decide) b22.down b23.down))))),
    by decide, (branchFamily (i:=108) (by decide) (branchFamily (i:=85) (by decide) b24.down b25.down) (branchFamily (i:=112) (by decide) (branchFamily (i:=78) (by decide) b26.down b27.down) (branchFamily (i:=104) (by decide) b28.down b29.down))),
    by decide, (branchFamily (i:=108) (by decide) (branchFamily (i:=85) (by decide) b30.down b31.down) (branchFamily (i:=112) (by decide) b32.down b33.down)),
    by decide, b34.down,
    by decide, b35.down,
    b36.down⟩

end PackGap12

namespace PackGap13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 190 [rd 65,rd 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0xd11 (Cut.rapid 240 0x613ecd51ef050faf91ee7b1f29f2461f4fb52bcc157033ae4618c299ed4b1722e7ca0a1b44abddaa6f0774f84e9847d14ad13d8deff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 190 [rd 121,bl 65,rd 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x8030712 (Cut.rapid 240 0x771121dcc32545c4a8ee990fe3bbec3b8fe398f6a708bbf50f6d85b0b6650ee952e87b529f41f495235b61f495235fe1c4ba1cd4a8b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 190 [bl 121,bl 65,rd 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x32469495 11 0x1113170f110d0a11 (Cut.rapid 240 0x194f11ec83aac9f0f61ccdf172060df0743de227dfa2adeed510f3d8de4055626471a247d4fc1448cf648c6f55889077719f53ef90fb3e5be24448bec45922e37e8879cc87b8c839f687c8de226c4aa3412ce6892028b245ee1ae8d2248793e8b06537a4606cf092ba453be6061c70f788a7123177e84791646c04399c70f0fa917bb6c5287d4a86f448774687b9585919e3a132339cc224e6699ec46a2e1e11ad38083ea248b4f8010cc7bc4c3e801218a719c0c3eb8c3db4d22ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 190 [rd 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x3492525 14 0x406080f080f111c120d09 (Cut.rapid 240 0x24279274538653b8d737a44146798a92921e7f4e89b0ca719561d51f1948bdc224ca0ee1bd4e7f3a87f4e87a9fc2661e9b3e8751ea8ac6c29cb2459551a16c3b8de910fb0f20649df6266267f4abc40f27ca6cfa3dcfe1c4991e47d1d51e14b0114af327c389d51620287b849b09f329fc4c8de7144887bc487c45014647bbe51acd11b44e8e9b83a93e95b44a77f8911e67d29c94bee4e003251bc8b252fb0754492ad18790f245ee1568f23494a5474a462efd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 190 [rd 79,bl 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x352949 14 0xf10140b0b0f1008080a0b (Cut.rapid 240 0xdf2acd51f3211fe222ff38e063fdbe38c76b7e423fe2a790ff9387d7583eb544db8cab81890b8cff6fa441ddfe20c38c55d63ec1dcd21acf2ed0653b8e2998187d232699dc716fa744e8fb558fb869c607d41c9dfed90fb45c7f90e8ba0e3d22e4f9c90f13b0745cff8a9173ee4e414f33e400516ff1d317819174a5053e443875449293e9194abfdbefd20a7c88b295e61fc4587768a0dfecd0ca37c8b1fe20dc26f3a8991bd2a3f48391d81b54f33b481bfc69be4faf1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 190 [rd 74,bl 79,bl 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a434a86a86aa49 15 0xc080f0d0a0d0c141208140a (Cut.rapid 240 0x106d924448906fd065106736c9221bee335487bc6466f024bf48bb64ea418ed1c6f948a1c458f13a83f9ccb211a9b1ccce0032b1d46743839a1e590e626db2750e6673790f0e72b0016890f4cc0c960017ea1d0620c005a68748bfc3e5226f89d7b9230de730e6836c837923030d93e9f6837886f1f6837eb3c484da20d3a16c6f9f7217883e4eed71ee836c87d0927520e7da2e837e9170ea43c0c3e8ea45dfaf948aac8691e558da489194e91944431c5c88957213e5b241c43c4441d4e445f72123e8cc0c89be41f8e1a3c35e21f4a73ec7c8836cc5dfaf3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 190 [rd 104,bl 74,bl 79,bl 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x19290d495 6 0xb1a0e (Cut.rapid 240 0x3c8bacd10e651126d0f287887264b223cce7d0872259aa51361568f7e88f0f69b2ad9a2647fa6c398c68f6c9d4479360f275508439fecd52a0c7e8f76a8011ee8320701768fd678819fc228012ca3c3a9dc3ba0dfe9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 190 [rd 69,bl 104,bl 74,bl 79,bl 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x3254949 8 0x910090c11 (Cut.rapid 240 0x9148c23cc643883378f76ac5c818fd3644dc3429de27ebe40087f6689b78c0cea41846a1d22ff14a2c90d364ea295061ab0348b3c1fc2ba6cfa3fcda174ff4686d1222ebe44d85b48c34ea40c4386986bf54af3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 190 [bl 69,bl 104,bl 74,bl 79,bl 109,bl 84,rd 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x349492492864d2a5 13 0x180d070302040f09120f (Cut.rapid 240 0x20c3ca6c3c9d28d0d33e8ab4d94e912642450e20dfe3f59e798913f5568914600289234497e855788996688aa64da20cf23b487bfc3eb3c7488d4cbcd3a3fc47bcd2223c9922a8d11579a461a770a11eaa720d1a21c8f20d4a2348f3a85291e4dbf4fa1567d488338f16b9f42a9fa28d9a265b275294008553e8013a86152a44ee29c6694e8914e8d0ea991fe9b03eaacaa044ab3aa44daf9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 190 [rd 68,rd 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x16160a0f0d (Cut.rapid 240 0x7687323dc27b1020ef0b6f9da1f673195c2719bc408ed68883778ef7ca1c778a13edbe2a5c243dc61d50f405a638ce141bfc768ae142ed408df1a6ed329fe424ed0de3b92183c1441bd5c69f0de3f50150853bfdf6db08169bcc19c519d5b63b4779f437b5d3ef1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 190 [rd 80,bl 68,rd 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x1b0f1511 (Cut.rapid 240 0x3b4f31e6528f3868ed8ba0445cff80906435e68b22e858459edfe204719b483a2de6ef0871da598e8e33be1e214fd3b4438853dbbcce3b443bbc439fef741b446aa463ccda194853d94adb202214be10e653d8658a821556408ca7fbb440bbc7fbcc33b8cda2148321d4a1057eb8ced0caef05f428caf13ce0e9f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 190 [rd 104,bl 80,bl 68,rd 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1713 (Cut.rapid 240 0x7527c478e34f8ef11ee3879e43a8993788732bec4c9362053e13e7d43b4c27d0e1d53238d361c67d97c7b3e51eab1c641dda0ee9f05952a1dde3fdee83).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 190 [rd 122,bl 104,bl 80,bl 68,rd 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x1011 (Cut.rapid 240 0x1b6ab0de4593e26c359069f22ca3230a928c54439e62a5562ac834fc1c132db27de2205562a51a1b2a9419ec828d75590637c4090f55b5d1af9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 190 [bl 122,bl 104,bl 80,bl 68,rd 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x1717140f101c (Cut.rapid 240 0x36c3b5069f1dea910634cfb1a6a73a84f9e4da4e883528a710ea532c341b6061b5de6d93e4088323d520ed4f916830f29b1528f2688f13675274a50ef2a43db6e4a8a88352a34b30115245d0b106ff779b6106ff23cab7c8e31bef93bc46b6e020de4589d7da0cd30f947932ab10ea5869c4419ae3b53e7984fc1c7b788ef3cced98883b8cef3ccf18683d8da8122c485da41dc678a7c41502769fe1a47991bbc5591adb1c62adb6a98086d8ef69c3426c8569c05f27d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 190 [rd 105,rd 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x18131613 (Cut.rapid 240 0x74838942eb14ef313a19522e98ba047490f3b90d418eb22ee93889910aed508eb24af13a4fa9f03bbce1a2448374aa424486914869862e7693215c338513ba7c48aac488ce3b9ec264da52a1cfaef0fe3b8de4c4da7586f1cc875287eb84eb3bc86a12f325a4e9fa3ebc60e95).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 190 [rd 120,bl 105,rd 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0x160c080e (Cut.rapid 240 0x2643a8820f6a936c2ea7cca264b2f50ea134594ec04268ba4eba476916a1048e432720e9b3f44260f354f9236d90b2170713323779f46b8ed758fd4848cc0d9e4244e9f4fd3b60e95).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 190 [bl 120,bl 105,rd 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0xf040613120d121012140f (Cut.rapid 240 0x13445b44459c48f1f4274e238cef688eb3e836a6ca927c75a54df0521245dd641db23cd177e87ea05030c6ef22c33d4618ccf4eb4441de667a54364ee3ce0e9f13e3dcf637aa61e21c3a50336a6c3e9fa9f1d21f5de9d1197ea5475aa60a8310a8a8e93b53a3bc851a2769e49d7592d2149d7b876a5483a7c76b6c76c341f62aef6c86dca53910d42876a94f31912ad97ea847a9da2a4957984aa2ef31ea86bbdb23b47b48c21ddf151eacf147779e676c1e063447a8e368c3c3687921da2ef1e71733c76c1dfa36c3a59e9507b74aa5eeab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 190 [rd 74,rd 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x692549 13 0x7050e12050301070506 (Cut.rapid 240 0x650eb7989d6ba848d037a7dd67c89f44bc48b84396445d0e678e83b9bc7f8a5819f22961a87489ae1dc3698d3e002ff3c443a7475c35e6d31f23f60e4489f35cda48aac2251522ef9698ab7b887758497e8631fef32adb2225e283).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 190 [rd 82,bl 74,rd 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0xc19 (Cut.rapid 240 0xfd234448d7468d141c141de836c9fafb1d68aa1220db27ea8436902224870857fa0dde14c3e8d732a0c71a841e4de194ce894f842a0da2d3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 190 [rd 66,bl 82,bl 74,rd 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 5 0xd0a0a11 (Cut.rapid 240 0x34c55942f9142779b4699122add22461a225de20df2770f950a0480a2c448f955942db1f20dad33b90534cab448e9418e11d6d31fc2fbf4839d66350a7c112d34f86327d06d1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 190 [bl 66,bl 82,bl 74,rd 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x64924a41e4a494a49 14 0x1408150f1708120a13 (Cut.rapid 240 0x27c8309f7ebec00a427ea2a27cf335cf23089f195b2a11221b4916f9ee84883245faab1464d8f34c8590010089984a2a6d184449e440b653e20627dc6409544499522d31f2458916d88943483c953ef1079a25014d4aa37c911de49db6818737cbf46d9f244bc64a40e0a1de6db6481a0e75a44ca7a9031dc8b1e6db8aa342046d11a3574883a349b23c75a0cb21ed030ee41d061dcf6ef0f6db27cca2ac408e34f8eed33e831bbcdb508195a71d1d70127c3dcca7aa0da29d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 190 [rd 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x652a9064a52525 12 0x9130c15161508170b (Cut.rapid 240 0xa313e6f34c3aa844f99e7fa0c8295613e8342bd4268852a4d93e8549d50f1fe83368832adea43c338733a8854fa8441cce398671d4daab2164e50f27dfed310e27dc64790219c6d5580110eeb7f8e967a0dfa9507d6c86ca1c4f9b2709bdf6385054750d50832c547fa14a91fed9418f910f1d1124391d1f53e3fd07051070d69a9410b7bc35153f50f41915434f513e7920df63a4778013bce9819bf15083928e98a8833a8514abf467a0ef5558e93dceb213151c2fd5090b22a1d6837ebfda69d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 190 [rd 82,rd 108,bl 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x355249 5 0xe15 (Cut.rapid 240 0x4688127c8b09d2c80132aa506f50ef41ba4378ef7d8e9469a67d1063edea1e68d34dfa1ae8d0ca22c928382a543cc9f3e4ef8a89f828ff45cf93bcdb27dfaa1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 190 [bl 82,rd 108,bl 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x692486952541a49286955 13 0xd0c1018120c11070414 (Cut.rapid 240 0x4fbec4fbc43c53e41552831162a63222e1a1dca97487d3a50d7e88b1078b8737ca044552279b6c3e906a97aa3433c7daa491b6cca3aa4a143257e8418faa91063a4fa9f82800c1c7b106cf20479bbc003273c5069f20e26646a936dea9d0ff1ee6d3ac78be439a463dd42559e21cc9f7d933495173ed06cf868f91f646873558fb45c7d41b3dea15648c83c3c83bc4d3138ab21be43cda622d42468df559b445d06cf7e84fbac0061a3e871469fa38cdaf90ff2051a509560da751ea6735cde0027d1fb1741b3e0a95).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 190 [rd 112,bl 108,bl 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0xd29252506a4a5 19 0x60e0d06070a0b0204060d070c0b0b0d (Cut.rapid 240 0x1e44fa0cab08955b7c86bc427cab449171fe8b1c69f36d42fd03baa4de22ca97f88b2a448952df21a4587b20c8954bc5ea1fe8b10f44b6c3ec3a9bd12a97ea347d9a634c8d20efb75879bade240cf17a830bc485156468cf86aa47f9b60a3ec83a848320e1b6127daadfa951d250a0a7e80051e3ace2991e2559430945c54942fb8689f2a5ea3f469b7cfb4aa741e445859399b54243dea1094a9b474a760a25afb14e00552eb08354b4c419a62154309868591b64f9c43cdf6891069513e4a90745a85faa5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 190 [rd 82,bl 112,bl 108,bl 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x34a546923525 7 0x4030815 (Cut.rapid 240 0x1033f4378cf84a0c454fd46c3ca11fafb0ef4e90f27c4aa0dfa0fa005d627dfa831066f54c14004f64386d10e9d4f89f002877ca1620443a7453c35e6d3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 190 [bl 82,bl 112,bl 108,bl 104,bl 118,bl 106,bl 102,bl 110,rd 87,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x1a51926a9481a4a55 14 0x100e0f10070a05060d0914 (Cut.rapid 240 0x15283152ab09135db6f110f8286727d4227da61dd563fd0627c829bc8a89f679f2ab20dea850f140cdf0030f22eeb5491500243e5a788018aaa5ea45cab414819f2415530b22e54b3c1cd5236bfc19d568b922db7ea34758ab3c5ea33c67aa43e91b151b60a22455c1441bfcdb3e42455645d06cf7ea5410b3f08342bf44090398c146dbd4f6758d312c699751122f051f6f31f61c51adb8a87d1f6651363baac8d284003251f509868818ba0d9e9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 190 [rd 107,rd 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x695251a49249283524a4a41a92941a694a5 13 0x90c0906090e19121311 (Cut.rapid 240 0xff8d9cc26e0e938a78d9fca309949c3c24c006167fc6ce646cfe14e3ebfd46d9001308cf7d9253e93233cde4d88f5182da3c7f1cc2a9bd4e1f6a34fc0c36d061fc418fe399bd36265461fc4180129c94fb12a990e66f498679dc8f0e61ccfa6f558195023c8e6930e66f53bdc276020fe931f69f1264fa2e6f6a88b8fa8f79bac1f630a4cbe24cee24d4e1f2858017fa4c9b1023eaacde20c419026d27441a947d4fb4c519564981fd46ff45c48e0e1de2e9f00183801878818ba4c4691f3eaadf23e47caae16df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 190 [rd 79,bl 107,rd 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x3524946924925 12 0x50e0c130a080b0b10 (Cut.rapid 240 0xff1460fe9b0de91819be2047da45a61fdd6650f137d361dd220777fb4dc229c53b4c37955d66d0d2155d69d0fe3fc93a0d163fd464947f9fc8b20ea3788a30026f6c883a6cff22ef524a7c9fca322e0644c4d9ff056f87ca6d1321ee13fda641ce7759f47f80193a1e41d461f5b21bc2999c33a2e060fa7dc3c3ebfda615c3cc1c37b9dd60f68f1f4710aa339052d8813c9ddbea5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 190 [rd 83,bl 79,bl 107,rd 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0xb0d100d1113 (Cut.rapid 240 0x368ca4a9cc474da0df0f0de1bdfe671a6f34a86732a6c698550e69581b842a91af51fe0737392e1e808731170f0ca8f1fde6eb1fe15c459ec519be1e34c69c0469c3c963fcb226cff22ef53383fa6c81bfc81bd4eb799f423de67388ec0d9e102f76d8399952619ca322c819466b16c2d9cc937f88e87d7a8737fbdc7fc0c7cb4c7fbacde91).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 190 [rd 71,bl 83,bl 79,bl 107,rd 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x1a48d34a346a5241aa48c94932494c926a943292925 15 0xa000a0004110b090d0e0b060b09 (Cut.rapid 240 0x15c00a0cd924ef11e6005a2005321ce2f03116004ae0025793a2eeb2027988b488ff6c9277887d23a80b8480a949181b3c3d4fa255162450175b9c1cc51a767d7f86521e8e801799f53643c8ba0c8bc7432bcdd611b1d20b017a91700245e666dc3c45bcc7dc0400871309213e9167dc74008de1cdf6465a200516835283e9bd22f70a57f8f900281bfce712717879133ac7fbd41ee2ea58089b1f481a963a19522df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 190 [bl 71,bl 83,bl 79,bl 107,rd 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x3490d5249 8 0x9140c0e11 (Cut.rapid 240 0xbd49128c3e8009f5e69b1223d4faab1461f4fe1261f5466f1227f7e88b0caa30be4d87d519fdd6e71c27f87f488f3244d93c4f74d8891c4488f7379f546cf0fa3d42fbac3ba9432a45261fd561fc3a4de39cfe3bc043e8653ba44499055599d36df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 190 [rd 83,rd 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0xe0d (Cut.rapid 240 0x1eeeb0f70918bbacdefb11b12a8b869ee7eb9c214409b6750ea37a249a7e8daf10958e874c74ba368eb27c87bce1ad3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 190 [bl 83,rd 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x6492a520c954324a55 13 0xe080d1610140d0c090f (Cut.rapid 240 0x2449b116689265586d51848baca326cdee70f5558897b89b126eb739fc7b9e2518398757ba6c9155b3c418eb225e23f4f10f2eb7787491222d2af16787125445a24f10022e8f54e9fa43e1aeb7382ea44651ea791d6489bc3d94a8313648aadee8f0a541852a2452bd44db45fa3a44ebd5e23a49120e9b296060de4360a1e5f717113071ea22c84a0e1ae7758e9212711f689435a69f1f6112ab7b86f13e0046f1e526fb758993a4f51323acde950014b51d1b5f637a25e2d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 190 [rd 122,bl 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x32a923249491924a8352a86494c8d28d29525 14 0x40d0c0906130e12091017 (Cut.rapid 240 0x87a9cd739c7d8a39f49d7387d5587ca4c008ceab46b7c20cab7f889295cef70a7274539f62a1f51243cf61f60e43c52a7c28d1aa77e843df61bc87bfd1aa7818fd0de3c9ce1bc7b789f473a7443c9149a343eaadbee113e004a73bcf737e0a14a9f7d91a40c008ce4a93a1fd1adf5592d11e7d2349d22a4494af70930027f4e88f46badced104f96de213f053780090f779ae3adee8f00245800a148152800c14f13e85f4ea7d0637c6fa75562ac3e932779be7b8eb6ba3c3fe3a3fd228786f6b8ff79a9d1ad9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 190 [rd 82,bl 122,bl 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x6492920d54c924949 10 0x7140d070a0d0e (Cut.rapid 240 0x1192340088b778fd4f99e6fc143f53efb14628e1a27dbe27c3b85737a8c37a4c47a0c3aa2dfae71be24dae212004fb0d4fb4c00a1e759a627c47b9dfa13f0334e1a28c9f2028f82b8434c69c94fa4a81f53f0574b64678f734dce3acd38e89f1466988375b9e1a19ea308d7ba3c3ea7e0ad1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 190 [rd 78,bl 82,bl 122,bl 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0xd4a481a54a5 6 0x130c0d (Cut.rapid 240 0x8f1f467a6c3ccf734d038ab5c003054793eeb0fa1569b7e8eb82b6427dd613eeb8a8832343eaadfad11261ceeb478eb4f8cf4287d3a92a8a827d0637c00c5485559f428a55fa1f447a560ae1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 190 [bl 78,bl 82,bl 122,bl 106,bl 110,rd 84,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x32434a86a919a4a48692548ca49254324a4a5 10 0xc130e0f0f0c090000 (Cut.rapid 240 0x4d136474800ba4d93ebfc002a774bac47896379fe34526e10a7398010026f20cab3e8e720c33aad2220db223c004f24188f738df55a25c221e7913e83688008e6ff1fe9114eeb0a73eb64d10ff0970d5391ee146bf4758fb29dfe2ad9e22ad73ac4db3dd214ef119e53c0c53bacd3708539f4eb26c008e63e936d1037a9c8f75b641fe8d1d70d538eb47b860a10655a6cd910623d56d111633d1e55b85fa95).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 190 [rd 79,rd 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x692529 7 0xc05070b (Cut.rapid 240 0xef32b549d0eadd032a443ca1dba771ba830fd6a86d12275195ba215da891c2405aa00307224eb10f3cb3dea49c7fc2c7c8f2e16e9f44383c9fdae1d5c2ad).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 190 [bl 79,rd 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x352492490692a5 13 0x60c0f100c180d060d0f (Cut.rapid 240 0x16fa4c8708770bfc3eb9ccf0e73b9170d156859fe1f43eb74d51256e9256a9b4488fa8b67c0c1fe7389b6b9f5da1ee899fe1fc636b9944d8776b9d5ba26cff1dad71fee156be43f8ff3d5ce6f9093fcf53854e1fedd13a4686723af73ebd59e0991f5ba7695a630ee9b22a7a9da4e90f56b84478ce2fa340f2896a8dd7a93a7f6bb6c4e95a1fe3fd0ead6c8851ae0062a3fd09679d69d7485f10f1514222cfacf0793b87d3387d43a24378fb43badaaef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b40 : PLift (Family 190 [rd 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x35495249069525 12 0x120e110f111414120e (Cut.rapid 240 0x2b50eef14af735c4e87952a7c22daacf116688f56d91f0817ab3c40b7c0030d43bbc21d1640bfcd791a34468770f546a9d2241837a9c43bfd5a3fc7fa05ae1f43e87d529bc3e9aa1e54a834fbec8b94a678833b8750fa6720d1619e6bbd5f2235a21f46f14a834fc147f89d2c83e87d40b54ce0facf418ea3bc7fa1c68b3d5a3bc816ba843fcd710e2a1fe9f08735e46ef2f8439ae8d0776bab5f23548d10a36d22ad67aac26221e3af96f893539036b8871230d14e810ea005f281a2dfe1ee7ab448123a7fa2d9e49c205ea75c1c81b5c3fbfd3edd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b41 : PLift (Family 190 [rd 110,rd 126,bl 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0xd25490ca929 8 0x7110e080b (Cut.rapid 240 0x11248b9ccf4340028b1dc40a9dff031ee1e59ed114e0faa52459e1f447c948b27256922a77fb6c67a2643dc24d40090341c95fe37d2223c3bb7d4af90f91e4fa1f4791166d438795287f9dd229f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b42 : PLift (Family 190 [bl 110,rd 126,bl 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 13 0x909040911060c160d170b09 (Cut.rapid 240 0x4f8875088b1dc2fa7d06850eb102cf4186d50a744589b3ac45bfdde29c916da344f8f927dcea519e7c8ee21ecf13a86b9d1645c2751a5588550b7c3c88522556cf142a76d84291e1a53ae70851f68956aad3ee115620d0114e91468e74e9191ce77c0455a443ba0d0a11e4192220602e75288136cf9568ad0e93e4faab4fbb411e3ad4e5513641dc30519ef5468ab154439e55a0f2df1069f10655b3d3a33cad27c75a0d0ad11ea2ac679e4fa1367a9e47aa32832c88368877aad1222542d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b43 : PLift (Family 190 [rd 117,bl 126,bl 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a4929 11 0xe0f080716100d07 (Cut.rapid 240 0x4fa0e12a5274458739068b1ce9f4e8e913f0d5288d56b84738cf8a87c830a7dcf0d5282159f0d1f273c555a1e5ead1116409a24344188f48a2c80b45ce1ce834fbb40031943437c0d021e4831426f39d161098783cc255a41b9da221c42a8483126439e41d50a489bdde15a791bc779c23fa0d3ed5048a061a81818d153cb9da20fe651b470a2a792453edd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b44 : PLift (Family 190 [rd 111,bl 117,bl 126,bl 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0xc924a94864a34a525 8 0x1312150c05 (Cut.rapid 240 0x10511af513a46a9412245a35ea214911ff0956836a347f9e54a2843cbd53ae108d7a8fb39c8d529150027d9ce508f255c255a4543c956f54eb444e86b93b234694214adb3e4ad2447fa7dce112810fa6d1123ea7d56ed22a294009ae49d4a9f13e0054a6bc844fc54f2137034e84dbe522dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b45 : PLift (Family 190 [bl 111,bl 117,bl 126,bl 108,bl 120,rd 81,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 8 0x100b100d0c0f11 (Cut.rapid 240 0x1274586d86b9c1bca14d8893fb6c27515829f6ef1426a8f96b90d11283112912b5ceed1ea768915283e91677b3d3ae912127515939153b626274718cf73ab6122344290b8ab9d05529ead10894d9ae2261bd4a6bc84f236c6d9e48e9ae6d8a852c3485c0c7a8a585b44db21aff4e83bc348a87723e32db09b7fc0c18ce681be522dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b46 : PLift (Family 190 [rd 111,rd 78,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x699492486695251a49249432924a9 11 0x12170b030c0c100c (Cut.rapid 240 0xa340090ea1204950509e5c2ef36c8095ad10d14687ea2ad11b6ed508008013f8cedb7883d90f030f2d16e874b6c80b45ce9b001779b636d4236d1a36c73a55c236c957688b6e91505950bf47ab75a28f0e7328f21c4008693894c3698c488e235cfe651321fe521c6325114a796ea7c3d99e20687123779b67f1ae9f7683e8e29f0e643a55c21ae9f40dba3744250efd1361ccfe43bd5a2ab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b47 : PLift (Family 190 [rd 117,bl 111,rd 78,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x35248349492349541a9490d469495 14 0x6040d0d100c140f110a08 (Cut.rapid 240 0x133bbc4a8e1345de7f35c3f9ae12320ddee93459e9b0fa4c8f51f6e92c88339d1622f1942477ba441b848cb748cbb52a234a110efb10e1651a005427d9baff1f6ef3dc79c3c31a560061e445e615602e768a3c748fe788388fed107f35801319941fdda1c5c2215a25b7387d0faad0fae13b41fcfad13c90d1331925321057271323e87d45927150fb031da264faf16e8dd3a43cbb4d106e631c47a80174bbc005a245dd2fd1ce43d271f7171f6e71b9162db843e9fd069f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b48 : PLift (Family 190 [bl 117,bl 111,rd 78,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0xc9528352929034a4a95 17 0xd05050f0e05050b0e110a0e090d (Cut.rapid 240 0x36cd511977ba450b4422d0e6b8fedd08b739da0838a8f54259ee7689190fee77487321cd70e645b3c769fdba9b1de1dc871fdda1decf7483fceed733c40a1c7f6eaac508ef7487b295da1ea5f1367b1cecf295a21368b1fed16ea3c1dd9e438ef3f845b9c45a1c7b801254db3fb5c1f4feef4983fe068721e3bb5c002db3e9da7f0f73087307e7f3ea12cf0fe2846dba59e8b4d83759f0336c1f4f66e99e950f6265c2ef0ff8a8f66e85b2848367a2d1e16c33cb63b4cf030ed569063a4005c21e5ab07106cf1fedd3e9fc2d9ba41a2d3ef1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b49 : PLift (Family 190 [rd 79,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 3 0x304 (Cut.rapid 240 0x796abec76bc47eb9c16dfe789c6dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b50 : PLift (Family 190 [rd 106,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x35286a9 3 0x0 (Cut.rapid 240 0x86800bbd2653bec53800a4ddef112ae7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b51 : PLift (Family 190 [rd 118,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x6a34d5 3 0x0 (Cut.rapid 240 0x22c8107f73a6c002956b800a2c00a55ce8f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b52 : PLift (Family 190 [rd 77,bl 118,bl 71,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b53 : PLift (Family 190 [rd 82,bl 77,bl 112,bl 118,bl 71,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b54 : PLift (Family 190 [rd 67,bl 82,bl 107,bl 77,bl 112,bl 118,bl 71,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b55 : PLift (Family 190 [rd 62,bl 67,bl 122,bl 82,bl 107,bl 77,bl 112,bl 118,bl 71,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b56 : PLift (Family 190 [bl 62,bl 127,bl 67,bl 122,bl 82,bl 107,bl 77,bl 112,bl 118,bl 71,bl 106,bl 83,bl 79,bl 110,bl 78,bl 111,bl 81,bl 108,bl 84,bl 105,bl 87,bl 102,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 88,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 190 (gapUnits 88 101) :=
  orientAll [87,84,81,78,79,106,118,77,82,67,62] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=110) (by decide) (branchFamily (i:=84) (by decide) (branchFamily (i:=65) (by decide) b0.down (branchFamily (i:=121) (by decide) b1.down b2.down)) (branchFamily (i:=109) (by decide) b3.down (branchFamily (i:=79) (by decide) b4.down (branchFamily (i:=74) (by decide) b5.down (branchFamily (i:=104) (by decide) b6.down (branchFamily (i:=69) (by decide) b7.down b8.down)))))) (branchFamily (i:=102) (by decide) (branchFamily (i:=68) (by decide) b9.down (branchFamily (i:=80) (by decide) b10.down (branchFamily (i:=104) (by decide) b11.down (branchFamily (i:=122) (by decide) b12.down b13.down)))) (branchFamily (i:=106) (by decide) (branchFamily (i:=105) (by decide) b14.down (branchFamily (i:=120) (by decide) b15.down b16.down)) (branchFamily (i:=118) (by decide) (branchFamily (i:=74) (by decide) b17.down (branchFamily (i:=82) (by decide) b18.down (branchFamily (i:=66) (by decide) b19.down b20.down))) (branchFamily (i:=104) (by decide) b21.down (branchFamily (i:=108) (by decide) (branchFamily (i:=82) (by decide) b22.down b23.down) (branchFamily (i:=112) (by decide) b24.down (branchFamily (i:=82) (by decide) b25.down b26.down)))))))),
    by decide, (branchFamily (i:=110) (by decide) (branchFamily (i:=107) (by decide) b27.down (branchFamily (i:=79) (by decide) b28.down (branchFamily (i:=83) (by decide) b29.down (branchFamily (i:=71) (by decide) b30.down b31.down)))) (branchFamily (i:=106) (by decide) (branchFamily (i:=83) (by decide) b32.down b33.down) (branchFamily (i:=122) (by decide) b34.down (branchFamily (i:=82) (by decide) b35.down (branchFamily (i:=78) (by decide) b36.down b37.down))))),
    by decide, (branchFamily (i:=120) (by decide) (branchFamily (i:=79) (by decide) b38.down b39.down) (branchFamily (i:=108) (by decide) b40.down (branchFamily (i:=126) (by decide) (branchFamily (i:=110) (by decide) b41.down b42.down) (branchFamily (i:=117) (by decide) b43.down (branchFamily (i:=111) (by decide) b44.down b45.down))))),
    by decide, (branchFamily (i:=111) (by decide) b46.down (branchFamily (i:=117) (by decide) b47.down b48.down)),
    by decide, b49.down,
    by decide, b50.down,
    by decide, b51.down,
    by decide, b52.down,
    by decide, b53.down,
    by decide, b54.down,
    by decide, b55.down,
    b56.down⟩

end PackGap13

namespace PackGap14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 189 [rd 57,rd 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x3529246529 5 0xa180f (Cut.rapid 240 0x3b43ebcc798d590a2c85882bfc00bce563b6429534441cf785b943fc44bcdfa3fd07709a641c2eb8cd12b616f90ed43a1655801485fe334e925430a1de6ef1193f50b235ee49c8e0a68d2b8fd4b8611d50edb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 189 [bl 57,rd 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x160f1b131816 (Cut.rapid 240 0xdb1ca8723c69a7c408ea438e137aac12a4f9d50e5310b689ca10ce334d0221c976d9de2053e6b0812acde4f89934475478790ce3e9850e6306a90e468982b9fefd298f906d7eb6dc610227cf24f1df1513e569aecd11e61318449bde68b1022042c902fd1030b1c8811b51a0c2244d62b94eff23c30b54811eeab3190b102f338440be47c88183b54779a2ff699ec1de6b7f8f91be929d2ed3f479b3502479c61eee50daef1f6d124a7ebe5561f43e9343790c379adaa83).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 189 [rd 85,bl 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x695249 9 0x17120c090f130d (Cut.rapid 240 0x6d0f572859549ec751ea8110e3d8e3002d318cead10c22344e91a598088d1da817a837a05d26e877a05a2771ea779ca7c8e9549053e466a0b0b68a0c1a2831d5520ea774c8d21042bb84f220d220d66fbf421a3502204729cc7285379a1c779dcc295046c5c469faf94a8f77282b9cc876d9a23dc3a8d6871ee2b8e5439cdde1842990b769a25538439a34ee1a2731e66f1dd5289).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 189 [rd 105,bl 85,bl 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x1a5492464a4929 6 0x16131f13 (Cut.rapid 240 0x27c2548127df7171ca0031f45da30b3bc225ca5486f21d2a2b53ee10874a8877793ed511e23dba21645d0e61204fa1ec8727d1220e8768be4418013852939843a548329c439f5aa1527d4e87b47887bd44393a4494ee940bcc225f23d47d22441ab5de1f482a25521064390533a24ad20a38d0e7d4f848906631066f07d33a7c4ca1d2a1ac83107050598ea1da2ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 189 [rd 110,bl 105,bl 85,bl 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x1a94a48652495 5 0xf1014 (Cut.rapid 240 0x3fc9f20a1a4911e5f21229527e4e631a24f8005fed11fe9f2389131c648092a7293e445f2fd0c2186423fd2a1cccf728794f9f28d2421f4809cd9e23df2002244c6771bc799ec339cc3792268a0dfea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 189 [rd 70,bl 110,bl 105,bl 85,bl 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a46aa1a34a4a9 9 0xf0e0d180f1413 (Cut.rapid 240 0xe3539064788f268cb010ee204a94191ef51022051e1fe8122f0f3ec26c150653ba4408c27d053d84829fb491c6e90c6f510625cde53c6502001a4c148ba467da0a27e1ef50de339ca3fe1e14d3e005e71930a544388f898772188f799c613a772987d518813d865152174ee9d38c228de81418e5002950c2005da37c643ec3c799cafb39a2448871a24a7062164a2573c879a2c7fa7c318ff39a5487b6cc2ad).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 189 [bl 70,bl 110,bl 105,bl 85,bl 80,rd 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a6a4929064aa4355 14 0xe0d0e111111090b090a0914 (Cut.rapid 240 0x1222b5c2db1da7f87b79bbc384f6a90e628c8b9cdc22255227c155fa70a5474aa60a6f0004e6db002ef568957993e36c9f1ae798614fa560a29c31a7c798c28b06dbbce14a9ce1e791e643db627c8095a398585140438e02790ca9111e15d2a817e89f0f61f5c6184e6db10ef37786d994ad0733c902957087b23c3ba54719e67d54a5c40616346463843e9d2f31eeff13acf8788b0e61b502549bc4fbb4404f7678011d2cd1eeed7fb4632102f9152f313e54bfccf7d8f5254f90814a9a44f9e427c812a87b3e5c28906931a16d100179aa60a83).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 189 [rd 105,rd 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x1a91a52324a525 5 0x161a15 (Cut.rapid 240 0x10e4fbd53a21d4e3ec53bd616e11123bc47523077194ef904193e48a1dc64547cb351220c41a7c874ebfc24606003035593e27c0096441a16161230342e3e002908e53688748c0c4ec2e2e20a8777841a7446d3e19d06cd24448c85feed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 189 [rd 85,bl 105,rd 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xd29926494949249 5 0x12110b (Cut.rapid 240 0x170a426d0028c8cf388013b4cf225c27788785a44858837082cc85de74a74225d2a90da4895220d3adf0e96784b90e9110e6d718ef4ec247190b20ddacd1de1029d0ba897089d6a91913307112ef7699e20c8f21c83a2616e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 189 [rd 80,bl 85,bl 105,rd 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x10150d (Cut.rapid 240 0x1c6ff2127f8837b8f72ac64485da7b8ff1caed3de4e3de6a6312213ee31c6911b6123fd9a225cae110310ee576884b6dee1ca48a1dc6ef0e52da428787b0ea8f0e367a0cda3b5230b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 189 [rd 110,bl 80,bl 85,bl 105,rd 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x19255249 6 0x120f0914 (Cut.rapid 240 0x3b49c99aff1ee0ea4296469264008ca2d906919398c2147b9f2913188499aff23c640b648bfc84b6dc61ecdb4e87ba7439b9509679c4759011fe9d84820cb687bfd9ae10f621e48bddb640480bddfe3ec39bdd9ea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 189 [bl 110,bl 80,bl 85,bl 105,rd 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x64948c94949 9 0x1219100d070a12 (Cut.rapid 240 0xe10027b9d666bb42253a48952cf00142c44b85da2a59e39453912e12a60a6f24619a3354e4bd3ae11c277bb4f6274ed1f2e3438e34f87db3509153030a981905719272a4e6f76d824606e11c43a4faa967a5c548ff1fef710ee3122ed358e5334a93a8ff448871ee40c43bae32d51eeed3fd3a1d6425d30f13afb1130507b9c5ca38d223a4f74ec659e83).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 189 [rd 83,rd 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x19254920d4a43494a9 8 0x11120c0b1710 (Cut.rapid 240 0xcd206004990b2792461a7712d3c8634890d4e879848971e474a364221c50ba474c15fa8110a448fb2848d488e33c99a8b0c22072f3550b22af94890d08d319e6fd3c8752b48bc3d9a950890ae3180137c2c38a1a87698249c48946835a040050e46616799cc79c3542e5071bfd9a1e456c8491818f38482c92344a3479285fadb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 189 [rd 68,bl 83,rd 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xca928654a3469a8ca51a86a4a5 12 0xa0012190f020a0e091917 (Cut.rapid 240 0xf94843b9054593e2ae42850ab90a443b869c853e3d5029d09f509561bd1a6f84fa844fa35d61bc9f69c543be5a4b60a568ab7687727dba4ec247a85d1069d0de8d829033ad096eaa48b8df202fb43db63750f00242bed3e15c79bed160deab43c6dbec37c1552fd05995887418f9568db80921798db0de95002379de1e1bc22e3e35c148bb742da84d30a630c3d3ecd07b4093a4780139800a04009ccde19c008877da74439cd061ac670d68f002735087b2043d8017da743ba3c734687690b7d9dd56e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 189 [rd 78,bl 68,bl 83,rd 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x69250ca9290ca4694a1a55 5 0x90a12 (Cut.rapid 240 0x1ba37cca9f0caef24481001298e9849056f9f6a9079002414f699328fb749092643c8c2a96e9dc4c9528f12e3b8ab7789937d021edca25c009025742c004f274a343c9edb637c0052e6ec253e71).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 189 [rd 103,bl 78,bl 68,bl 83,rd 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x19130c (Cut.rapid 240 0x11522a9110a488f541496c34f2df10d4150a3cbac24887ba5021ad2227c8795c6d93e711168321e43cae42cea953cbf427c81418e240c9f5689f50c244c88d38881c3542e506f1cd2aa9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 189 [bl 103,bl 78,bl 68,bl 83,rd 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 11 0x30f170f03060f15130e (Cut.rapid 240 0x4246dbf4cd15641aa4285022a43db34ca21ce6284ae2844cb751e106650ba36dfa25d9a711521e5fa9510a34d024cab437932a1859d42c87b328916e83da651e4a8815684542c409ec40a7cd623ca13a8651ca9919a429ca394daa113e792bbb44150a2662a21c97c1c469dc974884fc55a64b51575843a2c43d16570de459d5fa1bc811c44f8ea7921e996683ba647993e8b5486a9f2f312f0b36c809e642d5a8721e83a7e12e3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 189 [rd 116,bl 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xca494355286494941a9aa1a4943494a8352a9 9 0xe1616170d0d0a (Cut.rapid 240 0xe3112f936c1c53af311a2247755b3c42454d055640d098c8549ac42e1254b3c0051729883849323ea7438942002e546a9e1e09135bb43ea7479a9da6d50f924e7e95301212ed35800a1a558e6e53f43cceea9678852647e9e4458009e4c6004ee91539090e2234e6e50017c9b6678a77fbf47f80094cf31cd9e3fe02a944812e7179b94db1fa9f0009ece280aa53add079935c63fced3587da04799c53a0f2f93fd4e0f2f91f6ff0877d89987bcd12cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 189 [rd 102,bl 116,bl 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x190a0f1514 (Cut.rapid 240 0x43c39a35b611b4f9028d13e4c502d37ca244495a354f3388771de45e32f73b4a708169a25f237622990db728db7688cbb62210f71912db3cc8e8ef729e64fbb61206d3088b2bb8c7290b6d9de6b1164643cb8db6a71de8980a84185ee4e88b4244ac45c63cc71a0c4b9c46e9c68f809013cc41be512a9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 189 [rd 106,bl 102,bl 116,bl 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x1a524a49 8 0x110e130b0a11 (Cut.rapid 240 0x1c653a5cd307155800bb4a76989d1c5ba1846ea9df214f0f37602911e631a16374e26983eb4df20ef72aacdd80a643dcef489ca3b5fa3b4f220e359c667843bcd4ee53f632216779847ebb448b8c4287148a9df210ee53f602a10ab3088b11630c6445c44419570971841b753a2559ea9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 189 [bl 106,bl 102,bl 116,bl 112,bl 104,bl 108,rd 82,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x692490d4a925 13 0xb0a071107091306070510 (Cut.rapid 240 0xa722440a441cce34b9a69910e448d335901678891da6b398ed86909216f971a84798e3156f77c9b625cab42444c659e23602a91164f9b6235ca234d323e38bf5f20026313ed313eff1cacf09738b6c5589f7f9b701000bfd4e235c6f9489091ca245f2631c4d34c87fa44fd39411adb728ab7ec046983eb8c79a9dfaf91a7095091f0736d884a45fe79bdc20df2e31093ddfe6dc041cdee3de123ec48bdcf3908991fa7d1c48980b3d52dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 189 [rd 112,rd 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x130d10110f (Cut.rapid 240 0x40c3652a28e0a6f15221d3a2247ca1dfa21612dd0f61f6872988791a0622487718e69707b6d87f0f685828852054613a86b950ea110a5486dc35b2152817e836e0651c3451a048191f829cdca8d13a20a9d3d91a4393e2452a1ea9d2447cb944abf50283).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 189 [bl 112,rd 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x1a494a525 12 0x907100f130f1613120e (Cut.rapid 240 0x868e7194ca5c8323241486c05528d0997191186876a1d3a42502a1122394f9425424241cce24d91a3fb95320e68d2029954b74768db0fd6e942f94388dbb53e1e497284ea12a3f952fb095388e53f952dd21a6da84734c861284651fb1b3fc7d8ed30935808ed50c341755243d1912afb6d9cd1ad90850fea12443ca75da12e42be47ebb53e142f91f6244509a632ed0da374e33b4f3054382a60adf374eb000a549b284976c8794ebb484b8cea1ee9707f6ca846f915759dafb206dd206e54c90513aed1f6fd39502d1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 189 [rd 70,rd 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a5326a5 6 0x80d0d0e (Cut.rapid 240 0x40c76bc43fdc6538fb44bf4264f73094e718a344b948a94e1cc1b8f2f17b899244792a5c6dd22a3fc87c34f17c8870ee5b0cea34484580189c3445b8d2e0047dbfc00c34f63ec86a5c3e9177dc54e6d9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 189 [bl 70,rd 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 10 0x150a140c150f0f0f1a (Cut.rapid 240 0xd10ee4b8d7010d14bb8c549c29d1c2ed0a96e8a11daf1728f170a242d8f25092ed91f2488dd25da20f61a4e6976c8690f6751123d9baed0fd689b272be54225c4ba443753a3a8656ca847d8e5508de8970a1c3c9f61940aae13d8b69d222225ca688897090f6c9cce34b886b6444b954207721d3e85c54f910e42ce69712e37a247b8f7879ede24049d33480b943d8a97cbdcf16ea6416de2509011ee6d13a7b22444be59a4147e93a7ba84f16887b216891f66514e22453aa60a14e7b225e26f1c64e8a944a85ca81).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 189 [rd 67,rd 112,bl 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x3494a434925464a4925 8 0xb090a131208 (Cut.rapid 240 0x99040a84fe21a9135c04428a10f69978bb4488dd25dfa2659a376123bde2e3000bf4f13951a1a4916ea9c4094234829a5d329d0eb1447b788951d52e0030d3bc9f3e439b9542d90974e8e3488012444ba761227c46a55b2102fb13b057e88166835a7c8fbe482bbde21bdca89).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 189 [bl 67,rd 112,bl 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xc9254925 11 0x190809131217101609 (Cut.rapid 240 0x25c6993e421e2d33752a112d32849766bcc328d950bfc435b276a02718d98b895335e61a5fe226166f0970aa65358d323ef1828d9669ec2264221453912e51c60caa7208baa9828573fd4614e1ccf344b9471aa48b90d3f5fed94aa347f883768836c881102834e9c6212ed1524bb8c891069d13a23e9d3fce3448cc00a02768834e9c64f828ed12ee30c69d12e41b652a42c7fa24d911240a7445b8d9a13a3adb2719c4429a4810ff0b70b7da254607f2253add206a125c12c78bb52e8310f4bb8cd69f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 189 [rd 79,bl 112,bl 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x19549249 9 0xa090715190910 (Cut.rapid 240 0x240de2e58fa2472c2d010ae2844aa35fe0e295788579989541946d90957894247dca6e89768b8c47de26b897718e36e89d7288e8794c8871e6229d09595925908957cbc4285321e51aff6cbcc789014489707b2a8493ebc5320d244c14348fe44a1c349ad421d48913a9910aa16e84bb4c25d3234b94fd21683bc5a2484374973cb4425cae20dfe610f2a12164abc5b2ed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 189 [bl 79,bl 112,bl 109,bl 103,rd 86,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x64a4a64924a5 8 0x12060c0c0709 (Cut.rapid 240 0x788fb899eea925413a97284f16c8a971b344aa0612af1549f2dd25240905718870fa8978843a5d3ae50008f57c9de7722c956c80134c3dc8425caa32a449d1f6d911585bc5a245c509e2f30ca4b9427891a8707f789edcaed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 189 [rd 74,rd 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a35232524a4a1a694929 5 0xe0f12 (Cut.rapid 240 0xfb4340030b3f91f00273449053f47dbd50d6c8009161dcc6f336c6f3fd4e718771cd9e8d000c3c00bc4fb868859d60a3c59e6ea641aefd8f8fd8587d9dc834e88321e7771837a247d8de776c8671f6819dd9eab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 189 [bl 74,rd 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a4932494924349292a1925252464a649295 11 0x110f090a1313131713 (Cut.rapid 240 0x204ab3d42260a285b642b94224f238db638c53a1455c55d2728a70ff3ed4edb7a847a026519e4194ee91c6a11f68982a343d800c151a4f9564c8011e475c14db136021f73d405120fe40cf6cf2127daad421ec86aac9f68840881559ac559e44fc1447b6dea2143ed0afd0014c8834f903558a746c544c8f6f51324fc15d29d122002869fe719b471a14358ee424ff41a753e20e891126d1c6851f69d5587738ca70f63f99e719b43f8e33b94e850f635d1e9d4c89f20c379fe33206e9002378e37f9e40099e7194e1ed125d36d1add).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 189 [rd 110,rd 103,bl 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 7 0x90d130a0f08 (Cut.rapid 240 0x1f4850ee9512e175561453f0510a1753ef90da0e9378792ba2c799ecca3dc7c9ee405b6e53e8730ca398ae9b29c771226b42887bc487be481c752a9907f9fc2c9ec838a66f508819ec789bd4e0de5b1e27b1ca734483cbc4913b86f18c6b9cd2a8d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 189 [bl 110,rd 103,bl 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x3491aa49 11 0xc08050e1207030806 (Cut.rapid 240 0xe90a11f5d3050013a91a2ac8d7e8009d60a951ee7d8752048d7e8fb1e63aa84524ea7d82a741e2994eb4407d87922992044c96c6f7889506b7187d399d43287b1c65b0ba733ea052e1a4359d43590a0f65b3e93a815089d20250a143c47bc0532408f7888a17c8e9829f44c9f2955587892380a24379b61bdeea10eee906f39a551ae5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 189 [rd 109,bl 103,bl 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xd4a4a9 10 0x1516100e020b080a (Cut.rapid 240 0x4ca74515151d4957ea0a45c7da9c8f1327d255ea8d03f9d53a0ea9d4f932d11121cd2e508a14286f0f6a11ee71a5cfa28438a5d3a0e35092e7d2753e2741ccfa974c81cd129d1114b85d20512405f27d5587194ef900096cfa39a5c4e9ec8946b9435c428faf77c87fc153e1fce30fe9d05b3e8f6a74c89d1caa7202e32321f60248bdd1add).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 189 [rd 85,bl 109,bl 103,bl 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x329491a943524a8c92486925295 9 0xe130c0b0c0e12 (Cut.rapid 240 0x14d48e0a9d08d7ca54107719129582b444481bcea9741c894a8811f5ee3dc809b2004a14e9ee7b0fa1f53a5f0e33e8f74aa5c4e80180c1c3e861344ba898284d0d68e8017ea14285ee8d0d67d0de88a55f2e50e90fe1f5ee5d469320917ba64185ee8d7f835b8c4487d9a87d378917fbddf20047d2548510a1f53a691a21f602990611c80090444c046fa8461259fe8d1760add).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 189 [bl 85,bl 109,bl 103,bl 112,rd 84,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xd2540d25295 6 0xa0b1116 (Cut.rapid 240 0x2ba5cfa1f495468974eb9430898a55b21ee4b1e25771800cd43cca481c153add11f12ee312e9d898892760a749b22644ec15ba2342054242800a0450b8cf13e83ec4d053a51ae503ec7cff71b75f29f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 189 [rd 79,rd 110,rd 80,bl 84,bl 104,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0x140e11 (Cut.rapid 240 0x764ac9b2bc344c8d97c9b6709070fa41d32f30eb0367875215daf11f679843a260640484bb60eab22a425da1e7056cbfc37cae51cce1da386131f10aff1f2df4392e41484b860ee3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b37 : PLift (Family 189 [bl 79,rd 110,rd 80,bl 84,bl 104,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0xd254a49 9 0xd12080a0f0d20 (Cut.rapid 240 0x3e48b2540ea912129d4a89521516871f235d1621d2a38cf91ae8b0013c90a78a55c2395e699122428da21c435b2215e28d4583aa647ca35ca3843c4fe709d49907f78a352acf1b21ef0336837bdccf3cd05729053e4ed3852aab0f61f4851fc1fe12755584892b093dc7cbf4e50b2754384289b3ac243abc43f936e54c885274f708f38df221602e5092c0d9e495ee1d5da4452b539c61551222602f11178092771bf51adb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b38 : PLift (Family 189 [bl 110,rd 80,bl 84,bl 104,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x6a94906a525 11 0x50708080b0613100d (Cut.rapid 240 0xba9f36cfd0cf7c8831f69f7085580146b85fa33c79a0e9f82a545588167881415b69d07bbe5562748167840a8c950de87708991f24c9f4751f28d6db941e6435ca810fe204c6756781cdca9d0f7729b67510695558f30fe4a8013eb94778da41cc6754c88122ce5254db4686d0c61b6321b4a62060e95083409d53eed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b39 : PLift (Family 189 [bl 80,bl 108,bl 84,bl 104,bl 86,bl 102,bl 82,bl 106,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 87,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 189 (gapUnits 87 101) :=
  orientAll [82,86,84,80] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=108) (by decide) (branchFamily (i:=80) (by decide) (branchFamily (i:=57) (by decide) b0.down b1.down) (branchFamily (i:=85) (by decide) b2.down (branchFamily (i:=105) (by decide) b3.down (branchFamily (i:=110) (by decide) b4.down (branchFamily (i:=70) (by decide) b5.down b6.down))))) (branchFamily (i:=104) (by decide) (branchFamily (i:=105) (by decide) b7.down (branchFamily (i:=85) (by decide) b8.down (branchFamily (i:=80) (by decide) b9.down (branchFamily (i:=110) (by decide) b10.down b11.down)))) (branchFamily (i:=112) (by decide) (branchFamily (i:=83) (by decide) b12.down (branchFamily (i:=68) (by decide) b13.down (branchFamily (i:=78) (by decide) b14.down (branchFamily (i:=103) (by decide) b15.down b16.down)))) (branchFamily (i:=116) (by decide) b17.down (branchFamily (i:=102) (by decide) b18.down (branchFamily (i:=106) (by decide) b19.down b20.down)))))),
    by decide, (branchFamily (i:=103) (by decide) (branchFamily (i:=112) (by decide) b21.down b22.down) (branchFamily (i:=109) (by decide) (branchFamily (i:=70) (by decide) b23.down b24.down) (branchFamily (i:=112) (by decide) (branchFamily (i:=67) (by decide) b25.down b26.down) (branchFamily (i:=79) (by decide) b27.down b28.down)))),
    by decide, (branchFamily (i:=112) (by decide) (branchFamily (i:=74) (by decide) b29.down b30.down) (branchFamily (i:=103) (by decide) (branchFamily (i:=110) (by decide) b31.down b32.down) (branchFamily (i:=109) (by decide) b33.down (branchFamily (i:=85) (by decide) b34.down b35.down)))),
    by decide, (branchFamily (i:=110) (by decide) (branchFamily (i:=79) (by decide) b36.down b37.down) b38.down),
    b39.down⟩

end PackGap14

namespace PackGap15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 188 [rd 106,rd 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1a551924948d24a5 7 0xc190606 (Cut.rapid 240 0x2acd313666aa42947d0e23ec84ba1f446a94d626db66690e8b0d626d2a2aca16690e7f0fa52884a247d668789f6849c50e970fa67a2e7f95245c0050619d1aff30a8c4389b848013bc51b3d0743cf17a9d60027d2949b21dfe3c59a79).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 188 [rd 127,bl 106,rd 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd4a1a925 10 0x70e110b0a0707 (Cut.rapid 240 0x831e5be235d6851be33aa41e5d69d0ea4c895378cd418f93c8755087ca1d1a1f2cd1c687559fc7d838a1c4cb35ba335060daa5508871faa53c8909e43eb6c918dd81a1d1a8b000a94f21b44c94a792752ad31e2002a57d8a50f2ed6e9a63b556a3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 188 [rd 85,bl 127,bl 106,rd 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 2 0x11 (Cut.rapid 240 0xa317c6f8f37aa128710f4287921cfe9b0694a8676d90e4e86b3f92e3bd46e11e645df2cd10a21288bcd2e3b546d7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 188 [bl 85,bl 127,bl 106,rd 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 12 0x81110100b110e0909120f (Cut.rapid 240 0x28cdf1be51bec142f36688d25dc30f34c709b643df23eca10f2d37690f1c2a110a51bec3c9c2d32bc6c0fea10ea9734dc23edf212efb284d3768145f276842a4dc29714628dd68d10e75a84d31d8fb1d6769c297087335c2a11d6d32bc346e83ca954214a43a5de648d0f6d8a134dc2e310e1214cb5de60970fe8777bac4cb34d77c907146d7768a33d410f07519d443a144ba55c2f10d248c4b9e25d4453226511678cd6d88307d17ce224cd29734dc234c21cd2dd0d26b9e5da9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 188 [rd 63,rd 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1a946494a41a95 6 0xd0e11 (Cut.rapid 240 0x9912ee135477132002a731876bdceef90d22e8913c8590d277518011f29b126913d5ee3ed0eef099679eee51e643df205d4c91aa724e877f8006269126d9ed1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 188 [rd 75,bl 63,rd 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd252925 10 0x50b0e0c121014 (Cut.rapid 240 0x1e66a8379c5f20e6611e291769c29510b6b86f7b9036788d87b941bdae1366f7b8f93861e294389cc39a6ce1679dc40cfb6791d23b0345dbe2346fa6c42b861edb046c0cfb678db87b447ba1e7e8991f6a5938878e8004de6f90b769650d7a8878492333c84bcdae0e2174f6591b4225ca4ea1295112499ddc2ef).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 188 [bl 75,bl 63,rd 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x32a5490354a5 12 0xe0f1b110b0a150815 (Cut.rapid 240 0x897a9c252a8c7c8771b4de40dfe2743c93a730b25285944a8dde8709169a3e09f1f0ed428f9489bdee21442a066712a737f82350a39522f30e6d5001245cae11223950af987a9c2343d90a4e922ed3852a7288507944a2a737784286d3bd22f77c8ed3fc318eef951b5c8191735c6f29ce6338737b8f712a6d9cd3a1b70f0ef031f6f74283c9173b4d1469066715c3dd2218d0a3852a6f51b3c28cbe2444aa14de214735380029146b6c52a54ce11217c89294b2db11a234797cb449514a21438a45f2709b50edf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 188 [rd 75,rd 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x352520d2a9 11 0xb090f080b0d110f (Cut.rapid 240 0x43cfb3f488bdd093e43e8d10d29543895529037083ca94af291a28b9097790f002fb6d83ab44529c288a544c915469dc72aa68a344a910e5291a95949cc3d820b5c6926c730e6793a8a91e5323946d1f2d12550e4049b23ad10f6e146c346d90e4987690d7099484b94f54c91d444005b64ab84ea9d14a4d90e3dc529e4ee484da40d0d10efb4a952d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 188 [bl 75,rd 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4a4c9486a9249 9 0xa091410130e (Cut.rapid 240 0x1759be33994d50026e91a732143ecce002dd39aa4445ba50a74439066e8fb469427f05490e4712ad76e8a92743a9fd421aa7f3ca6c21c9d21475aa46f1e5f62747faa5ba1e41f5be75aa51aa707d164e51eadb254a91d6d11de165b60e6e14a95268c651a1c26f1da15df21bdaa870fe21cde931d542254a93e5baa3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 188 [rd 82,bl 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x354940d252a9 10 0x1a12120d0d0f10 (Cut.rapid 240 0x7ba1cd71422351611af936d2242b7c214794387fb75be1bdae9b0790017dbfd0e1c27fbedbe21c43bfdaea30f61bdf626ced1c639bcc4890a1e516ff6e83c8de910ae854686f384d5000cbc69474e66abcda6a71a243db63847eb6c1a693768d1799c26dca4ca1deed0de8f88d8788777bcc8786177b84879dedb3990b3bc9fa3e878a177bcce111d87b6dc63cc234df073dd0f14212a792b8771b49530bbdaa97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 188 [rd 106,bl 82,bl 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x355069292929 10 0x5151910050e11 (Cut.rapid 240 0x518a369a4c5188b142937b9fc498005f6ff51a1c4384397c4f10e7f4989109ee13349b12687378f31eadb2348f9ec3b801279092f8e53fa4c2648b9688b7884f7da1c548712a59a4d9bdee0913c8e14a9b61f4fb669ec446863ad423861a7d8fa9321dde1ea8d1ee4359a6da4e1e9721e4b87f0ee2a4de6da5d3225cf6438970c6a305f3fcdea90c28b0f679895439fd1aa7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 188 [rd 109,bl 106,bl 82,bl 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1a50d49434a525 8 0xc1714150b (Cut.rapid 240 0x2344c87dc1c8e9f6f711a770914699d26df1424d8ff1fe510797897c8951a1c769c2498a94c8877d8f70f5459e27dbfc8aa46df46a9c6f8195db1d48887be59a002ed3e5ea27e0064eef37c348ea22d0a72c3dc24fc0063a70bbc7a9da15c9d70a3adf438cd3d4435be435de3c61ee14c8f710d38e0e21dee6f23a4b5c2ef21adf43d1a97).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 188 [rd 112,bl 109,bl 106,bl 82,bl 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd24a541a928d2525 10 0x180a16150e100b (Cut.rapid 240 0x419427f21e2a5a650b5c328a9255062a542df0de4fd0f69a9c328751ddf221e6f994f50de7554889c3d16729de970fe255be4d94e0f6194de3967a6b0cb210ee494f55491643dcb13116cd4ba64458194dea90de770e68b4b82ba2ce553829d16f5394ba22e779bc29d5229d16ff518004f6519163fa9c8b8f679a5d2a8d00054f0d3e451bbde20028b26c45a8d1a1fe519268b3954241c7c92adf12a729161b4954ebbd2e87).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 188 [bl 112,bl 109,bl 106,bl 82,bl 103,bl 85,bl 79,rd 108,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x349525 9 0xd100b0c0e12 (Cut.rapid 240 0x3ec4dbc4dd09ea11e26e87ca2dfe8707f1bd2a45b5c6e88522d1a69a9c4a8ee34c3dbeca13f90eef1e2df1ca1fa8737d1625e5d3dca321dde970509fdae4d8394f29d34c004f2468de7f538770ead122ca910ee51ae22cf24399aef4b8509fc0c2953f88745a6c788fe69a9c45a5dda99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 188 [rd 75,rd 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd2a9 8 0x90b120f09 (Cut.rapid 240 0x41439be4829f2932343990f6b9d69911d3a91a82b444d9aedd1224da12126f90e63d8fb49c44004ea3dc25d6d50e61f477918de1cdb640d323acfd0d30549839bf482bac868956a85d4ec0cf6414518736dbf44a94635c0ceae1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 188 [bl 75,rd 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x3292924324a86a4869291a6a95034aa4864955 11 0xa05070b0d1d0c11 (Cut.rapid 240 0xe10fe39b94004d772891689096abdc6883fb9dc2df11aeb1c20f2737282d86f374e6e181891385be1e43da35d6a720a0f216d02e712705285ca1bca170800a5a73a0af76a8005f27f1ae730813986f3fbf43f800be450c1484b55261fd32184009bc00c2502f704740b7dba9b06f0ce37b9d024688528437b9c41400c0cfd37a35c21d68d68853a346f6a88d0de0049b1cc6f84a05baa3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 188 [rd 83,rd 106,bl 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd2925 6 0x160c10 (Cut.rapid 240 0x19417ce247cea970e61ccea6f096379fe3a8e71270f3fcf73b86f3fa643283993d0f17da637a044b90f7887f7b8ff759ec489ae0029135de2699ee1ec5f1fc51bfdd68d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 188 [bl 83,rd 106,bl 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1a4d21a5249932524a8c99352a8324a4a1a9250d34a55 10 0x13170d14040e11 (Cut.rapid 240 0x1d47b8f67f11aa30f350801788f9425ba005f611aeb06f2b90f33b347dbdc7b9ddde0018fa2aeb3dccd1467b9dc00946004e126dca22d9a26c5f6989b4448fc25ee6f7387f116650ea3dcfea1234008fe004cd002e5879ee6f6ba4c799ce379b60fef3116e71eadb1bd1a0eb77a7475a1ee3212f71fcf61e2e1107789eef5001384f920b2177899879eecd000c7e0e87882c24d17b9deeb11f75800ca400c551f78845c45097bb5d2697).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 188 [rd 109,bl 106,bl 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x329541a4a529 6 0x190c11 (Cut.rapid 240 0x50bfd9a9302bb3526081728f966a4ccedf07b9e25f1ca004789ce1e235ee6f49b5c1d4ca3787b4c8004ca28cf237b9448946dd4085f1466f1a2ff37d1aa719a09d72c3c3ab7dc235c39b851a122e510f71b3478b853297).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 188 [rd 112,bl 109,bl 106,bl 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd26a90d24a41a951925290692928ca95 13 0xc09110a160b0e090d07 (Cut.rapid 240 0x7f0de970777387f7985f3d8a340cd33c4de002df20b03002eb7fa9c274e34b83fb9cff12e6f0e53c4fe2d91f759ed4e991d600305254a320acd3f8a320a7f7791f3fc788ca48400c15a63ad1b0f5389d10f458fe51bc4008d61cc7f4a946e534dae1bc378f18f84f3fc1c3fb9c89a4251b5d0f06d414379d59aef4b8810b27711220a7728b4c3390b39cee3f994830eaa109533800a1445a0475538ee3fa34949058f8013fe026f23647de24ea5dbe93).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 188 [bl 112,bl 109,bl 106,bl 103,rd 84,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xca64a490c92a49432943525250d249295 9 0x111206171c0e (Cut.rapid 240 0x6ba4c3e5caa7226759a26e877b8d9a9700126e0a0044dc6cf17c89b3acd7409051ee40be5ba415a20e53f8bb110012743f9946f889d488a048c86d2367568c141fd02f9668a3001255ae75a4c17cfa0027d7a88117dd66ba9c948a780b7475b451a1bc174fe35d3a9729c25dae405d69312621aa721a937587f0ff054db44004be489ae35d4e35d2e37d36dd0de1067f1bd264b87f1d67b53b3532e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 188 [rd 78,rd 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x32a9 6 0x100d07 (Cut.rapid 240 0xda6906d36cd236d12ab2123bcdb348df36d12870e2425423bc009b67734a4c6f9de3b87b21d1647dca21da23c487b7db699).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 188 [rd 68,bl 78,rd 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x3524c9286a49486a4946652695 6 0xe0d0e (Cut.rapid 240 0x145be4db07d66bbc008e615de228daae51a6002ef7899a1cc36b55ca6da648d000965de37db63c4cd4a82c9cdca870ef789be698010029ea9c8183977c2c00c0477bb5caab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 188 [bl 68,bl 78,rd 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xc9490694a5241aa4335546492525 15 0xe131209081305030d06060f (Cut.rapid 240 0x8185d77aac008da4aa1c750ab878696f8ea234ab3fc041dcd2528fd0e6004fe164aee5116f143877a4556ed1f23cd166d8fd3c5ce87843baccd77b8c244f1122e5468399c49152877344db39556a719a3f4cd348789ddf2335163accd20adf688a300134b35de43c87bc448877348912cb7db60e20da711cc64488e250c2438be4590b23b80100329279a5ca930ed6f88b6980140c7722c85bbc87b6de208721edb49c2c55c042e89e6da9c3f87b558aeed7286d22c9ec2c6da9c77b8c6d9d59a99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 188 [rd 104,bl 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x19252520d4a4941aa433546a52864a4a9 11 0xa10070c140a131a (Cut.rapid 240 0x4b475b943b4b2244f2f1087076cd3a8011df1b434e33491a76a4c7290f3bd9a1ca1553aeb0aa1d46f3f9decd738f110eeb76a6400182b4ccd71843baccd7c821ce628caee5768731dee379a9438dca7899a1cb0f206df00184bbe0a294cd132f10ea52c25ce0010029384b7c00526f1335f23bddaab21e7891314e4ec75be294008b21ecf2751ee690f1389de9966b6c5292726d09728439268ea447ba6c4392709788990fe779ec978fe445de870fe77a4dd6d5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 188 [rd 106,bl 104,bl 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 6 0x90c0d0e13 (Cut.rapid 240 0x3e4254e58483fb34eb7ca44818d31265292184b96021eeeb335f29910e1a4f94984f6d8eb33516a10777c8792644c9dc439326d7287b24c87458769e52a206d7136e72330f6d8f90d7379e44989543a2437a65def1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 188 [bl 106,bl 104,bl 112,rd 75,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x1aa1a4d4a81aa94346949434d4949481a9495 14 0xe101111100617120a070a (Cut.rapid 240 0x3b43c5260fe42daef955a241ac9320eab1cf0100149bc5da0018d9c6005e29314e23526114feab7ca441120024f34bb52624c499cce352a848983faadf20e65d0f66b0028710e004f65593c3e94a6b9d67722dda4a4a521f130e3838017780187c24949c6f51f2eb798358eb49994759118d8599495c3faac75a7413cfa4887f43bc5ce44c9f8be1ccde87b5db69914a12a91558f11e613b1173b953214adf09955b94f17c84cb944d92f6ba1ef16db74458a122444942936d824c7f7ca45561b6a152877b9c87800bbe1278bcc889e2db06d1dc78b6e161d5de3fbe532cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b27 : PLift (Family 188 [rd 104,rd 83,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 4 0xf1b18 (Cut.rapid 240 0x91146488eb76a4c4893a66a642449b5188d6f8691e434a4c9966b6c11aeb488871d6e71ee75b753a3dceb51b5439dca3944cb7d3a26c375da91698ff4143fbe59aab11a7288b215be122dd2ac16d0a26d16e766837a15a6a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b28 : PLift (Family 188 [bl 104,rd 83,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x64aa90352a1952506954a068d5490d2aa06924aa0d29295 11 0x1206080717160f13 (Cut.rapid 240 0x294932029121240d3a9900051f3fd02a36dbc4295024491629484aad2251be4558002ed558f339d4b094885580122526ed0a3245b624556811128d788559468108138d4a23400c3c899fd56917c8769ce2adf2911e618dce6da7532e50fe09b7cbc489518994e884800bec004e6ab7cb94376127cbac394729be1280b4c0de897284d91aa36d800a8ceb7cbc522d504994a1bdaaf944843bc4438e752800bdc72c3c4dc0cdf1fd56f9488e736c73c2400321216e56a841cfee5738916dbc40e2df3acf23fbe532cd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b29 : PLift (Family 188 [rd 85,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x34a940d2a928c924692aa1a494835495 9 0x121118101a0b (Cut.rapid 240 0x205eea334c4a8a110ea3087358874991218cfe917cb7c7b8f1519a6d509928dce39cef43873126f734c8a80097cef76a8c9d6b82850a00144926f9489bc408f94899c3c93a42c44926f948a1dbe3bc2643dbb489be522f7002408a3449424c800cbc76c4c89bdd22e73fb944c8f11f2910917b946e71f2ff43800a6469a4c9d1f2f76b901033a042f8ce9149be5be0817b800bfdbf031eee53e4fecd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b30 : PLift (Family 188 [rd 106,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0xd4949206a48d55 5 0x130f (Cut.rapid 240 0x439aea10fe28400bc5ae22c439fdce3c5d69113250a74244ee3fb4c2b87f488265ee739fda62853a9b0ef3e51221d221d672a1cd75087f234285ae930fe002f9409424888d002ef44a1de2a3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b31 : PLift (Family 188 [rd 110,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x40b9c9107f4ca746bb4c1da1cd4a917cb7c488935083fa45329b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b32 : PLift (Family 188 [rd 115,bl 110,bl 77,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x3349250d4a1a49a91a8d2695 4 0x16 (Cut.rapid 240 0x8018d887789121ea5f294874c87f40a2c00287509329d0ba0025d13c37b7c009fe2622c7cb7db61bc4c9dc009fdee0026527400a043fbc50e91).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b33 : PLift (Family 188 [rd 78,bl 115,bl 72,bl 110,bl 77,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b34 : PLift (Family 188 [rd 118,bl 78,bl 109,bl 115,bl 72,bl 110,bl 77,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x14adf35d428b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b35 : PLift (Family 188 [rd 66,bl 118,bl 69,bl 78,bl 109,bl 115,bl 72,bl 110,bl 77,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b36 : PLift (Family 188 [bl 66,bl 121,bl 118,bl 69,bl 78,bl 109,bl 115,bl 72,bl 110,bl 77,bl 106,bl 81,bl 85,bl 102,bl 83,bl 104,bl 75,bl 112,bl 84,bl 103,bl 108,bl 79,bl 87,bl 88,bl 89,bl 90,bl 91,bl 92,bl 93,bl 94,bl 95,bl 96,bl 97,bl 98,bl 99,bl 100,rd 86,rd 101]) :=
  ⟨complete plain (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 188 (gapUnits 86 101) :=
  orientAll [108,84,75,83,85,106,110,115,78,118,66] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=79) (by decide) (branchFamily (i:=106) (by decide) b0.down (branchFamily (i:=127) (by decide) b1.down (branchFamily (i:=85) (by decide) b2.down b3.down))) (branchFamily (i:=85) (by decide) (branchFamily (i:=63) (by decide) b4.down (branchFamily (i:=75) (by decide) b5.down b6.down)) (branchFamily (i:=103) (by decide) (branchFamily (i:=75) (by decide) b7.down b8.down) (branchFamily (i:=82) (by decide) b9.down (branchFamily (i:=106) (by decide) b10.down (branchFamily (i:=109) (by decide) b11.down (branchFamily (i:=112) (by decide) b12.down b13.down))))))),
    by decide, (branchFamily (i:=103) (by decide) (branchFamily (i:=75) (by decide) b14.down b15.down) (branchFamily (i:=106) (by decide) (branchFamily (i:=83) (by decide) b16.down b17.down) (branchFamily (i:=109) (by decide) b18.down (branchFamily (i:=112) (by decide) b19.down b20.down)))),
    by decide, (branchFamily (i:=112) (by decide) (branchFamily (i:=78) (by decide) b21.down (branchFamily (i:=68) (by decide) b22.down b23.down)) (branchFamily (i:=104) (by decide) b24.down (branchFamily (i:=106) (by decide) b25.down b26.down))),
    by decide, (branchFamily (i:=104) (by decide) b27.down b28.down),
    by decide, b29.down,
    by decide, b30.down,
    by decide, b31.down,
    by decide, b32.down,
    by decide, b33.down,
    by decide, b34.down,
    by decide, b35.down,
    b36.down⟩

end PackGap15

theorem broad : LongClosed 7 8 := by
  intro g lo hi
  rcases (show g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PackGap8.closeGap
  · exact PackGap9.closeGap
  · exact PackGap10.closeGap
  · exact PackGap11.closeGap
  · exact PackGap12.closeGap
  · exact PackGap13.closeGap
  · exact PackGap14.closeGap
  · exact PackGap15.closeGap

theorem centralRows : Available 7 94 := fun c bad =>
  Or.inr (supply (by decide) (by decide) (by decide) broad c bad)

namespace PackGap1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 218 [rd 116,rd 101,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x1c1713171a (Cut.rapid 240 0x7fad4d51aa1d47fa0d2b5ab0c4152a3fdaac710d5a899abdaa2d58208d80ae4ff4251d62bbc49e0a172e511557b558e11ac716e1f53e26e3b0f62bcc29dfe6f8912dcff20adf6289d2e482aa47dac58e2a49d26441883a393eb11524ec757ef516e6f8cf20adf11aaf6092745cfb15f0b40d7e15e9d1eab1304235277dae58eed1da3cc4bbbd8a21e9715e4150b6fbb445dfa8a92e87bbd82a5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 218 [rd 114,bl 116,rd 101,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x1c131313 (Cut.rapid 240 0x8c9ea972ccab040a3632af14a2961e1fdee6793e44d1f24efb22f1957b04539035b85ac75ee87b142e5134961e828ad2e4a57d846a96324251921e296331d50b1c41d0d6789b294b97b9050b993bed0d578f7619054645cbed8e24efb27e6387393c1c4b84ba864f1308726d4210e7f5cc0d7eed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 218 [rd 113,bl 114,bl 116,rd 101,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x13151b (Cut.rapid 240 0xab2d50f21a45dea70a2287a3a84a5c5090d455565a9093848ca2aa54bb0487899578fd1eb094364e4252ebf21e2adee9390d3d5094bb24779ee2bc4be1af70895792f0f618951124451d4ba74879c225e3a25ca72664ead0978ead57e254f5162cd08b5891a4cab58ef1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 218 [bl 113,bl 114,bl 116,rd 101,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x110c12111910 (Cut.rapid 240 0x8389b86ad492a1289a85051565c95ac720a1061c4eb0d5a8978c92b50b0c106f54356a4e94220c755c846c4d5abf046aa5ea22cf50fb254355a099a5c8d56c35824950d1562355ef5648a113e51becc943c84aac85a464264e4366687a5d8a142df1be4bc1c27caf7d90d8287dab456c352ec11ea83a1a8cb1c2144f9f4955889f25572508af56afddae1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 218 [rd 98,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x11131315141416 (Cut.rapid 240 0x172c729ce721a558b728cab25da22cc87aeca36683fe027ca22d10fd5297222a9f7fb4c3e57611b4cbf48dbe56ecd738a114b0f3ec27e2ab510d56a0e9770bbc5d9ce3dcef41c86a0e77adc83a9c8a9ea4761a1670f80a3212224502b313244d1aa782b7c8c8ad14e99868a783b9d9a29c5397a0baa78ec1c8c8a7868998089b24a9729e0ee76984c94b070a78395b0d1326090d56be4928b329d5a55c044c8e75297a4049ac2453c351a10d53a044354e8d8eb7da2eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 218 [rd 104,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x11 (Cut.rapid 240 0x21ac11fa5b8a32328f45428e02bd3345193b0d0bd2963692bc45b98220e2229c8f8d88fa3e1e1530f83bb5cec3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 218 [rd 102,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x4b8a17ab0c8c9f6e1041602b36f89b91e83b7d92eb172e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 218 [rd 103,bl 102,bl 115,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x19 (Cut.rapid 240 0xb93d41371341d72c11135f9055c8b963b845f880ae5be64bac10353bd5e628446bb58e1fe43ddb0721a1431376afd82e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 218 [rd 100,bl 103,bl 114,bl 102,bl 115,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0xd5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 218 [rd 106,bl 100,bl 117,bl 103,bl 114,bl 102,bl 115,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0xbf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 218 [rd 95,bl 106,bl 111,bl 100,bl 117,bl 103,bl 114,bl 102,bl 115,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 218 [bl 95,bl 122,bl 106,bl 111,bl 100,bl 117,bl 103,bl 114,bl 102,bl 115,bl 104,bl 113,bl 98,bl 119,bl 101,bl 116,rd 108,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 218 (gapUnits 108 109) :=
  orientAll [101,98,104,102,103,100,106,95] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=116) (by decide) b0.down (branchFamily (i:=114) (by decide) b1.down (branchFamily (i:=113) (by decide) b2.down b3.down))),
    by decide, b4.down,
    by decide, b5.down,
    by decide, b6.down,
    by decide, b7.down,
    by decide, b8.down,
    by decide, b9.down,
    by decide, b10.down,
    b11.down⟩

end PackGap1

namespace PackGap2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 217 [rd 110,rd 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x150f070e0b (Cut.rapid 240 0x42c83a06859ef19094aa616f508ca65ee62921306170523e2ce171115245d3a2a58a25f197b9290feb385bf440d5e2a6821f45298666146a94588daa53301061928af8b8af156a321ead45c542367f1d6022ac54a8dee28c92aa526628b928d3b09).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 217 [bl 110,rd 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x170f111613 (Cut.rapid 240 0x92a06f122a62be422b192e5ab0906696ab1888c54560e1466aac6122b4af23e16f51258598afd24a6297a7ec042c5212032d42905488f523ead7884daf5823549522ea523468ab62a40423c932033757c2c44d5ecf7e8235ea26e5ab15a8d520285c745a90385c9477a023bd176793185c14859371516a8b9178a90b92bf53ae9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 217 [rd 126,rd 116,bl 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0xc150e0d0a0a (Cut.rapid 240 0x29c508935687f08b8691e78a4d4ac131c296026794ea321e4f54e2ac42c3c4288144c4d9e26a8d236a522e8580892a348d91ea5126858588911253a9453a362aaf21e22c4b9fc4ba261644d0346d4eb50b54192642e26455464851509b92ca6062d42050a8aabc87a8e669d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 217 [rd 120,bl 126,rd 116,bl 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x1812090b (Cut.rapid 240 0x2066394657bd40feb16387f2354657b54435824149ac749aa4f0d5191d26b0d57a94538aa4693677ab428e0a28e1a4f54e4356226a47d363fc150d7190f8aad45a90f8e95f266ef49e1a26e0a43c8b92587a6e2a9d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 217 [bl 120,bl 126,rd 116,bl 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 10 0x60e0e10140e0f1313 (Cut.rapid 240 0x2145290b2121a6a9ba912744689b4ec544487f25aa312d3092194a7dc6435624b5254e87f1371f0ff3f27caf8a8818e10f69b82b8c59c2c4ec561eb50ff5a88520a9124a70a74b58785392242cb458ad48692792a76060fe70a747fa0683ad64214e9514e8d08d30ab44d90346ad481a762ac710d17b01416363744e94b0d1468bc1452c94b58793509d5290b5ac344e89d85c152581840d62578c351b741fd86a51038b8a340d86ad24a8ba7427ca38389b81ad62ac1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 217 [rd 115,bl 116,bl 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x100e190e110808 (Cut.rapid 240 0xc109984b3462a02fd132518b16aa3629d6a4cd2746c6294eb522aaf2528aa02a37e8a722a8dabc45d1b58a8d9af50e323ea51c6ad8e8892e4ad6688fab487b45312233d6a828d6aa72c487a764a0e391a3e8dc25117a85188ba355ed5808971c6b515a9d2bc8fa8e1a14e9d14e4dad488abca32b62a3d49d29c56c548bc05faf1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 217 [bl 115,bl 116,bl 117,rd 100,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x100e140c0c18 (Cut.rapid 240 0x4248d8a92d622f71ea5a8f756bc46793a7bb0429d46828a34153a4bd252370547451c354a1e6b31e61fd46b93044d90f4b8fe51c959a105518ef3b21447493c35471f183035a8994451b0b59787f8da8dea24c878e182a1423c87a6c8b6394649d2f1120a26e3a29ca327e9727e4b0312e3ed17519278dbd55ae3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 217 [rd 115,rd 102,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x18181011 (Cut.rapid 240 0x142ed3d47a8a775875c655241c8dc6529588eb3b5723d4838f58dc15a2152971762a49927e978dbd6222ed274cc7ebbc89a1eed12f226995b9faeb7cb142edf2282893144ca52bb7e85da8e0a2c44eaeca3848fd13b053e4b728c416169f75892a669d23e4a48d27a99928998caec8cac445d0f51b8de2c1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 217 [rd 114,bl 115,rd 102,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x22130e23 (Cut.rapid 240 0x82c44f9223011424cc64589322ddf2c50a526449a36321329b1464ca0c8d879424a5ba82b045c89724e7f50901464b963854a5c46546fb1470f20e26622ab2122a622a162bb4529565c8a35890d4945c977194c9275682c606a2aae5b16e5d9b48b87ddee4e7f11f7f9f64648d8ba8c4f83745917518fb146ff3fccc4966a234a58c96e4953649494cf5194cc3d82f1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 217 [bl 114,bl 115,rd 102,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x15181314 (Cut.rapid 240 0x121465011e223d525c9322849988b1c1d65242e2227e0a588a34cb0444552588af2a60228c4fc1c8ac45723447ec65211565492f1114154897509630962846ad4b92b4b12328687b25e4a991fa86a4a3f632a50a34c94147450c451a24b195887926529253195288ca94b19ab05e2e3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 217 [rd 115,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 3 0x1c0e (Cut.rapid 240 0x11b5498229546133254ebc41aa9b236a709383aadd6c5088b1446d335ebd5520a17684bbb44b8fef55ec256a2d5e23f44e9017e8b15abc582cb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 217 [rd 103,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x11 (Cut.rapid 240 0x28cf716a11b4baa428c9784ad5c6ed3ac46ca386a0a20ca35a8a343d1515f0d1524951952bf42563a40dfa234a51069986ad5c6c1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 217 [rd 104,bl 103,bl 113,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x54bdcfd176ef1155d96a245dac5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 217 [rd 84,bl 104,bl 112,bl 103,bl 113,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x2071920654d2709).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 217 [rd 96,bl 84,bl 132,bl 104,bl 112,bl 103,bl 113,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 217 [rd 80,bl 96,bl 120,bl 84,bl 132,bl 104,bl 112,bl 103,bl 113,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 217 [bl 80,bl 136,bl 96,bl 120,bl 84,bl 132,bl 104,bl 112,bl 103,bl 113,bl 115,bl 101,bl 102,bl 114,bl 100,bl 116,bl 108,rd 107,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 217 (gapUnits 107 109) :=
  orientAll [100,102,115,103,104,84,96,80] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=117) (by decide) (branchFamily (i:=110) (by decide) b0.down b1.down) (branchFamily (i:=116) (by decide) (branchFamily (i:=126) (by decide) b2.down (branchFamily (i:=120) (by decide) b3.down b4.down)) (branchFamily (i:=115) (by decide) b5.down b6.down))),
    by decide, (branchFamily (i:=115) (by decide) b7.down (branchFamily (i:=114) (by decide) b8.down b9.down)),
    by decide, b10.down,
    by decide, b11.down,
    by decide, b12.down,
    by decide, b13.down,
    by decide, b14.down,
    by decide, b15.down,
    b16.down⟩

end PackGap2

namespace PackGap3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 216 [rd 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0xc100a070d080c12 (Cut.rapid 240 0x2028917e4055e2454e5da645d89b7694e25c9b23ea744ad44682aaad1229d32126a748b14448938a883a3d762f58a41c9b7689153aa4298977aa563acee16e7d2460e2451215f4310ec5127275f8814da74126d32ac9723e8362889658fb3c4d310719539193ec44b9c7da5d1e1cc9d0fe6998a911f57eb1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 216 [rd 138,bl 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x121310 (Cut.rapid 240 0x2b4bf21ecb29c8389d7d8fb43c744e844aa4ad4387da9d231318a27d5a479372be2453f0747d4eeb09f23c47932549231f56b0c6293139d132633f5a93144d1d54897c4d3a9b07f275962457e45d0344d364154eaf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 216 [rd 120,bl 138,bl 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 3 0xb09 (Cut.rapid 240 0xff226878998fa4c7593322626b11fe11ea989aec7f92922626a723e1fe3a8993701).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 216 [rd 144,bl 120,bl 138,bl 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0xf0e07 (Cut.rapid 240 0x3750716a3adbb1f0bd4c94256c042a55abb15a26d52ed0ff48b144d9ea40dd62fccb7f8f989a0e9d093be62630e0e25dfea7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 216 [rd 114,bl 144,bl 120,bl 138,bl 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x15 (Cut.rapid 240 0x12723a9d20f1f113829117c91f245f67f92783a9c89a0e49dfebb07f7fac44d450b4e2701).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 216 [bl 114,bl 144,bl 120,bl 138,bl 132,rd 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x111a181b0e0a15 (Cut.rapid 240 0xa12c48885f9fcd320ec58d92347e062dcc587886ac48eb149391d87bb489a9e7291123496068790f4a5054464e20f1b2630f40c82baea23e47fc6c91c0c1ed5f0f9ca7429e0e20f1323258a668f976ff8d8bb20a49e0e49dfea747dd628488a6c888eb94a460632c58abc50c4e1eb520e3fc82c4c29e7b072324760f1f7588c91f92d448fd148ca3f3981876a0ccb41c489eaa78d8cb21c912be1ea91423c8a75a87ca1c38abc81a6d3a2ecc529ced549621135691e5faec7a917839f6b11f6c53b48991d83a3649d1f75a9d232d).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 216 [rd 128,rd 115,bl 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x18140f (Cut.rapid 240 0xbf2bc508a1528ad206bf4895f1d0a1a3e2e8fbd48f9965fbfc28e3e7d8b714a39ac59642c52c8d7f0914a2649d29596132af2ddba3058a30542112f14555b130f250922275922dd124c844af49d266129b).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 216 [bl 128,rd 115,bl 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0xe111514190e (Cut.rapid 240 0x11146458ab44899222289bc55a2672b3ed1f14b1350bd478858c25f617658c261a162a57a8a5304a11fe52ac632bf14254844c4466c656246485bd458c4de2156992448caa4b11ea8984b2c89929588126a57eac47eaa63225c7fac47da26a9888ff3ed1360b1448876c65523fcf53dcfd3ed923acff3ec7fc4d82324419369917e4da4444d0624d1e27536a915248a2612dd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 216 [bl 115,bl 116,rd 99,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x1516141b1a1719 (Cut.rapid 240 0x101878a98cb14529314650d2070184afc2a6325fbd426c89a9c4654ea17a9050ad54943196288319295a6e9b13a5d911448c11530962943130914855220c9f6099250c1c1daf15697640c84a4294c1d528f0914c9421330b789210f541c2552a72422a51945592465828884f9ac7715a8f20c85a9de227cab29c41afe46aa6131f6ebac3b5f20a1898898fbc445450c5d0b47c2854a44c4de2a7808ed3c478ab44751978a85f64248aa6a7ec4c50c3450c643e64e698a1226a77da322f602f1083be5015295e84bb57e24499232455197cbcc879f6286162848989bc596e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 216 [rd 87,rd 115,rd 100,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x12140f11 (Cut.rapid 240 0x10d1e213b138490b86b4426e0626ca77e895a9deedd1294d893424f15f909599098991b246f123689c2491bf54ef509ebf54e0a78cbf50d58a16ef15a48d033f57e22e91bf489c554e287092271517efd478fd455361321d51b0914e3abf56701).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 216 [rd 83,bl 87,rd 115,rd 100,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x614170c (Cut.rapid 240 0xd321a7aa2af70b37fb943bd017f9111470b2171b7aa26f12368e9197f891aeca3236d37abf4889fa226f13f4f71428fa631b7a9211c6f746e1acd16a6f83dbd4e3203075d901698dd5192f09).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 216 [bl 83,bl 87,rd 115,rd 100,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x1613130a190b0b12 (Cut.rapid 240 0x86ab45c98a80a6c5496a3f4ad21ab54bb2c788a9759ca2e5be2c4ad69888ab43fae59a608b95aa7c7e8ff42493a94a160844a948b10152b049109b80a75bebf1722e51e1fadd1730121b1f4d886bdcfd658f7394fd16309455f61fecd3045cc25c6a320e2131f153076e84fc1d8a21af70fa86bfcf513b010a94ac25c63d47ea7c80a743750d848f546501435faa55faec1caff4252e3f5461074bac47eb15d621ab13144bc05a63f48c92180a1aff15245dfaf508d7aa1a809ba4ac2576b3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 216 [bl 115,rd 100,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x1116110b1216 (Cut.rapid 240 0x41498c4488bd552609054356af724e49c96c6d4e829277a8a780b342bd723dc7fa5dc62bd962449d13a4654abb2129721aaf5f8a132c5cc7c86abd4e1129b11f53beccb78b942251e2c53e4b9722563f6268390928e3ed115657bbc84b15be152bb3fc2c56687a0e970bb83a7c5493a2cd2eef21247d7641d1f55946f70bb8b89d1fab177847c545d9264ec263e7babdbaeb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 216 [rd 114,bl 100,bl 115,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x18 (Cut.rapid 240 0x1e6808ed898a1839f6b921a808b77da0eb321e76b8c3b5f671b0c42cb716f0f3dde21015b9eef15e8f92e450972ed20689a6e40e3e878a11428993bc57ecb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 216 [rd 102,bl 114,bl 101,bl 100,bl 115,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x11 (Cut.rapid 240 0x28477b0459850acc50ae582ed202224a911987a85da2bc879424bbbd82e3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 216 [rd 98,bl 102,bl 113,bl 114,bl 101,bl 100,bl 115,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x14 (Cut.rapid 240 0x992c47aa32a9304538a98c887122a7898a98fc244e5822a6428c8a7848bb11ab329da2eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 216 [bl 98,bl 117,bl 102,bl 113,bl 114,bl 101,bl 100,bl 115,bl 99,bl 116,bl 107,bl 108,rd 106,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 216 (gapUnits 106 109) :=
  orientAll [99,100,114,102,98] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=116) (by decide) (branchFamily (i:=132) (by decide) b0.down (branchFamily (i:=138) (by decide) b1.down (branchFamily (i:=120) (by decide) b2.down (branchFamily (i:=144) (by decide) b3.down (branchFamily (i:=114) (by decide) b4.down b5.down))))) (branchFamily (i:=115) (by decide) (branchFamily (i:=128) (by decide) b6.down b7.down) b8.down)),
    by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=87) (by decide) b9.down (branchFamily (i:=83) (by decide) b10.down b11.down)) b12.down),
    by decide, b13.down,
    by decide, b14.down,
    by decide, b15.down,
    b16.down⟩

end PackGap3

namespace PackGap4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 215 [rd 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0xa090b0e0b130f (Cut.rapid 240 0x3e48fc0c27e062660e828fb48c9c3ec53c1d231d1fa4760224e0a29e0e8fbac27d5226c9156888a454e24563132227c8a7a8c9b7d8e71371f82a0622c8f26c9383ae45c8a92460a2a5da2a6224c848a9d1a43d13127070b638c7d63090ad9084fad4e22d5125c9521a4539d42d6228d48882aa48889183a9d02f5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 215 [rd 115,bl 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0xd13120c120f (Cut.rapid 240 0x23c53a1c41482a9e2620ea78ea445496644d56274812454ef5077569522454e2141b50a22522ad47b0c41552415824e8a71fc54a3e2a44c89be447c0c53c1e4213aa723dfaa522644e5a4164e819458a8f91570341d019092744d314761e41d172630f7ea6c828c18e8a92749923a9b909051324d8b553c1e5ab9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 215 [rd 83,bl 115,bl 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0xb0c120b0d19080a0c14 (Cut.rapid 240 0x1d6852444291f4888d2943d5da8893b8ea44931b206779131329129484bae3e2648729452a460e8f08d1f4715a8cf3bd071d71f3c9133d47cbad0aab13643899488d21c50352a7441442a0653a78851f31140e7a33d363bcee23448b3c528da46c7dea4a51522b1113246c844e92242c74588b13a91b2d83ae44768a9c91d729118a8b91b48b91d83a448ebae5a3e64244cef14adf2070710b177e92f22a89b3c8aa3626e26df25a2367290c1c96a2a2967290c7dea81).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 215 [rd 131,bl 83,bl 115,bl 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0xd120f080a0412 (Cut.rapid 240 0x28c871567710e0ee4b50eb9518812752909d94a3ab94db7c5c89d59887518b93d48888546c255621e84a2a90a5ab94db3c4450e498b1205294d852a3a874eafc2ae5a81839c26225144cca49d204ab7aa5c888d17a8a923f411028b37c54922d18e8a58488528ca50f242ab5868f).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 215 [rd 119,bl 131,bl 83,bl 115,bl 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x16120e (Cut.rapid 240 0x414fd10e2e443a7451a44d32d13e26893c14d31f1d65c8fd8985719d1721c80a5e3a8522a878b98b8fb1730593a4c6184ec157277093162771329721e362a4a54797225a8721e7755c2411ea95c9274892725e1311).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 215 [bl 119,bl 131,bl 83,bl 115,bl 99,rd 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x14100f0e110f0d0c (Cut.rapid 240 0x84a1484c450e166814a452a764e424ee474a59ba7c13e878991b23e1223d864251340d174d84bc0d1b13f137a882c7d03226f55289b3ec4dc0cf55cb7c8ba5a44c5591f09428fb49893a6cb98888323c84a6e3e3acee25d1321649e26b3226ab136b97ab3c8f8529370f13667a390f3b87da072f4b842c3d0e44485a0481ca482c6c81a764e23a6194b2910e6194b1b8b8eb276a50b585bd66ebf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 215 [rd 126,rd 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0xf0a06110e (Cut.rapid 240 0xab26e8314a8f1569b23a52922b311ea717a26e9b29d627c8ff64c348889b2528da9d92f51322ec8ea9df223ca764c1c4c8a5222ff60850962c30ab95a3aa57c8ff64bbc246997a923758a723d860b391a653701).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 215 [rd 128,bl 126,rd 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0xc0904070d1509 (Cut.rapid 240 0x13a2cd7299059cb498c55322a51f1125a4b62213aeb928c33ae72ad10a10eb9172994e8a75489913b3948c1c568f55384dbfd623fc4b8f64b4da9b548a9136991fe89a3a91598bb29c36a6cb35cb7c27c87898b11f28d20a997f9d626572c1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 215 [bl 128,bl 126,rd 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 13 0x160c0e0d0e0d060e0f0d0e0d (Cut.rapid 240 0x129569beff23a23dd67fc1c37e4223626ca76fc66062e51983b9442e322b5a260bb414e8f12189a66362a486a26d1226b96f88e8919484ca9cab9cb448ab260ef520e2657211b53b7c29d230712d48ab5a2166d111f11f134fb35830507faa483b360a44c2a49983bfdca33454a6d13768a122ac92e42273347aa441d9a47d33728b58a8ed90a65eb112262cc8da9c9cc4cef13e779ee2221aa749444d53114790f2327a92777a271146c5ac953225659c6452bbc5592e2953f13608b50b58ec0c53c8429d1e4cb94618b94dc3e0ef9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 215 [rd 131,rd 114,bl 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x804040c050a0c0e (Cut.rapid 240 0x2425cc740a184a828f5caf4508ff80a642660225e12b125a26d9e28c9b6f890bfd2e3d51e4754ec9043d95422e6062acb5102a7265eaf91393e5095888f0fa9d64909448a71fe875490929d223349b9539294396bfd3311).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 215 [rd 136,bl 131,rd 114,bl 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x121a100b (Cut.rapid 240 0x1bf2b21e8bafc4d99a6191b7acdc334c380898a6c54b35e614ef37ac7c5382a51e9713242922a767847aa443a8480a457e2fcb327c58a6c0dd524dd629710e4ca9dbe40450bd44cbe58f1317e4066e132870894ca5e2611ea92663eff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 215 [bl 136,bl 131,rd 114,bl 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x1315110f15150d (Cut.rapid 240 0x21246df29f1525c96264932324f3212998fa9c8c853bd5923cc53c6c8f848f51327ec4df211f251134c962fd12989c6e02cf0f51d6f3548a184a023cd62285f2bf0fb5c8a12c48fa66122c499808f53ec47c4df2c708faf6128084bab4fd588a323e8f64889bf5f224af923f091ea8fc842ce3626e4b014cbfc40c81a05525890d3f4fb3fd923fd033ec5ebd5722e45e94e911725994e991135ea84b184820552ed22a4b966991361dc9b7fac602df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 215 [bl 114,bl 115,bl 116,rd 98,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0xa1209091118 (Cut.rapid 240 0xcd16b110f588aa4b113623f2989b0466840a6e8db35624c92948858a6d8219e4ba0443a3d530123e14e571ce52092a78d8abc4d1f47852b061b0924224479aa4b18c855bbc8f20ac72fd8214e47a848eb0446dde23e5e2fca78f8bd83a1e9984851bdcc723ea714ebf0a95e92d4cc1e02eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 215 [rd 100,rd 114,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x110a0e10130d04 (Cut.rapid 240 0x11747c989624347d2255edf23f0721653a8428dfe7e9f61128f0fa2f4857e9257fb3c86a9e0eb319e2ec89a0ecf5088908f83aec8988f83b3d6611189a36e733d1f10247c1d4ef504dc44c5df6a311547df6f3578a33cd8e23ea37387db1cff39d1e25e991f6a310d8fbcd4e3fc8f93640d4f0d10e2854efb6f8c737c8fa3c81a9e0eb9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 215 [bl 100,rd 114,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x1b170c09060f0c100e08 (Cut.rapid 240 0x2228fbd48fc054e3ec2263f015688924453a64b16eb0c1f6b5048a1602b1538b50a5709e280af44492a15e7b2161a41e02b15f844ad478932bd6e885047c2d7af513242e1244df2dd3ec2dd7b01508ff41ca110b44512f11fe838a57dac444853bacc3588a74cc055a29c7fa16dd14e29d630d1e685bd453c4c85a2a28c96ab562fb12b3ed6e45e4a2fc8f29e370107dce54614653ac55a3ed6e22b014cc7c1f68f8587f14a8927447a663e1428fa2d622154e23d1549c1d72c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 215 [rd 99,bl 114,bl 100,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x1815100a1c (Cut.rapid 240 0x4044d94e29485aa51edd21e294f579afc2c458c6450c1c53c35015f84ae2b0740495a0279c35724bcb7142fd1e24ae3229e12992b423dee85b0453a264be57111ee2a62a264a9106a194c1c14ea983a2227d82569094cc7c304912255a508b7548a147d33016ebac76820226deef15690923f0150af5ea0a511ead86bc44d91e424b58fbd572e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 215 [rd 117,bl 99,bl 115,bl 114,bl 100,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0x1b (Cut.rapid 240 0x15b0d2fd9ec114e29d1f0fd5393b0768b0c3f480a657e13315778af27c8f8f88f25e0e2131f13a42c1d4e3bc4ca3cb71de7ba3e9f20e41d1e44483a031f53b0d9add).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 215 [rd 96,bl 117,bl 97,bl 99,bl 115,bl 114,bl 100,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0xa177b3426c86afd9ee1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 215 [bl 96,bl 118,bl 117,bl 97,bl 99,bl 115,bl 114,bl 100,bl 98,bl 116,bl 106,bl 107,bl 108,rd 105,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 215 (gapUnits 105 109) :=
  orientAll [98,114,99,117,96] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=116) (by decide) (branchFamily (i:=99) (by decide) b0.down (branchFamily (i:=115) (by decide) b1.down (branchFamily (i:=83) (by decide) b2.down (branchFamily (i:=131) (by decide) b3.down (branchFamily (i:=119) (by decide) b4.down b5.down))))) (branchFamily (i:=115) (by decide) (branchFamily (i:=126) (by decide) b6.down (branchFamily (i:=128) (by decide) b7.down b8.down)) (branchFamily (i:=114) (by decide) (branchFamily (i:=131) (by decide) b9.down (branchFamily (i:=136) (by decide) b10.down b11.down)) b12.down))),
    by decide, (branchFamily (i:=100) (by decide) b13.down b14.down),
    by decide, b15.down,
    by decide, b16.down,
    by decide, b17.down,
    b18.down⟩

end PackGap4

namespace PackGap5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 214 [rd 98,rd 115,rd 96,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x10180b (Cut.rapid 240 0xb31035590f130b38ea445990355bfc3e5050737ca0a9f5b83fa1f052268188387be556cd232455f24dcff46e0a40cf940441a37055b9035f9211fe4751f0343d56a50f959956eb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 214 [bl 98,rd 115,rd 96,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x100a0f1415130b140d08 (Cut.rapid 240 0x7cad447612dd20227612bd1ba569014257b1508e9cdfe2b50e5cc145cbb482905476022a62a76a94569015e82bdc64ec244cc05ba21e56bde0a47459946dd2f44791f3fa94478a949ab49d8a8518f74bcbc4065e6f47c7da26af16e8f146ef1fc275de25dc62a50625d6647c3ddac3103888998a87b93a4d5c70f26b0b7888343c8f8a571c748e9d48fa7e1247c44d1f559469d7c8a514a41d52c3152b7206ab106a30899c88f8eabc47d470f21e85a0e43e269f7687f11b4193eed3dc45546890a30e2ad8fa4e0acd).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 214 [rd 113,bl 115,rd 96,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 13 0x9120f0e15110d0b170e090d (Cut.rapid 240 0xc31763161e47bfc628fe294c511acd47bdc19a52a8c62aacee146cd21ec347854b0cab0a16698aa343bbc2d43e56b274993612252c0d5626c4d51b0951b3c295462951d8189b44ca50a15291b0914281c758a294dd61adc3164e2951d32c76b349fb0e0e1fac3295ee21aa549d134248dc759e424cd7792718b1318b091dacd152c329450c761e2943162a7ebe462c445ac75fe9714a568cf5e852a522b47585bc5016691f3bd27768ad2f4951f6757e9110ed439014cb2c4cb0dba1f2cf5a866c44a50f26788f61af423d86ed8783f542751f687a54a50f967ad63aaf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 214 [bl 113,bl 115,rd 96,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x1311161a18141310 (Cut.rapid 240 0x16a5e8bd13eb52961a126ab66852c250d628ef21e7ba0e9f13e5789d77b0dbaeb07cad4a58a8bd2961614b1d4e8af7682be0b0b04b9fd4b1517abb115839deed6190d0499971d46bf48a9158eab44a91a44c9b136af56c14829137ea36226af87bb412e873ad4225d5a519133ed5e106f112f0f4daf43fd1b216f18e89bbc61a23ef127b0946e0a44c7720acb0fe2acee9b23a86a0e1e55465c14f123b0f8aa959e093898938ebf44b91f52c6c7d88fa960adf23a46e0b0915641d7eeb09b8289b7689b8e8771371f52c3c928ee42a3e2ad264bbfc4b8a55f8a55bc0d8ae9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 214 [rd 98,rd 102,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x130f0a111316 (Cut.rapid 240 0x2ae0e7b883a5e1e30cbb16ab7246a71269712d8da8ddee10a3779071e6838b341e230f4f8bb2cc50a7dee41c2863afd4452ee3206265ee41c53b7d1b445ea23b030995b956539134fc6c5bc3dda132ab236a711a529294889f4492b43d32b71223c91b458994bab60a4cc5bc9c5388f56c0c8fbdc83c3c2556e558934f88553c6df2e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 214 [bl 98,rd 102,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x1b1315090f15101c (Cut.rapid 240 0x28c9777b8428dde538a120aa77bb8c7a9e28691b20e0a41482a5ca38a9ee1d6124261ee723e2ddee236978390723e1e425153dc83c3dde1055dbbc5dbfc1237ea7d7707127404fd839fe970fd779fe3f64eaf1e28c8a17e89f8889913ead82bdc19d1e2548f5791b142fd15252b2d114bc3dc611b47a9440d3347ac420c8d9d52ea7132a9162539eeb70ea8eabc3ed1f5b8a765a227f14a5494e29c86bdd6e9128c5493647d6e3bd4614ae33b44b5f2b11f29d47c3c43de229cb1275f28284ebe62a13705286f97bab5cec3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 214 [rd 115,rd 98,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 2 0xe (Cut.rapid 240 0x23c3b552f70ab15a43d6e9b818ad2ddeeb5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 214 [bl 115,rd 98,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x151108100a0f130f1311 (Cut.rapid 240 0xb722a28dee214b728e12b52228289716a4ebe61e8489d21e998aaec9084bc3d76ed11d7789b17b098787fbd420aa55fc0d522367fa5c3d63625dfefd14e5fc0c454b34f8e14bc3d6a0ab25abf839de46dfefd12e5fc0c2757a82c245f96e4f9134b90f0f5dba44da3a43e1227ccf2229740d521469f10a9712eb71367fbf41dc70c1d3e4bc3c4756f035a8ef222ff1f2445ff151ff0304bc3d86275fefd1de3fd3e3fd2e4156f095d8b518705136162a9619fefd3e44b48c99315519114e9155ab84234875d8f34453e5b90f22e88b250551c25eee3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 214 [rd 97,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x1512040b0d130a0a0f0f (Cut.rapid 240 0x43c81aec83bf451952222fb41d3af712a455762ec50a8c8aaa47aa2a9d7bbbc529ba4050715a5bc544e9bb095d8852ec46aa49d7b8ef22af72a45baec970b793a1eaf78848c91c15ee2861ea907b4689d6e8f741d42bb07cc9de249d4249df617c4ac544cace1e3fc43c3c43d33276eabc465fe2561e977eb8c7789ba367fc0d52424828855f9928a92efd5790329c9716ea314aaf788a941477c550908f11ea13249783bf47fbc576e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 214 [rd 100,bl 97,bl 116,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0xc1114 (Cut.rapid 240 0x5a88f5dc245796af705392f0940d6a3fd0345477a0f095d90f16a4b9464364ecf09756bbde20a98ca12dd434519530513a5c8a35e95b150a33f90d538a5384ff4b90d4fad5eee3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 214 [rd 94,bl 100,bl 113,bl 97,bl 116,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 214 [rd 74,bl 94,bl 119,bl 100,bl 113,bl 97,bl 116,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 214 [rd 88,bl 74,bl 139,bl 94,bl 119,bl 100,bl 113,bl 97,bl 116,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 214 [bl 88,bl 125,bl 74,bl 139,bl 94,bl 119,bl 100,bl 113,bl 97,bl 116,bl 98,bl 115,bl 102,bl 111,bl 96,bl 117,bl 105,bl 106,bl 107,bl 108,rd 104,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 214 (gapUnits 104 109) :=
  orientAll [96,102,98,97,100,94,74,88] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=115) (by decide) (branchFamily (i:=98) (by decide) b0.down b1.down) (branchFamily (i:=113) (by decide) b2.down b3.down)),
    by decide, (branchFamily (i:=98) (by decide) b4.down b5.down),
    by decide, (branchFamily (i:=115) (by decide) b6.down b7.down),
    by decide, b8.down,
    by decide, b9.down,
    by decide, b10.down,
    by decide, b11.down,
    by decide, b12.down,
    b13.down⟩

end PackGap5

namespace PackGap6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 213 [rd 96,rd 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 10 0xb100b11100a04050d (Cut.rapid 240 0xa324c81a3c768e982a0c8390d3a60a3a61e3dc7fb7d038ca3474a4a869fac92067b8fd1be82999077690f20ef79284192339c1dbeab0937e93345e363f576878479f4ed75afc3f496c0dc6222ed899273dd1b77a5c8f86725c4993eb92fe2640e0e28dde71ad47e9138790d26e41cb5be20dee1bc3ba4c39a7caf23c71a5286a5e06fb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 213 [bl 96,rd 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x100e100f0e0c120a120b (Cut.rapid 240 0x89a5ce52423ed3a275d61358c91941672416429123a9d6f89d1428ca8c40e323e50f89a5dca2328310aab0779bd46a12323e626127217da5d9a1197fb7c7cbac7f9f64e5f30f1f31b11941bdc4a54f035ab142bc82b7d0a21adf20aeb222f74e87d8fb8ebdd5225b0f3fcef226eb20283bdc57bed9a21e81bec24df624dde2cca324e0ef73d56a41ccd14e4991ea92d445dea40440c959646e0e86a8c23dea8099686a26971668688522e817dabc40e0e43df686a75fac9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 213 [rd 96,rd 116,bl 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0xf070a0a0e (Cut.rapid 240 0x3951b3f483c3c25dfa43c52bf6827d21a3bdfa43e2a25cc217eff3bcdf330ef5192e4155f1722a44dfa87bb4498ab24e0e43d3625a9789882c4d06df09b8790512e465264dc75be45d5efb).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 213 [bl 96,rd 116,bl 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 13 0x13130c11070704100e080d0e (Cut.rapid 240 0x45c9091540abc3e8794c8fd5189b579153f53aeb10a4e8851f6af8a92d27426e268512189abdfadf15228c7fa2697728a320a9d25dd63947d89b40a144baa49d09382a45bec52362223160b514e8eb27482a467221ea2c7475a8b05548628a1469368520aa91f69196849ca1bee3a3edda85314a09178c9f6f590882bac47d1aff25af522e9190787a6c4d90546c4dca49c87a0e9b2bcf544c4887357bee2a10a3b97a9b2bc838a38b9177dbd412f2d5888510ebd0e6af156f5a0c4dfac7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 213 [rd 114,bl 116,bl 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 10 0x1114140c0f06071111 (Cut.rapid 240 0xf5628f5638c594ac428cbf658a325ca112e992264baa58a0d2a12658f110fd88a522361a44d8a15e93c35136591140c4961e5a92eff16a94bf443d4181bb5c648448cbf76a0a5acc60ec10bf1dac51bec718a37d8eb120ac11da91348bf0af46b04c7448c11dac51be76b1cf212ec1314bf5489731489b1d330117e284a92458a6388d2958319099878f544d6a26f0132d0724ee344d8247d013748fbd44dc1c7ab8d136388712e60bfc65bd44b982eb11365a457ef9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 213 [bl 114,bl 116,bl 112,rd 86,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x130f0d0d090c0f (Cut.rapid 240 0xc715280b14808b91429b839052530f89b04414fd62850b15ea2844bb149ba3244e0ac125689a6e2ae3ec980bac326067e8c90c98a89b889fa2431d80b74548b55cbb47ea2a3264ef92422d430c5592f56387ea22414a180b1c828a37a8a380b259a24ac90fb81883c9e1eed23625e2af90a3839033387328e4e6390e5794948434c452925af94bbf582e3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 213 [rd 89,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0xd1118171115130c (Cut.rapid 240 0x10f6fba450922e52fc7a8a3708b142488b859a2229d2d5ee0bf244b539c6c3fd6aa32325abdc28d6221d524c8ed48c3dca1eab516ae508ea45f62049182ba428c3d546425228d8c8a31069d2460a2548ea448ea75f63fc4f9024b532f55ab85bec50f55196a49c7990139c6c8292545e027a8f584a8d9a146f111e40546cd13251bddc217a7a97645c7aa355ef17487faec21af326ee97fabc4949fa9dfea30a1c44e97f90579c9c859f2798a77fc6c799d228e4b0f16a5d8991ff2542547070715a90d4cbddcac9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 213 [rd 111,rd 92,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x1912170d0f (Cut.rapid 240 0x14af114a31cc96698b011232d58af506388360a94418ff639929d86864bed6a29c43d36ff14e2765afb62841b1deae104ec347d8a741af4235f6f56388aa74234ab20e3aa56091543453af59243c425ea8a88d1e63a29c42a6c9f96becc962ba43c4b56390311f78a1f0132d1316b076081a5370f1526090796a12a110753ad58aed).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 213 [rd 116,bl 111,rd 92,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0xf0d0f0c0f0b100e1a15 (Cut.rapid 240 0x5e886c9c4dc3c4eabd92f11221168bc153a2a58aeb1e213a998aaec8a8fb1f63ee1f1d5287ca5a41e3b0f6290922c8ea5ac52544591787a342a6122ee3675a1e41a760a15e93c241fd4255c6c4e95e2a526295370f76b04434f550915649131138ac1dba08f54c6c44d3a46c54628835e9274e91b09828c54ad1f10713107071c254b8c5e87976a6e1e2a44dbb48ea5ac51eb2118a2a57b090991328362834a6dba26d2a26d3a1a51b157d823a9b7f91d7db744794e7d9177190926afb43d36bd11746bd5e2c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 213 [rd 112,bl 116,bl 111,rd 92,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x1114131d (Cut.rapid 240 0x579765ab2440d6ac510d4c89d1e2851ba9923e2244d0343cf15b8e38d8a909d76c3d2116a76c560ec714a43c87a7420de23ee1ea58690f23afb6288ea543ed3ea50de3bd167da3487a760a3ec55df70320624c9b7d89f26ca0a4e0f0f7684c88346aacaf0f9899f683a4c899de7d89383a7d6ac1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 213 [bl 112,bl 116,bl 111,rd 92,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x1512110d0e0b (Cut.rapid 240 0x2124fb14c95a8a92f443e2a8296ac9788f314f1b1e64d95641d3ec566905374152cd82bcd011052d58a26448c6dbaf925e4844e91b095bbd449de6455094c9095b87988bb426d0a4bd3246488c9de62f441a54a55bbc58e404469152071d52bc42371d5abe42bd27849e23ee2a24e362ae0621caf14a9b87bb582e3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 213 [rd 96,rd 95,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0xe13121614 (Cut.rapid 240 0x474628915abe487bb45084dc153a127093ad8a14293a1f09769091338ea1a26d2776c3c82bad4ae90e98296a3fc4bc24779f31b1feeb1270f62855b1495176a58690d21b093ac83c3ddae114a41e3a70850be64e142f93b62614252c34f92330524a76c05d621aeb24445e32a5818a110f89cc48992ec53a5011165ac345491d50c95fee5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 213 [bl 96,rd 95,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x20130b0613 (Cut.rapid 240 0x324c5109628730ff4cc3dc2b51c2bb14a0ff4cad58a17a9d0a529d220ea851e6bd5490f415094eb15d2eb07f10a47a2c9750839ad4975889770881a02b73cd07445223cc899ff11548a714e9d17aa914e91748a5142bd0a17cad4399e644df280880a9606a965911206cb127266eb829ea25dfee90a55d9095492e53bcc5493a5dc1d92e5).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 213 [rd 75,rd 114,rd 98,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x90b0c (Cut.rapid 240 0x859198ba1f010a728e16f540ca78a7a18a395a6e3a4265631171bfc1ea99559521229937d62123195387ab7cc132d6b13).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 213 [bl 75,rd 114,rd 98,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x90e1111120e0b150b12 (Cut.rapid 240 0x2c48188f80a8c29d1b191464689b10242532b71014dac5070f1465390110ef954853946cd14e9158b7420dfe1ea4da8d623e441d46ff5482da4481a2c81a8d4ec90fe40cf319b013d49bbfc9b6f89b2c449af4709eaa745853be58e26c53b84479c709246f53fd46a123a2227384889c1d09769f2232913860641ca329dfe2dccb089a9dc258b7c58a8c1c546997aad47688da4f0743c878a163c4df241d13809137a87331c5391f1b26ea37f8cb24e53c4c46499669192d4a770c1e06ab).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 213 [rd 111,bl 114,rd 98,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x150d10110d13 (Cut.rapid 240 0xa316a8ca9c508a120a91a74795391324240a9c89a0d6af513e0f68110b0d5b921538975a83d906a74ebec38497a64a15b821612a120a46e329153826d42b7608a120ec10a783b856a1425ac1c4091f1354bb41370f46853bfc29e5b134b885136c1244a923a9d7d87fa9d920f284922b7226a714ac12744ebfd06e9).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 213 [rd 116,bl 111,bl 114,rd 98,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0xd120c (Cut.rapid 240 0x11723afb105938ab518851f6931632d32d2f0946c44ca5558e332d4632d2e1dd370f0917d8a714e970faab8d9133d4fb8a913146e1162911469b8784eaac4ea9cbd2c44989b5eaa612c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 213 [bl 116,bl 111,bl 114,rd 98,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0xd141a1108160f0f (Cut.rapid 240 0xf9122878a124612b50b57c8912c612c7222445522230958b343fd2e09791c2425e130f7689b0ff5ac75f2c11ea275f23d5622644ea130755883c0c83c254e40c465fea320e3fcef51ac43ec8dc3d325191b43e0eab1f228dde7dadd9a28c829f31b2228d92183b1c8d94646e0f0909383c3c519133ec41b8d6e24ca30fa9f29e0f035a851c24839052d489aae12ed08ec6d6af912e2d522ff09784bec7f8b5769f70313641c4ba6df214649c1dda2dc21536977dc3d82e1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 213 [rd 101,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 5 0x17101518 (Cut.rapid 240 0x10d122f5425c2af08aabdd2df1271274bc0deab5043d1951bfcf5212ed6faf45a942093aacb584bb5c627425ca184af4ed21f05109232fb8a89387799c15be24c8322c9b20a7725e1ea5748a50779fe7da06c92070f52c3446d12528af4a8a34ec147d95e51844c1d0355bb5c2c1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 213 [rd 110,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0x161308 (Cut.rapid 240 0x88956cd0ff3ed9a57976e13a45796a5b848be42961301548e3444a31da2d5f29920a7a9137cadc46d528f08290a92be48abb55224c275f2835ac1dc2136af17684a84bd21e83a264daa5d2c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 213 [rd 113,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0xe0d10 (Cut.rapid 240 0x212b5082aa5c264857ba4f55e854bb4e15ab1c5e8ef0af86bedc27c8a50af24a9b87af5d210157c3cb523c3ee2a84a1e9b04bcb52384852cb4b5818a587a85dac1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 213 [rd 116,bl 113,bl 99,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 4 0xc110e (Cut.rapid 240 0x14a8287da962a127052f6122f444caf7690752c3c8688f52c254214a57c1444d0782a1b0f13b154a84697a4ec141dc854b94657c544ea0a5288512ea5275da5ec3d36c1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 213 [rd 119,bl 116,bl 96,bl 113,bl 99,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 213 [rd 122,bl 119,bl 93,bl 116,bl 96,bl 113,bl 99,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 213 [rd 125,bl 122,bl 90,bl 119,bl 93,bl 116,bl 96,bl 113,bl 99,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 213 [bl 125,bl 87,bl 122,bl 90,bl 119,bl 93,bl 116,bl 96,bl 113,bl 99,bl 110,bl 102,bl 101,bl 111,bl 98,bl 114,bl 95,bl 117,bl 92,bl 120,bl 89,bl 123,bl 86,bl 126,bl 104,bl 105,bl 106,bl 107,bl 108,rd 103,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 213 (gapUnits 103 109) :=
  orientAll [86,89,92,95,98,101,110,113,116,119,122,125] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=112) (by decide) (branchFamily (i:=96) (by decide) b0.down b1.down) (branchFamily (i:=116) (by decide) (branchFamily (i:=96) (by decide) b2.down b3.down) (branchFamily (i:=114) (by decide) b4.down b5.down))),
    by decide, b6.down,
    by decide, (branchFamily (i:=111) (by decide) b7.down (branchFamily (i:=116) (by decide) b8.down (branchFamily (i:=112) (by decide) b9.down b10.down))),
    by decide, (branchFamily (i:=96) (by decide) b11.down b12.down),
    by decide, (branchFamily (i:=114) (by decide) (branchFamily (i:=75) (by decide) b13.down b14.down) (branchFamily (i:=111) (by decide) b15.down (branchFamily (i:=116) (by decide) b16.down b17.down))),
    by decide, b18.down,
    by decide, b19.down,
    by decide, b20.down,
    by decide, b21.down,
    by decide, b22.down,
    by decide, b23.down,
    by decide, b24.down,
    b25.down⟩

end PackGap6

namespace PackGap7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b0 : PLift (Family 212 [rd 87,rd 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 12 0xd06100a05040806060a09 (Cut.rapid 240 0x3c43cc8ac051a4052eef202509567d91d6ea32ff1da435e21323ab743ac65fa2b4f314b1d7dc9c8a8b9888fb8688d808fb37492c8e121d632f708d24c579388d7b89b23c49a249526444a34ce26c8d264ee1bcc31f444a6444bb52e22452c04ed43c3c7d90b43de242dda255fa14a8ea8487a5612e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b1 : PLift (Family 212 [rd 75,bl 87,rd 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x110a070a080c08 (Cut.rapid 240 0x29e9fbec61c047da5a50bb4fd1422951d6587f23e22f70a3848ad7eb9c50966658e751bbc77a02404a131437848a13788d3e8a37d862a8ccb285324044a54aa161889285db0f24a26487c258a28c8ec2428d67116e89986a0244632202a526542ff).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b2 : PLift (Family 212 [bl 75,bl 87,rd 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 13 0x9060a07020b080e0d0b0d10 (Cut.rapid 240 0x2027eaec6ea8c769870f1427d8a3649ba8c867878a10d2ab1670f43bfc285fe26e1e1c2f1374c90b68d152cb132bb18a3fe32ab4783a8a146992b3136c32122661a50632928bd80aacfef708f6188724e2f61e7f5989922ea1127509fc529dd763c426542771421a4a187a1d46ef21e43d1e0fe8f618fd5d88721e8f1f6286127f5591924aed1258791985bc44c875448898cbf45c9421d5124787f4ac2546e7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b3 : PLift (Family 212 [rd 71,rd 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0x60d0d0d090b (Cut.rapid 240 0x1eb173bc425463952eff39c3ec58c25464843fc257641637071e246dea425e62a5f63ed1b153174be0283b1c3edc2425de8c8b1176ef14ae12a64a80c3c7a8f58aa1a435078488abcc96c1c54c6e02266322ce22f7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b4 : PLift (Family 212 [bl 71,rd 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 15 0xe130b0e0a0907060e0d03040510 (Cut.rapid 240 0x27c5989f638f70feff5389b25c93acd0b110bb7393e4144fbc58e40d4e1ee3dcfe375fea71ee9f8889f121819117ba9e5e1729f29e369909b24e49dfe4361eb34b8a92858ef3043accfe6389510ab32852e2d4852653e2ec9713ec71fc40cfe712069953c1c438445c2f74f94e3dcef24e90bfd0f4b89722a9a8f5938f585a2c7aa5e9b63ab422301203074f89f1bd0f47c87bed8e41d4e2247711256a1c97212a77f90d22223f118a90b8dbd487a1af11254ac25cea3).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b5 : PLift (Family 212 [rd 76,rd 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x90b100e120a09 (Cut.rapid 240 0xc52e52105a95edd7e8fd82b8441dda20ea1728af7ec6487931738ad7d8ad11ac5828a72b52e41d423f5bb110ed8ca0a47df64461e49488a55ce415116e89f1cb07097a0bcd43091115ca7a21f2915f116e93516afd416628c92748c91c7d2f868a727d0f14e43d12af47e4af1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b6 : PLift (Family 212 [rd 112,bl 76,rd 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 3 0x1010 (Cut.rapid 240 0xa9152cb232a712e296328f0a511aa9879e23cd6a2be3295097588855ab145a95e54b742a4af87852bf5ba28de2890a32160221e91c25e60e2b5425faa1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b7 : PLift (Family 212 [bl 112,bl 76,rd 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 14 0xa070f14100c0c0f0a090c0e0f (Cut.rapid 240 0x5297a44c04538950b23cab5022b5221fa79a9512f10f33f65241e32414a52f60223479a96120ba3490246b745ec1e22a120a274a188879a247b375261baa31da82a6d021069b1f6a32857a204ed415114f84f91582b2c50bcd1ab920a17afd3b479a0e25e4b0590894bf50523683bb63214a46a3c50bce1212e7da9487bb450af427d4643d9646d1f0580843d0646c550713e479ec9788aa4445da4a5117a9e2808a3106cb3cc73a3e1212ea7116ad10a4992ec523c84a8443c53ad652897e89fa625292e44a8c4193ecb13e215424b912fd0835392e4fc1c839118ba3e32b1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b8 : PLift (Family 212 [rd 98,bl 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 10 0xc0b110c0b07070b0b (Cut.rapid 240 0x70a8cbb0a1889c21424caacfef7051b84fe43bbc588b1848bb43dfe176a1839117ba3c4d91e2a47eac58643c50907549727f558995db9c849190ee43c25fe284e14443b90f09878e121f11424a1838b911b5486ec3c28c6d33117384cb845c93250c45ee9f10710f7eca5195887ea362160eb18491b41ccb708a111987ac4568b187a644f8ed87aa62297).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b9 : PLift (Family 212 [rd 97,bl 98,bl 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x150e140e141011160b0f (Cut.rapid 240 0x5790f48c0427d0223d224484f94a7914a50e0a8956bc4598855a94e23c891fa47a555e29cf72bd5ae10f75395e41caf15f0f4783890b071fa87a3d2eb11ee1057bb855a4249712f0f21280bdd963fc4fbdc4bc3e222ec80a0af72030f83873a2c7fa0ebb43c2154e48d0e4fbdc4051e43abc839fe4a61e977ea847f8a187a0e142971114b9c4677e87f2bc82846c061e976584fc441955ee156aa44588729ce75d8e73f8829e250a32a71fc5a9429f7b83de328d2d484a0a7ea8493bc42b622e71e249e22dd5789f41cff4b850a1c9f12a3c51250abc33a3c448fd50a5e1e99).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b10 : PLift (Family 212 [bl 97,bl 98,bl 99,bl 100,bl 96,rd 113,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x1dc519ee8721e559193c546e710f7f8b13c5ce285ee8f1c2509e23de02a7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b11 : PLift (Family 212 [rd 112,rd 101,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 9 0x19161616190e1a13 (Cut.rapid 240 0x23546ef051bc505778ed83858c95332261e9f20a24df646556df1da23edd43cfb44abc274898588976a5c224877f87f11a50a8dde13afb43d6e3ec86a32ab1daa16f8ff11d395be51becf1538a121687c3519216894052ebd21a5b8a78f84055efb8b8fd3e5016f90d42485bc482a1b27455de27c50a0adf1f697838a327c8087b3753a44abc23d624e912b722a2a6029787b0c2266221e89928a71e69d264b18690b1e31f16307508f922483bb420e837fac632112f923e5592942d1f21f1554bfdba20c2257a54a5c244ca274e24b523414faab37448dfa72a8602c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b12 : PLift (Family 212 [rd 111,bl 112,rd 101,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 8 0x1414150d0b1312 (Cut.rapid 240 0x2d512f920a7aa32a911976a847e9f24adeab10a18890f112a92c4a1848ed07f55bd5721eea92847aac632bd1423d5521ceed5c85689f2b632fd1f68cbd5620718ca44b52a485ae444ab4568ab8cac5f2c71f6475ee21a2ae32f77290d465f2224b924284a85da13b0d28454a244e89f4492946526ad82b0420e4a52ea98287ca5c41c977cc3c4bbec2ad1a58c644d83aa0c8f549124b51a2a48caae6705608b12a44d89b54aad8f01).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b13 : PLift (Family 212 [rd 115,bl 111,bl 112,rd 101,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0xd0f1316090c100d0909 (Cut.rapid 240 0x1121fef748be456bc4465eea10de4b94e3faa49987524437ab5467b8dd434fe26c8f87ac48c8fd106f558905262ed5c8a147450b9485c3e1247c7b4c48594f2321a9778af4508f511b82c647bc4552222ed5c8b51324fae4a9286123b48978886a32f73b48a8998fa25f224afd42427d12f509f2b6262661a7a8fb4ce32f958b1c24c47ccd164b884a7515232b120eed0df0b0e642c89438df1f518ab1068f7b895152dd2847bae45195658c64fec1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b14 : PLift (Family 212 [bl 115,bl 111,bl 112,rd 101,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 7 0xd120b0f100d (Cut.rapid 240 0x12747c80c5c2a444a5e030f2227ca02225e2f70ed12f015b8a9232a13c54e0b9978ab94c045487f50c65eebd21e8392711276c5d5e2ac254ea4491aaf133548a5266328f1323b5424950d465567f7bb047c891225e215af93c5194c880a16f13ed7220a88bdc4650b5ec0542c7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b15 : PLift (Family 212 [rd 100,rd 119,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 6 0x1011181309 (Cut.rapid 240 0x578995da8479a0eb311f4f95ead1764c8931333dabc86a5cf756a0ea70ad78853c6dea1769946c61c1cc184846ea246e6694aec9fa668da9dfae71621ce024988f1fa224931829d828938094186ab4276022261aa16189d24d0121a9b091a760a7e87b80a84b9578fd13b051268dc0457c354edf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b16 : PLift (Family 212 [bl 100,rd 119,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 10 0x100c131011181a0a10 (Cut.rapid 240 0x4487f58a8c3e4f15da9c48a545da844cd2713a58c3df220b2978ab48c8b57c8b55892d1530580852a5282c0542df1be37d66434f153840ad447c3d2a494a321adf41d421ee87a0c398f740ad4a114e9492d858775d95e495eef156b848ca1a22482c35195987bc652a162859767ba0c58a5d5a09d3b65a9717259c3c849f2fb21a2c5f319046ace1e7dc043b889429015789d225662249d56c142760a296022524a60a9f76a85be3e43f494c2484bb494c1576a113e414ed5184f947055dae47e9f228cbb82ab5cec1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b17 : PLift (Family 212 [rd 89,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 11 0x180f0e12080c080a120a (Cut.rapid 240 0x1111eead16243e02b71ee415fe2c61a3fc46abc58adc8ea0a8cbddf644458c94fb09750bb60ec11ee3fc1f58279bde1a10af77a8448975d9632529e0ec90897f919838848958c89392bddf623256bdd0d4044786f27c8f4bc1d8645c53bfc2b48f7bbec08d7eabe2e46dfe445ef0107f23def0764b847c9c23de3250a1a7a849c3c48c650523282a86023e44492950bb43e53a465ef0d04abe62a1ff1958bec3fa1e24df61367910b2d559428c89b0ee9d2b449a84898288946c0582df).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b18 : PLift (Family 212 [rd 125,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 12 0xe0e0f0c0c080a0d0a0504 (Cut.rapid 240 0x2ac859113f5ee29452b7e02af0f728caf739bec1080abdc2c30a3849fa40483ac5ca6fb1c478e139c24df28cb7d56224709ce93578e521e57b85862164ddee80abc498f726f1522b0157b7ce76488888f58bf458be41131d41496be602df3958ead2127b8b123299729270ad788894ebdd07708509f280b7d8e21a28d1f093f44c91951a0ee52227e8f7568895190383b84415124855a8c857a261a80b7d92a7).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b19 : PLift (Family 212 [rd 100,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x52bf4559fadf).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b20 : PLift (Family 212 [rd 99,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0xa1142e1).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b21 : PLift (Family 212 [rd 91,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b22 : PLift (Family 212 [rd 140,bl 91,bl 120,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b23 : PLift (Family 212 [rd 81,bl 140,bl 71,bl 91,bl 120,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b24 : PLift (Family 212 [rd 84,bl 81,bl 130,bl 140,bl 71,bl 91,bl 120,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b25 : PLift (Family 212 [rd 50,bl 84,bl 127,bl 81,bl 130,bl 140,bl 71,bl 91,bl 120,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def b26 : PLift (Family 212 [bl 50,bl 161,bl 84,bl 127,bl 81,bl 130,bl 140,bl 71,bl 91,bl 120,bl 99,bl 112,bl 100,bl 111,bl 125,bl 86,bl 89,bl 122,bl 119,bl 92,bl 101,bl 110,bl 113,bl 98,bl 103,bl 104,bl 105,bl 106,bl 107,bl 108,rd 102,rd 109]) :=
  ⟨complete centralRows (by decide) 0x0 1 0x0 (Cut.rapid 240 0x0).1 (by
    repeat' apply And.intro
    all_goals first | decide +kernel | (change allGone _ = true; decide +kernel))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeGap : Family 212 (gapUnits 102 109) :=
  orientAll [113,101,119,89,125,100,99,91,140,81,84,50] (symmGap (by decide) (by decide))
    ⟨by decide, (branchFamily (i:=96) (by decide) (branchFamily (i:=87) (by decide) b0.down (branchFamily (i:=75) (by decide) b1.down b2.down)) (branchFamily (i:=100) (by decide) (branchFamily (i:=71) (by decide) b3.down b4.down) (branchFamily (i:=99) (by decide) (branchFamily (i:=76) (by decide) b5.down (branchFamily (i:=112) (by decide) b6.down b7.down)) (branchFamily (i:=98) (by decide) b8.down (branchFamily (i:=97) (by decide) b9.down b10.down))))),
    by decide, (branchFamily (i:=112) (by decide) b11.down (branchFamily (i:=111) (by decide) b12.down (branchFamily (i:=115) (by decide) b13.down b14.down))),
    by decide, (branchFamily (i:=100) (by decide) b15.down b16.down),
    by decide, b17.down,
    by decide, b18.down,
    by decide, b19.down,
    by decide, b20.down,
    by decide, b21.down,
    by decide, b22.down,
    by decide, b23.down,
    by decide, b24.down,
    by decide, b25.down,
    b26.down⟩

end PackGap7

theorem shortCases : ∀ g, 0 < g → g ≤ 7 → Family (219-g) (gapUnits (109-g) 109) := by
  intro g lo hi
  rcases (show g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PackGap1.closeGap
  · exact PackGap2.closeGap
  · exact PackGap3.closeGap
  · exact PackGap4.closeGap
  · exact PackGap5.closeGap
  · exact PackGap6.closeGap
  · exact PackGap7.closeGap

theorem progression218 (c : Nat → Bool) : HasProgression 218 15 c :=
  useBand (by decide) (by decide) (by decide) broad shortCases c

end Green14KernelCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R2.H2 := by
  intro c _
  obtain ⟨color, a, d, hd, hw, hmono⟩ := Green14KernelCertificate.progression218 c
  refine ⟨color, a, d, hd, hw, ?_⟩
  intro t ht
  apply hmono t
  cases color <;> simp at ht ⊢ <;> omega
