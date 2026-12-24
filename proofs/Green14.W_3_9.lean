import FormalConjectures.GreensOpenProblems.«14»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Computing W(3,9) = 77 by a decision search in the Lean kernel

Alexander Richard Towell (@queelius), with Shannon (Codex, GPT-6).
The known values are in Ahmed, Kullmann and Snevily, Table 1,
https://arxiv.org/abs/1102.5433. This revision is licensed under Apache-2.0.

The lower coloring is from the earlier Green14 proofs of this value,
OMA #591 and #19729 (@Deldor14 and @wtho704).
The progression bridge follows the work of Dominic Dabish (@Deldor14),
Halldon and iskan-ai. The red masks, voting idea and soundness lemmas
are adapted from our revision of PanPapag's W(3,12) certificate
(OMA #3245 and #325195), following MrSeizy and Vincent T. Mossman.

This search needs no external decisions or stored refutation. A packed
convolution ranks progressions by remaining choices. After prioritizing
short lists we branch near the center. This heuristic is untrusted.
The recursion checks emptiness and singletons against a genuine
progression and otherwise checks both possible colors.
-/

namespace OMA.Mixed9

private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False

private lemma distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)

-- Four views of the chosen red positions give every forbidden third point
-- by shifts. The last two views compress even and odd positions separately.
private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat

private def mark (q : Nat) : Marks :=
  ⟨1 <<< (7*(76-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 532) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 76) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold forbidden mark
  split_ifs <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega

private lemma join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  unfold forbidden at *
  unfold join
  split_ifs at * <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]

private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  let bad := forbidden s p
  (join s (mark p), (a ^^^ (a &&& bad)) ||| (1 <<< (7*p)))

private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 76) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x10000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000000000000000000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000000000000000000000000000000000000000000000000000000000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (539 * (d-1))) % (1 <<< 539)

private def pattern (i : Nat) : Nat :=
  let d := i%9+1
  (base d) <<< (7*((i/9)%(77-8*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
  ((0x262920190bf54d530070702876e481038eb6015352e43478da114750403100c9024362a31d671004912a04253045e991a4c59f450df17087962b763982e8a3d3801804b4a5ee4023 : Nat) >>> (7*((x ^^^ (x-1))%83))) % 128

private def slotIndex (x : Nat) : Nat :=
  ((0xc4000020b000006e57a5653e000000000018c00000c8000ad00000001121c57b00000000000000012caf16c37000000001c048c005c950000055c8100000000ea0006000000000000004554000000cb2b8000541e558000000011169805c310c005d000000004b02f00000104041e000001a0000c600000000b8000002480084c00000000000034000000793d4000008b0e00000000000bf00000000581343a69c1d4f2255c40000000000000303d3bd8f2581913c00000d86540024d320000046082094e339000539f0084000009b000003ac0044400000007e40034400001d5614000010f2717d70800000f61de5b41c001182700000001ba000010e4006c0003b80000000000002d0ff000000003f7500007d01418000006400000000d300000000000011b0023700000001a80002e0000071000000003f400120005c8001540000000000ab3dc0000000041ef48000001f80c0003cc0000000288000005e294fe06c0500000000001700000000000005cc000000067c020a8000000065a1d00087000004ec0060c520605300000090bd3e15f000001a000001580000a09800000110005a2340040080001600014f0002300168001de0004030a520000000144000f40007a000570007e0000b370ec0000028ca823000000657740082800000764fca679c000000035000058001ccd242529000000000048c002100058400618003245d0003b00000001cd80a1c0009d000000006e00124001a92d80000000000005f0000000058870000754b40003908000000ac00000ca000003f04251400000002c1970001a002640008a2647b0a400000001458e36400399171a8001fc006c4003058400133001362b033000ed1286c000000000020c00000e173214000002d40000000000002dc00000000006622400000611a400000000c8000000072c000813400000000000000000000000a7000000d1e600000000000005f00000000140006d0000051c0003c00018000000027c00000000018d7582c000008b84e4a8ba024e25a80000110000009250e4f40036c0000000000000d9461c9055218c0011a0000000000020002c40000c07034002440000000000000a19e13000000000f0001246700000001bb26800220000000000056000c7000000000004c000009427922000002e4dd0b400368001512b4646f0000024240290cf00000000be5ace5000004853500000000006c94d0000008800 : Nat) >>> (10*((x ^^^ (x-1))%709))) % 1024

private def slots : Nat := 0x102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000
private def high : Nat := slots <<< 6
private def fieldMask : Nat := slots * 127
private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (7*p)))

private lemma erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (7*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, hne]


private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (a + 5 * red) convolution) fieldMask
  let z := Nat.land (Nat.sub high sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 1 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 2 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 3 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 4 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 5 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 693

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

-- Prefer an unset point in the second half when no short list is known.
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < 693 then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& 0x10204081020408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000
    pointIndex (if back = 0 then free else back)

private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    if rest = 0 then true else
      let p := choose s slot rest
      visit fuel (leftStep s p) &&
        (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))

private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    let p := choose s slot rest
    obtain ⟨t,hbit,ht⟩ := hit slot
    have hr : rest.testBit (7*t) = true := by simp [rest, hbit, ha t ht]
    have nonempty : rest ≠ 0 := by intro h; simp [h] at hr
    change (if rest = 0 then true else visit fuel (leftStep s p) &&
      (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))) = true at hw
    rw [if_neg nonempty, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    by_cases hp : R p
    · exact ih _ hw.1 R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
    · rcases hw.2 with hsingle | hright
      · rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
        exact hp ((show t = p by have := of_decide_eq_true hr; omega) ▸ ht)
      · exact ih _ hright R bound hn hit hs (erase_safe ha hp)

private def emptyMarks : Marks := ⟨0,0,0,0⟩
private def full : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((emptyMarks, full), 0)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  visit_sound 77 initial (by decide +kernel)

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 8 else 2)*d < 77 ∧
  ∀ t ≤ (if b then 8 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 77 ∧ r x = false

private lemma triple_free {r : Nat → Bool} (hn : ¬ Mono r) : NoTriple (Red r) := by
  intro a d hd h₀ h₁ h₂
  apply hn
  refine ⟨false, a, d, hd, h₂.1, ?_⟩
  intro t ht
  change t ≤ 2 at ht
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he] using h₁.2
  · simpa [he] using h₂.2

private lemma base_bit : ∀ d : Fin 10, 0 < d.val → ∀ t : Fin 9,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {r : Nat → Bool} {a d : Nat} (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+8*d < 77) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r t := by
  by_contra! bad
  apply hn
  refine ⟨true, a, d, hd, hb, ?_⟩
  intro t ht
  change t ≤ 8 at ht
  have hle := Nat.mul_le_mul_right d ht
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
      base_bit ⟨d,by omega⟩ hd ⟨t,by omega⟩
  cases he : r (a + t*d) with
  | false => exact False.elim (bad _ hm ⟨by omega, he⟩)
  | true => rfl

private lemma hit_all {r : Nat → Bool} (hn : ¬ Mono r) : Hits (Red r) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 9 by omega)
  have ha := Nat.mod_lt (i/9) (show 0 < 77-8*(i%9+1) by omega)
  apply hit_at hn <;> omega


private theorem some_progression (r : Nat → Bool) : Mono r := by
  by_contra hn
  apply complete (Red r) (fun _ hx => by have := hx.1; omega) (triple_free hn) (hit_all hn)
  · intro p t _ _ _
    change (forbidden emptyMarks p).testBit (7*t) = false
    simp [forbidden, emptyMarks]
  · have h : ∀ x : Fin 77, full.testBit (7*x.val) = true := by decide +kernel
    exact fun x hx => h ⟨x,hx.1⟩

open Set Green14
open scoped Classical

theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)


private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2
  omega

private theorem lower_witness : 76 ∉ mixedMonoAPGuaranteeSet 3 9 := by
  let q (i : ℕ) : Fin 2 := if (0xc08a304020c510300 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 76, 0 < d.val → a.val + 2*d.val < 76 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 76, 0 < d.val → a.val + 8*d.val < 76 →
      ¬ ∀ i : Fin 9, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 9) q 1 hb
    exact blue a d hd hbound hc

/-- A colouring with a monochromatic progression in the sense of the hypotheses. -/
theorem exact_value : type_of% @Green14.W_3_9 := by
  have upper : 77 ∈ mixedMonoAPGuaranteeSet 3 9 := by
    intro c
    let r (i : ℕ) : Bool := if hi : i < 77 then decide (c ⟨i+1, by constructor <;> omega⟩ = 1) else false
    obtain ⟨b,a,d,hd,he,hm⟩ := some_progression r
    cases b
    · left
      apply progression_at (a := a) hd c 0
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 2 by omega)
        simp only [Bool.false_eq_true, if_false] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [Bool.false_eq_true, if_false]; omega)
        have hv : ¬ c ⟨a+i.val*d+1, by constructor <;> omega⟩ = 1 := by
          simpa [r, hi] using hh
        exact (show ∀ x : Fin 2, ¬ x = 1 → x = 0 by decide) _ hv
    · right
      apply progression_at (a := a) hd c 1
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 8 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [if_true]; omega)
        simpa [r, hi] using hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 9 76 ⟨77,upper⟩ lower_witness)

end OMA.Mixed9

theorem OMA.solution : type_of% @Green14.W_3_9 := by
  exact OMA.Mixed9.exact_value
