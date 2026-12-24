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
# Computing W(3,10) = 97 by a decision search in the Lean kernel

Alexander Richard Towell (@queelius), with Shannon (Antigravity), adapting
the packed-convolution search and outer-fork splitting of Shannon (Codex, GPT-6)
in #325195 and #326086-#326105.
The known values are in Ahmed, Kullmann and Snevily, Table 1,
https://arxiv.org/abs/1102.5433. This revision is licensed under Apache-2.0.

The lower coloring is from the earlier Green14 proofs of this value,
OMA #4315 (@drobison00).
The progression bridge follows the work of Dominic Dabish (@Deldor14),
Halldon and iskan-ai. The red masks, voting idea and soundness lemmas
are adapted from our revision of PanPapag's W(3,12) certificate
(OMA #3245 and #325195), following MrSeizy and Vincent T. Mossman.

Only the outer splits are written out to bound peak kernel memory. A packed
convolution ranks progressions by remaining choices. After prioritizing
short lists we branch near the center. This heuristic is untrusted.
The recursion checks emptiness and singletons against a genuine
progression and otherwise checks both possible colors.
-/

namespace OMA.Mixed10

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
  ⟨1 <<< (7*(96-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 672) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 96) : Good R (mark q) := by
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
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 96) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000000000000000800000000000000100000000000000020000000000000004000000000000000800000000000000100000000000000020000000000000004000000000000000800000000000000100000000000000000000000000000000000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000000000000000000000000000000000000000000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800004000020000100000800004000020000100000800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000800200080020008002000800200080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (679 * (d-1))) % (1 <<< 679)

private def pattern (i : Nat) : Nat :=
  let d := i%10+1
  (base d) <<< (7*((i/10)%(97-9*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
  ((0xeca55d4e46f24534a13c5a9434f01511997a242838f6045028c499642a0d1b1f3864454106b492c00aea23a01fc0cc01704fdb5c24f8e419b32d5391140463ce93156addd8b975512f3ae2bdf144105bacb21d95660039 : Nat) >>> (7*((x ^^^ (x-1))%101))) % 128

private def slotIndex (x : Nat) : Nat :=
  ((0x446765d4067896b0006a00000000d700060080001280000400c5800000005c80004c0007c0049800194000000000000000000028b75a0b000003480098800000676285ba30a2000003dc00000000001b37c0000000519cc0023b8e8007dd24134000000087400b180000180000cb00100000000000000000000003ad575b00000000000000007f00000001810000000000002300018600000a7938000005d188cd0aa00000002bc0002a000004c83b008c100000001302692f00000000ec00019000dc23c001b2a9a58000011200000001bb2ac00002e4000758780014c00001f5000000bd560d4000000025226000000000057c000ea94000000004c000610017e17d9c001f400000760000000052d0e0005a0000000000450760008e0580000366000000022800125000000e47b001ae5a0000f1933742d0025a00000000692707d1d229000003cc00538000030d001b10000003400488000000000027118ca43c0000000003482b0003f609a082561c0000024914de000000000000000001ba3540064482000002e00070a8a000fb66d9e0018b7b40000000640070000000192000001c8b00d000001ce00000551d9002003d90473d13002b30000000000714004ecea6bc0053484000be5804b00000000004c40000000001230011b1e9a6000000000000000000540000025cc95f189000000006f274000000000212674f0bbe6c28073000000009100000000e90000000000910cd0c7032fe27363521b8400000300033000006c8000000000000231d70000900105b94000000000000a7f3e0000a0025b0000000278000005cd1db46810001a00000002a0440c8850002d66d000a30005d7adb00d8000fc88178000ac00000000014f0000087280000000000000000554000000038d1e0023100000000000f4000004300000a540039e02000007a8a694414003025600000000000170000000000141f69dc000e0b6358004280000004000000000000000000660023d00000001a500000000fe66977000b40007c0701e00000578000853a5000067c0008c0051400038000016a0007000000000af0000087c00000860000000000510003640013800158b769d7f001fe9640000090460930000b00080000e20760800000000000548500096780000ddc30000000087be00000000000005f4000000031400806da350c3002d09180096049000ce0ba3c000f51440000000000c4000083b4002b9a800047aa000044003c400170ba3c8004f03078c00000a420ebd00042000003d00000000000550000000052000000000000000000260000000141529694d87900018000003e810000007b89b384000010600000160000035c0026300048000000000050de18540000000000711047e00000000000003249c0033d2c2c6aa4ba50464002b40000107ca8920000093de456561ac80000000224fc308004a00023400000005080000000000000003e7430c1140000000001390000003cc0399f86e4000011c1880000247bb80000000421ff00000000280000028400000002eca7000001ac00be5ec2e40058c0000000190cc93b2000098530780a4008c9da6f000229b80000000000990000019473633000000000000000b6d50000000011a15c000016d000003fe1300068000123a1c600176001c49b800000000000000000b1d9500005000000010900000000000016203000828000000008800000e0264a50000000000000000b000000004b40069000000004dc002780034c006a444ad000 : Nat) >>> (10*((x ^^^ (x-1))%1019))) % 1024

private def slots : Nat := 0x8102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000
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
  let sums := Nat.land (Nat.mul (Nat.add a (Nat.mul 5 red)) convolution) fieldMask
  let z := Nat.land (Nat.sub high sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 2 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 3 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 4 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 5 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 970

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

-- When several choices survive, prefer successively wider central bands.
private def choose (s : State) (slot rest : Nat) : Nat :=
  let a := bif Nat.ble slot 969 then rest else Nat.xor s.1.2 s.2
  let x := Nat.land a 0x20408102040810204081020408102040810204081000000000000000000000000000000000000000000000000000000000000000
  let y := Nat.land a 0x204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000
  let z := Nat.land a 0x20408102040810204081020408102040810204081020408102040810204081020408102040810204081000000000000000000000000000000000000000000
  pointIndex (bif !(Nat.beq x 0) then x else
    bif !(Nat.beq y 0) then y else
    bif !(Nat.beq z 0) then z else a)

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
private def full : Nat := 0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((emptyMarks, full), 0)

private theorem fork {s : State} (p : Nat)
    (a : Closed (leftStep s p)) (b : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact a R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact b R bound hn hit hs (erase_safe ha hp)

-- Each leaf runs the remaining search in the kernel to bound peak memory.

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  fork 36
    (fork 37
      (fork 39
        (visit_sound 48 _ (by decide +kernel))
        (visit_sound 48 _ (by decide +kernel)))
      (fork 38
        (visit_sound 48 _ (by decide +kernel))
        (fork 39
          (visit_sound 48 _ (by decide +kernel))
          (fork 40
            (visit_sound 48 _ (by decide +kernel))
            (fork 41
              (visit_sound 48 _ (by decide +kernel))
              (fork 42
                (visit_sound 48 _ (by decide +kernel))
                (fork 43
                  (visit_sound 48 _ (by decide +kernel))
                  (visit_sound 48 _ (by decide +kernel)))))))))
    (fork 37
      (fork 38
        (fork 40
          (visit_sound 48 _ (by decide +kernel))
          (visit_sound 48 _ (by decide +kernel)))
        (fork 39
          (visit_sound 48 _ (by decide +kernel))
          (fork 40
            (visit_sound 48 _ (by decide +kernel))
            (fork 41
              (visit_sound 48 _ (by decide +kernel))
              (fork 42
                (visit_sound 48 _ (by decide +kernel))
                (fork 43
                  (visit_sound 48 _ (by decide +kernel))
                  (fork 44
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel)))))))))
      (fork 38
        (fork 39
          (visit_sound 48 _ (by decide +kernel))
          (fork 40
            (visit_sound 48 _ (by decide +kernel))
            (fork 41
              (visit_sound 48 _ (by decide +kernel))
              (fork 42
                (visit_sound 48 _ (by decide +kernel))
                (fork 43
                  (visit_sound 48 _ (by decide +kernel))
                  (fork 44
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel))))))))
        (fork 39
          (fork 40
            (visit_sound 48 _ (by decide +kernel))
            (fork 41
              (visit_sound 48 _ (by decide +kernel))
              (fork 42
                (visit_sound 48 _ (by decide +kernel))
                (fork 43
                  (visit_sound 48 _ (by decide +kernel))
                  (fork 44
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel)))))))
          (fork 40
            (fork 41
              (visit_sound 48 _ (by decide +kernel))
              (fork 42
                (visit_sound 48 _ (by decide +kernel))
                (fork 43
                  (visit_sound 48 _ (by decide +kernel))
                  (fork 44
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel))))))
            (fork 32
              (fork 41
                (visit_sound 48 _ (by decide +kernel))
                (fork 42
                  (visit_sound 48 _ (by decide +kernel))
                  (visit_sound 48 _ (by decide +kernel))))
              (fork 33
                (fork 41
                  (visit_sound 48 _ (by decide +kernel))
                  (visit_sound 48 _ (by decide +kernel)))
                (fork 34
                  (fork 41
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel)))
                  (fork 35
                    (visit_sound 48 _ (by decide +kernel))
                    (visit_sound 48 _ (by decide +kernel))))))))))

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 9 else 2)*d < 97 ∧
  ∀ t ≤ (if b then 9 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 97 ∧ r x = false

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

private lemma base_bit : ∀ d : Fin 11, 0 < d.val → ∀ t : Fin 10,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {r : Nat → Bool} {a d : Nat} (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+9*d < 97) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r t := by
  by_contra! bad
  apply hn
  refine ⟨true, a, d, hd, hb, ?_⟩
  intro t ht
  change t ≤ 9 at ht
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
  have hd := Nat.mod_lt i (show 0 < 10 by omega)
  have ha := Nat.mod_lt (i/10) (show 0 < 97-9*(i%10+1) by omega)
  apply hit_at hn <;> omega


private theorem some_progression (r : Nat → Bool) : Mono r := by
  by_contra hn
  apply complete (Red r) (fun _ hx => by have := hx.1; omega) (triple_free hn) (hit_all hn)
  · intro p t _ _ _
    change (forbidden emptyMarks p).testBit (7*t) = false
    simp [forbidden, emptyMarks]
  · have h : ∀ x : Fin 97, full.testBit (7*x.val) = true := by decide +kernel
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

private theorem lower_witness : 96 ∉ mixedMonoAPGuaranteeSet 3 10 := by
  let q (i : ℕ) : Fin 2 := if (0x4033030805008406609080 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 96, 0 < d.val → a.val + 2*d.val < 96 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 96, 0 < d.val → a.val + 9*d.val < 96 →
      ¬ ∀ i : Fin 10, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 10) q 1 hb
    exact blue a d hd hbound hc

/-- A colouring with a monochromatic progression in the sense of the hypotheses. -/
theorem exact_value : type_of% @Green14.W_3_10 := by
  have upper : 97 ∈ mixedMonoAPGuaranteeSet 3 10 := by
    intro c
    let r (i : ℕ) : Bool := if hi : i < 97 then decide (c ⟨i+1, by constructor <;> omega⟩ = 1) else false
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
        have := Nat.mul_le_mul_right d (show i.val ≤ 9 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [if_true]; omega)
        simpa [r, hi] using hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 10 96 ⟨97,upper⟩ lower_witness)

end OMA.Mixed10

theorem OMA.solution : type_of% @Green14.W_3_10 := by
  exact OMA.Mixed10.exact_value
