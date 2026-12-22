import FormalConjectures.GreensOpenProblems.«14»

/-
# A certificate for W(3,12) = 135

Alexander Richard Towell (@queelius) with Shannon (Codex, GPT-6).
This revision computes both finite searches in small parts. It adapts the
mask lemmas and window arguments in PanPapag's proof (#3245), as revised
by eltociear and in our earlier submission (#325195), Apache-2.0.

The heuristic looks for short lists of options with a packed convolution
using one vote for each allowed position and five more for each red point.
It suggests a progression and a split. Every forced move requires the
actual singleton test. A contradiction requires an empty intersection.
All remaining decisions check both colors. Only the outer splits are written out to limit peak memory.

An avoiding coloring of a 134-point interval must give positions 66 and 67
the same color (zero-based). Reflection gives both directions from one
asymmetric case. Overlapping the two windows in 135 points therefore forces
positions 66, 67 and 68 to agree. Three red points are already a progression.
The three-blue case uses MrSeizy's propagation argument on a 131-point window.

The value was obtained by Landman, Robertson and Culver and is
recorded by Ahmed, Kullmann and Snevily. The certificate
search and its bit-mask soundness proofs adapt MrSeizy's PRs 1879 and 2630
and Vincent T. Mossman's PR 1192. The 131-point gap lemma and its use of
reflection come from MrSeizy's PR 2952. The lower coloring and the passage
to the extremal number come from iskan-ai's PR 1572, following Halldon's
PR 1046 and Dominic Dabish's PR 591. Each search is checked by reduction in the Lean kernel.
-/

namespace OMA.Window131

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
  ⟨1 <<< (7*(130-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 910) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 130) : Good R (mark q) := by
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
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 130) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x200000000000000000010000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000000000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000000000000000000000000000000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000000000000000000000008000000000000080000000000000800000000000008000000000000080000000000000800000000000008000000000000080000000000000800000000000008000000000000080000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000008000000800000080000008000000800000080000008000000800000080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000010000080000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000800200080020008002000800200080020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (917 * (d-1))) % (1 <<< 917)

private def pattern (i : Nat) : Nat :=
  let d := i%11+1
  (base d) <<< (7*((i/11)%(131-11*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
  ((0x8045370a16004c5978653c4b4e11571e193d752a0301351036132f60661c006d7d686c02643a0579225269500e00045f18005a62737e5c252c2b006b0f4d44326e420c2d76317251002977000854263e70716a17392e1d15405d1a493f530b240d67344a7f1f47272338284361211b74587b557a46486f30825e63125609068120331407415b4f7c003b : Nat) >>> (8*((x ^^^ (x-1))%139))) % 256

private def slotIndex (x : Nat) : Nat :=
  ((0x133735c429cab816000fd06cca41d40008416c0000011e80000000000437000000000000000000000016600000000000568001da000180000000005ad0500000000118910068000000c9436000000000000004bc00000000000000180010a000000000002f90fe18a7e24c2aa0001c00000000000000544000f48000aa000002d60009b0000b933a001ea80000004400260001058000a34d01d4f800011219cdd982000c70d70000004d00021f0000c4000c10000014f80000051894800310494001a400076c8b9200500b400000000001780003c8000e880039e38400000392000090ec45400000000000880d68003aa0000000005ca2e41800000c986e800000000c700025c0000000706000000000000644001090002d4002369a0000000940860008999000052a6280011e000000002ac0019d80029e00231000000ed000000000028000003461405e836000460002981860002da414560000e0002cadf80018f77c000001be000abc2200094a000429fa12200188800000a54298002cc000650cd0013c400054142000000000011b41d800000000000000744000000000038ce40240002e0d286c000b35b2800006001140571540007f89e000000000003ea174000000000002f800000cc400072000000bba8d000001a2835000c8c000000001d0000000009a80037b0000018680000035a8e8873781690380064a00069800360000644db37064c00000000bb4002ee1fc0000037d2de4e896800000878541c412c000001500000000012c0e00002e10d000001238000002480000057400000000078b840000000000000004000000248007a60000000028e491721a70fc0018d0000003d96206f0000014600030c14823800000428560271343a0001c60008f0000000000000029900082c0002b000e740040a01a0000017c3d0000001ea2f6000fe80059c00134ba8000002730000eea80208000004c1358003ca2c8fe25e034000268f20005093f000000000002b8000001a7b91000000001d900000000000000208003de00071c3504509e000001d400000051000000824000005026987c41718e000002cc00000061102000001f5000374000000004ba660d8ac3000001763884ea2a4000000000000018d00046c0038747d134002e517e144000002dc0004d80037edc44c0000f8000000000000000000000000412800000948e1b5000017800000000000000000005880044c468fac00000000002891f20009299c800000ea80000000024c3200022c5b400000000aac000002b61940010b000efc000001989de0580019600000000000a840007986c000000f45720000000026a958000008580000012139c000818004100000017a000000001700000017d8000000fd2400000000075800000f50630002b2e9c00000090000000594389e0004200000012a80000077c00415202000cf0405b00009189f0006be10b040d608400000000089450000002200001321e2c400000000001810000000011390e000000bcbf500013000000000848000000000000001d000000000000011e4003bd5f44d8033a90000000026d000adca18cf156230c1a1d61ef7c001786b649a110000004540014570c0000038900000000327000000001dd0e28451bb102b0d45ae80000000000000496204000004840011910c60c001a20005ee0002c01859e000000006e05c40004e0000000008a000000000000e6000950a04a83e47780000074000000000e7c003949080794180079515c0000011a000000000000019e000000000ce0f7000310000002b80000000010c22c000000000000480003e000000004be001b30000ec344a00000000006935a5b22dc00138000000000002c2664f79b955a00000000000c6400000324510000023680f52000000037000000636b088c800000ab0000007260007e8000f42740032e000001518000007985706d000ffc0000000000000367000840000002780015700002923c31800000468002130008fc531c500000000152000cc000000120000002355546a0000be000184002c11d2988001728020006f97d9340000000020800098800058001308000d2e480039c0000c8000000000023c19a00000000000000350002219320000000000079c040000000015a80000052c000002c6538001a9000000000005002b4000000000000000001c3546711e07248939d070003919e800000041658e500008000000000000003240000a4118007902f215800000fd8000007d24ed5212f26e0003e8ee40a0548a000000000000000002eda9000000604cb9050000640040c0dce78001671f49361680000059000000000924000004e829400000630800233c968c4e4ee0003e8898001bd07c3b400000000000c632f016000d9b721ce000000956b83680004b094211da800168000a69870000017c0000003600019b52c4ac402572ed2bca6294000000210004fe47c002c006e00000000054a396d00060a000000001ae000e50000009d8002ef0f6378001d313800000000000f800b800000014004633bd2e99d000000381160000000000000000000000000000ec8002b60011616b8007663cc07a290001a0000000000000013f0000022100040cc38000e26067fcd100000000000000000001a38006d02d8c22e34a710400000000001449f352eb14000004660003300091c0ccfd96042a3d4001fe0011b8000561600000d800000574f88000000000033228200000185504001be0003a40010b1b20000000002f000000600002a200000000 : Nat) >>> (11*((x ^^^ (x-1))%1451))) % 2048

private def slots : Nat := 0x1020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000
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
  bif !(Nat.beq z 0) then slotIndex z else 1441

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

-- When several choices survive, prefer successively wider central bands.
private def choose (s : State) (slot rest : Nat) : Nat :=
  let a := bif Nat.ble slot 1440 then rest else Nat.xor s.1.2 s.2
  let x := Nat.land a 0x102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let y := Nat.land a 0x4081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000
  let z := Nat.land a 0x81020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000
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

private def initial : State := ((mark 61, 0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081), 1 <<< 427)

private theorem fork {s : State} (p : Nat)
    (a : Closed (leftStep s p)) (b : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact a R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact b R bound hn hit hs (erase_safe ha hp)

-- Each terminal lemma runs the search on one part of the tree. This
-- bounds the memory used by an individual call to the kernel.

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  fork 49
    (fork 50
      (fork 52
        (visit_sound 56 _ (by decide +kernel))
        (fork 53
          (visit_sound 56 _ (by decide +kernel))
          (visit_sound 56 _ (by decide +kernel))))
      (fork 51
        (visit_sound 56 _ (by decide +kernel))
        (fork 52
          (visit_sound 56 _ (by decide +kernel))
          (fork 53
            (visit_sound 56 _ (by decide +kernel))
            (fork 54
              (visit_sound 56 _ (by decide +kernel))
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel)))))))))))
    (fork 50
      (fork 51
        (fork 53
          (visit_sound 56 _ (by decide +kernel))
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (fork 55
              (visit_sound 56 _ (by decide +kernel))
              (fork 57
                (visit_sound 56 _ (by decide +kernel))
                (fork 58
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 60
                    (visit_sound 56 _ (by decide +kernel))
                    (visit_sound 56 _ (by decide +kernel))))))))
        (fork 52
          (fork 53
            (visit_sound 56 _ (by decide +kernel))
            (fork 55
              (visit_sound 56 _ (by decide +kernel))
              (visit_sound 56 _ (by decide +kernel))))
          (fork 53
            (visit_sound 56 _ (by decide +kernel))
            (fork 54
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 56
                  (visit_sound 56 _ (by decide +kernel))
                  (visit_sound 56 _ (by decide +kernel))))
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 56
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 57
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 58
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 60
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 66
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel))))))))))))
      (fork 51
        (fork 52
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (visit_sound 56 _ (by decide +kernel)))
          (fork 53
            (fork 54
              (visit_sound 56 _ (by decide +kernel))
              (visit_sound 56 _ (by decide +kernel)))
            (fork 54
              (visit_sound 56 _ (by decide +kernel))
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 44
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel))))))))))
        (fork 52
          (fork 53
            (visit_sound 56 _ (by decide +kernel))
            (fork 54
              (visit_sound 56 _ (by decide +kernel))
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 56
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 57
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 58
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 59
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 45
                          (visit_sound 56 _ (by decide +kernel))
                          (fork 47
                            (visit_sound 56 _ (by decide +kernel))
                            (visit_sound 56 _ (by decide +kernel)))))))))))
          (fork 53
            (fork 54
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (visit_sound 56 _ (by decide +kernel)))
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 56
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel)))))))
            (fork 54
              (fork 55
                (visit_sound 56 _ (by decide +kernel))
                (fork 56
                  (fork 57
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 59
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel))))
                  (fork 57
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 58
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 59
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 43
                          (visit_sound 56 _ (by decide +kernel))
                          (fork 45
                            (visit_sound 56 _ (by decide +kernel))
                            (visit_sound 56 _ (by decide +kernel)))))))))
              (fork 55
                (fork 56
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 60
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 44
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel)))))
                (fork 44
                  (fork 56
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 45
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel))))
                  (fork 45
                    (fork 56
                      (fork 57
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 58
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel))))
                      (visit_sound 56 _ (by decide +kernel)))
                    (fork 46
                      (fork 56
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel)))
                      (fork 47
                        (fork 56
                          (visit_sound 56 _ (by decide +kernel))
                          (fork 57
                            (visit_sound 56 _ (by decide +kernel))
                            (visit_sound 56 _ (by decide +kernel))))
                        (fork 48
                          (fork 56
                            (visit_sound 56 _ (by decide +kernel))
                            (visit_sound 56 _ (by decide +kernel)))
                          (visit_sound 56 _ (by decide +kernel)))))))))))))

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 11 else 2)*d < 131 ∧
  ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 131 ∧ r x = false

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

private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 12,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {r : Nat → Bool} {a d : Nat} (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+11*d < 131) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r t := by
  by_contra! bad
  apply hn
  refine ⟨true, a, d, hd, hb, ?_⟩
  intro t ht
  change t ≤ 11 at ht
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
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 131-11*(i%11+1) by omega)
  apply hit_at hn <;> omega


private theorem gap {r : Nat → Bool} {o : Nat} (ho : o ≤ 4)
    (hr : r (o+61) = false) (h₂ : r (o+62) = true) (h₃ : r (o+63) = true)
    (h₄ : r (o+64) = true) : ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a+(if b then 11 else 2)*d < 135 ∧
    ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b := by
  let u := fun i => r (o+i)
  suffices hm : Mono u by
    obtain ⟨b,a,d,hd,he,hc⟩ := hm
    refine ⟨b,o+a,d,hd,by omega,?_⟩
    intro t ht
    simpa only [u,Nat.add_assoc] using hc t ht
  by_contra hn
  have tr := triple_free hn
  apply complete (Red u) (fun _ hx => by have := hx.1; omega) tr (hit_all hn)
  · exact mark_good tr (show Red u 61 from ⟨by decide, hr⟩) (by decide)
  · intro x hx
    have mask : ∀ i : Fin 131, i.val ≠ 62 → i.val ≠ 63 → i.val ≠ 64 →
        (0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081 : Nat).testBit (7*i.val) = true := by decide +kernel
    exact mask ⟨x,hx.1⟩ (by rintro rfl; simp [u,hx.2] at *)
      (by rintro rfl; simp [u,hx.2] at *) (by rintro rfl; simp [u,hx.2] at *)

private def Mono135 (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a+(if b then 11 else 2)*d < 135 ∧ ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b

private lemma of_not_false {b : Bool} (h : b = false → False) : b = true := by
  cases b <;> simp_all

private lemma leftBand {r : ℕ → Bool} (hn : ¬ Mono135 r)
    (h66 : r 66 = true) (h67 : r 67 = true) (h68 : r 68 = true) :
    ∀ x, 61 ≤ x → x ≤ 68 → r x = true := by
  have h65 : r 65 = true := of_not_false fun hf => hn (gap (o:=4) (by decide) hf h66 h67 h68)
  have h64 : r 64 = true := of_not_false fun hf => hn (gap (o:=3) (by decide) hf h65 h66 h67)
  have h63 : r 63 = true := of_not_false fun hf => hn (gap (o:=2) (by decide) hf h64 h65 h66)
  have h62 : r 62 = true := of_not_false fun hf => hn (gap (o:=1) (by decide) hf h63 h64 h65)
  have h61 : r 61 = true := of_not_false fun hf => hn (gap (o:=0) (by decide) hf h62 h63 h64)
  intro x hx hy
  interval_cases x <;> assumption

private theorem mirror_ap (r : ℕ → Bool)
    (h : ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 11 else 2) * d < 135 ∧
      ∀ t ≤ (if b then 11 else 2), (fun i => r (134 - i)) (a + t * d) = b) :
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 11 else 2) * d < 135 ∧
      ∀ t ≤ (if b then 11 else 2), r (a + t * d) = b := by
  obtain ⟨b, a, d, hd, he, hm⟩ := h
  generalize hL : (if b then 11 else 2) = L at he hm
  refine ⟨b, 134 - (a + L*d), d, hd, ?_, ?_⟩
  · rw [hL]; omega
  · rw [hL]
    intro t ht
    have hh := hm (L - t) (by omega)
    have hmul := Nat.mul_le_mul_right d ht
    simp only at hh
    rw [Nat.sub_mul] at hh
    simpa only [show 134 - (a + (L*d - t*d)) = 134 - (a + L*d) + t*d by omega] using hh


theorem center {r : ℕ → Bool} (h66 : r 66 = true) (h67 : r 67 = true)
    (h68 : r 68 = true) : ∃ (b : Bool) (a d : ℕ), 0 < d ∧
    a+(if b then 11 else 2)*d < 135 ∧ ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b := by
  change Mono135 r
  by_contra hn
  have hl := leftBand hn h66 h67 h68
  have hr := leftBand (r:=fun i => r (134-i)) (fun hm => hn (mirror_ap r hm)) h68 h67 h66
  apply hn
  refine ⟨true,61,1,by decide,by decide,?_⟩
  intro t ht
  change t ≤ 11 at ht
  by_cases h : 61+t ≤ 68
  · simpa using hl (61+t) (by omega) h
  · simpa [show 134-(134-(61+t))=61+t by omega] using hr (134-(61+t)) (by omega) (by omega)

end OMA.Window131

namespace OMA.W312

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
  ⟨1 <<< (7*(133-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 931) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 133) : Good R (mark q) := by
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
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 133) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000400000000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000200000000000000000010000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000000000000000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000000000000000000000000000000000000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000400000000000004000000000000040000000000000400000000000004000000000000040000000000000400000000000004000000000000040000000000000400000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000400000000000200000000000100000000000080000000000040000000000020000000000010000000000008000000000004000000000002000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000400000000010000000000400000000010000000000400000000010000000000400000000010000000000400000000010000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000400000040000004000000400000040000004000000400000040000004000000400000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000400002000010000080000400002000010000080000400002000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400100040010004001000400100040010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (938 * (d-1))) % (1 <<< 938)

private def pattern (i : Nat) : Nat :=
  let d := i%12+1
  (base d) <<< (7*((i/12)%(134-11*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
  ((0x8045370a16004c5978653c4b4e11571e193d752a0301351036132f60661c006d7d686c02643a0579225269500e84045f18855a62737e5c252c2b836b0f4d44326e420c2d76317251002977000854263e70716a17392e1d15405d1a493f530b240d67344a7f1f47272338284361211b74587b557a46486f30825e63125609068120331407415b4f7c003b : Nat) >>> (8*((x ^^^ (x-1))%139))) % 256

private def slotIndex (x : Nat) : Nat :=
  ((0x87868000001380af3920006aac40000b8000004200000005a800000000000001d440439000000000001bf00000005800000000e780030a002ca23a00018c060fd000000003ac000f0e59334248001be0390822bc0018244520658275458001810000000000010b0000003b000918235998000007388c00000000157800000c945d8000000000014b3c255c000a5000000000800000009e0a9000000003e600075d7680007800138b032ec0008880982d112048000001e0000000000025e8004ec00000000000000000891ba3d5e08d9000f34000f263688c000000002217b000810000ff8000000f800000000000583da000000000620003cc0000000000000000000000000004fe0017010e48a35400000000000000000000010a00000000000134000995030f651c0009013a2f69f0003fe000000000000007b563897000000000a2993264000000008d40000033a0000000000000109438000000000009340000000d0000000000014836c00117000000002b8000000000000004b8000b455a3950e800000ac4b009f0000004c25a000619c2000336d2c3439f000edc73800000000b680000000126000000ed000000618001d511d000000001c96d8d2a0a5b8558000000000000020b8001907b008835000c000010d3800000000061a21cc70000000018c0080b458c9d990000c9036800000ed4000384e45a0000003fa4014a8000a49a4811bd000001269e40000022f0003b6a98000004cc000ca0000000000000000010c0021754a010221fc00000003833000040a98000000021d0000000004f000000000001b2000000004c80000009c80027a00000000000ff0000000000006c0158d2000348003ac204001e000099e230650000000d000000000828004820000007e236d90000c000024117000726698001a5000000001586c40516a8005046d08780f000001ca0000006f0004d40d80014d0003ca8a8002800000010f891000000b092d0000000000000000000000000001f9000000e753f000000f64002bc00014135000000000ba8000001fc001f955c67c00000750fc091a965d200000000a0a001210005764bc0000023200000422000d85b78000fa00105800001470001510000014b89a42c9cc0045d000000000000360002c2b900000246ba9350001db1ef0002c40042f22c1980021100000000000340a340006e00000000000b587500002204a37000000000000000003227c40000032400000082302000000000f80000000015816cba0c60000000024f0d48220580e5162e116800000000002d3000bde161b100005803000000f3c004820a25e40018f000a8800000398d2514450000000e12595e80000002e0000000031c000000623fd001149098000000e800000000704000f179c0025e28a00000000534000000928000005bd80800000f08a80000000000000033c000678000000009601200000045000001298002400008d8000557204e0000000000009f800000664f1d2803e0000000010c3f8000000000000007000019c0025c1c8c15bc8a30000000000067ab18000004c80000024400000030ac9000bd529000000b4800415000334541f00002e8000310007b8000400008811cb603941c574000352000000000011d0002292b8001408001d80000002b88a000000002a851d2f3ff0007ec001e60003e0000ff0000002c9456200d0a30002f80009380006000023060b400018200000007800498000000bd0000e60017c8000014a40003d000c9c000051f200103adc5d860000156042000000003b09d00000000000000000000d0000000000001ce0006620014c0c200000000000000001ac00036b1a0250e800000055152000000001550000017c00000000025800740158000000011d91c000000b44000006780000000070e670000e0000000699b700000000000000000000000005e0c38000013b1b80000000000000048ca30004e134e00000099116610a64230000000015d000001048001a20014c80014004c00000234348840008ea000000006aa000608005480016254064c4c000000206000a200018e0000011c0000007300004eac121800000000000003302b40000054000000000000000c6570000000ff1cb0003d0d8000000000003e5001560000005d423217169442000000fc0002f4005040000000000011cfc5aa149000001443db0005a8000003b206400170000000000006ae0001933f00064d758004d00002400024c000861fa000000000000000fcf90004a2000000000034d4428004681500016419c81000000000000002dd0009600031a000002768b76329c03d8840000000046a00000000000af92c40018800000000000000098003d8000ca000000000000c1abd000001870001be000ea80009c00000000872cc16f042000000000000000dc0000031a0000000005400000000000e7866000438000000da0de0000013e0e82580000040a001f98d41e00d8000001bc001508000000003d00018a000000001c200064b3e0ea000000ae8b80000036e000c7400000000e200000000000000000001444d9800126000000020c8b4000000000de8000000000000000000000000294000000b10000000012e8003900001416c000000002c83867cdbc092000001b68000001e40000012a0009402900114400000001591e60000000020548e00000000000048000e6a100308ac2b800756001f200a574000001f86220013eaa32280000004c000000001a42ee0708238600000000121000124004d50004c800020000000001319f2114000001ee000000eb000000000003340000000058b530001e700000000000000000001332dc5016fbe700000016800000000000170002d8880ab00000000000000001ab10a000521bda1585a002108001d24880039109e0028e80000000000000948b500005d6c66d84e34c46e000000002122740002c006000001da3573e00001d70a001878000000002f0001da250000b92d657c0000000096e880003c400050ca5000000002e1000a240000018613400348000f000000000093800000000940a5000000cc88a800900ca45e000414000df00000000000000 : Nat) >>> (11*((x ^^^ (x-1))%1619))) % 2048

private def slots : Nat := 0x20400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102040810204081020408102040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081000000000000000000000000000000000000000081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000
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
  bif !(Nat.beq z 0) then slotIndex z else 1608

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

-- When several choices survive, prefer successively wider central bands.
private def choose (s : State) (slot rest : Nat) : Nat :=
  let a := bif Nat.ble slot 1607 then rest else Nat.xor s.1.2 s.2
  let x := Nat.land a 0x408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let y := Nat.land a 0x10204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000
  let z := Nat.land a 0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000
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

private def initial : State := ((mark 66, 0x81020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081), 1 <<< 462)

private theorem fork {s : State} (p : Nat)
    (a : Closed (leftStep s p)) (b : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact a R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact b R bound hn hit hs (erase_safe ha hp)

-- Each terminal lemma runs the search on one part of the tree. This
-- bounds the memory used by an individual call to the kernel.

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  fork 50
    (fork 51
      (fork 53
        (visit_sound 56 _ (by decide +kernel))
        (fork 54
          (visit_sound 56 _ (by decide +kernel))
          (fork 55
            (visit_sound 56 _ (by decide +kernel))
            (visit_sound 56 _ (by decide +kernel)))))
      (fork 52
        (fork 53
          (visit_sound 56 _ (by decide +kernel))
          (fork 55
            (visit_sound 56 _ (by decide +kernel))
            (fork 56
              (visit_sound 56 _ (by decide +kernel))
              (fork 57
                (visit_sound 56 _ (by decide +kernel))
                (visit_sound 56 _ (by decide +kernel))))))
        (fork 53
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (visit_sound 56 _ (by decide +kernel)))
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (fork 55
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 59
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 61
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel))))))
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 59
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 61
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel))))
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 61
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel))))))))))))
    (fork 51
      (fork 52
        (fork 54
          (visit_sound 56 _ (by decide +kernel))
          (fork 55
            (visit_sound 56 _ (by decide +kernel))
            (fork 56
              (visit_sound 56 _ (by decide +kernel))
              (visit_sound 56 _ (by decide +kernel)))))
        (fork 53
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (fork 56
              (visit_sound 56 _ (by decide +kernel))
              (visit_sound 56 _ (by decide +kernel))))
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (fork 55
              (visit_sound 56 _ (by decide +kernel))
              (fork 56
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (visit_sound 56 _ (by decide +kernel)))
                (fork 57
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (visit_sound 56 _ (by decide +kernel)))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 59
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 60
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 61
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel))))))))))))
      (fork 52
        (fork 53
          (fork 55
            (visit_sound 56 _ (by decide +kernel))
            (fork 56
              (visit_sound 56 _ (by decide +kernel))
              (fork 57
                (visit_sound 56 _ (by decide +kernel))
                (fork 58
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 60
                    (visit_sound 56 _ (by decide +kernel))
                    (visit_sound 56 _ (by decide +kernel)))))))
          (fork 54
            (visit_sound 56 _ (by decide +kernel))
            (fork 55
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (visit_sound 56 _ (by decide +kernel))))
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 60
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 61
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 62
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel)))))))))))
        (fork 53
          (fork 54
            (fork 56
              (visit_sound 56 _ (by decide +kernel))
              (fork 57
                (visit_sound 56 _ (by decide +kernel))
                (fork 58
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 59
                    (visit_sound 56 _ (by decide +kernel))
                    (visit_sound 56 _ (by decide +kernel))))))
            (fork 55
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 58
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 46
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 48
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel))))))
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (fork 59
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel)))
                    (fork 59
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 60
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 61
                          (visit_sound 56 _ (by decide +kernel))
                          (fork 62
                            (visit_sound 56 _ (by decide +kernel))
                            (fork 63
                              (visit_sound 56 _ (by decide +kernel))
                              (visit_sound 56 _ (by decide +kernel))))))))))))
          (fork 54
            (fork 55
              (fork 57
                (visit_sound 56 _ (by decide +kernel))
                (visit_sound 56 _ (by decide +kernel)))
              (fork 56
                (visit_sound 56 _ (by decide +kernel))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 59
                      (visit_sound 56 _ (by decide +kernel))
                      (fork 61
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 63
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel)))))))))
            (fork 55
              (fork 56
                (fork 45
                  (visit_sound 56 _ (by decide +kernel))
                  (visit_sound 56 _ (by decide +kernel)))
                (fork 57
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 58
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 59
                      (fork 60
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel)))
                      (fork 60
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 46
                          (visit_sound 56 _ (by decide +kernel))
                          (fork 48
                            (visit_sound 56 _ (by decide +kernel))
                            (visit_sound 56 _ (by decide +kernel)))))))))
              (fork 56
                (fork 44
                  (visit_sound 56 _ (by decide +kernel))
                  (fork 45
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 47
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel)))))
                (fork 45
                  (fork 57
                    (visit_sound 56 _ (by decide +kernel))
                    (fork 46
                      (visit_sound 56 _ (by decide +kernel))
                      (visit_sound 56 _ (by decide +kernel))))
                  (fork 46
                    (fork 57
                      (fork 58
                        (visit_sound 56 _ (by decide +kernel))
                        (fork 59
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel))))
                      (fork 58
                        (visit_sound 56 _ (by decide +kernel))
                        (visit_sound 56 _ (by decide +kernel))))
                    (fork 47
                      (fork 57
                        (fork 58
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel)))
                        (fork 58
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel))))
                      (fork 48
                        (fork 58
                          (visit_sound 56 _ (by decide +kernel))
                          (visit_sound 56 _ (by decide +kernel)))
                        (fork 49
                          (fork 57
                            (visit_sound 56 _ (by decide +kernel))
                            (fork 58
                              (visit_sound 56 _ (by decide +kernel))
                              (visit_sound 56 _ (by decide +kernel))))
                          (visit_sound 56 _ (by decide +kernel)))))))))))))

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 11 else 2)*d < 134 ∧
  ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 134 ∧ r x = false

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

private lemma base_bit : ∀ d : Fin 13, 0 < d.val → ∀ t : Fin 12,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {r : Nat → Bool} {a d : Nat} (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+11*d < 134) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r t := by
  by_contra! bad
  apply hn
  refine ⟨true, a, d, hd, hb, ?_⟩
  intro t ht
  change t ≤ 11 at ht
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
  have hd := Nat.mod_lt i (show 0 < 12 by omega)
  have ha := Nat.mod_lt (i/12) (show 0 < 134-11*(i%12+1) by omega)
  apply hit_at hn <;> omega


private theorem asymmetric (r : Nat → Bool) (ha : r 66 = false) (hb : r 67 = true) : Mono r := by
  by_contra hn
  have tr := triple_free hn
  apply complete (Red r) (fun _ hx => by have := hx.1; omega) tr (hit_all hn)
  · exact mark_good tr (show Red r 66 from ⟨by decide, ha⟩) (by decide)
  · intro x hx
    have he : x ≠ 67 := by rintro rfl; have := hx.2; simp_all
    have mask : ∀ i : Fin 134, i.val ≠ 67 → (0x81020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081 : Nat).testBit (7*i.val) = true := by decide +kernel
    exact mask ⟨x,hx.1⟩ he
private theorem mirror_ap (r : ℕ → Bool)
    (h : ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 11 else 2) * d < 134 ∧
      ∀ t ≤ (if b then 11 else 2), (fun i => r (133 - i)) (a + t * d) = b) :
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 11 else 2) * d < 134 ∧
      ∀ t ≤ (if b then 11 else 2), r (a + t * d) = b := by
  obtain ⟨b, a, d, hd, he, hm⟩ := h
  generalize hL : (if b then 11 else 2) = L at he hm
  refine ⟨b, 133 - (a + L*d), d, hd, ?_, ?_⟩
  · rw [hL]; omega
  · rw [hL]
    intro t ht
    have hh := hm (L - t) (by omega)
    have hmul := Nat.mul_le_mul_right d ht
    simp only at hh
    rw [Nat.sub_mul] at hh
    simpa only [show 133 - (a + (L*d - t*d)) = 133 - (a + L*d) + t*d by omega] using hh


private theorem same_middle (r : Nat → Bool) (hn : ¬ Mono r) : r 66 = r 67 := by
  cases ha : r 66 <;> cases hb : r 67
  · rfl
  · exact (hn (asymmetric r ha hb)).elim
  · exact (hn (mirror_ap r (asymmetric (fun i => r (133-i)) hb ha))).elim
  · rfl

private def Mono135 (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a+(if b then 11 else 2)*d < 135 ∧ ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b

private lemma shift {r : Nat → Bool} {o : Nat} (ho : o ≤ 1)
    (hm : Mono (fun i => r (o+i))) : Mono135 r := by
  obtain ⟨b,a,d,hd,he,hc⟩ := hm
  refine ⟨b,o+a,d,hd,by omega,?_⟩
  intro t ht
  simpa only [Nat.add_assoc] using hc t ht

private theorem some_progression (r : Nat → Bool) : Mono135 r := by
  by_contra hn
  have eq0 : r 66 = r 67 := same_middle r (fun h => hn (shift (o:=0) (by decide)
    (by simpa using h)))
  have eq1 : r 67 = r 68 := same_middle (fun i => r (1+i))
    (fun h => hn (shift (o:=1) (by decide) h))
  cases h : r 67 with
  | false =>
    apply hn
    refine ⟨false,66,1,by decide,by decide,?_⟩
    intro t ht
    change t ≤ 2 at ht
    interval_cases t <;> first | exact eq0.trans h | exact h | exact eq1.symm.trans h
  | true => exact hn (OMA.Window131.center (eq0.trans h) h (eq1.symm.trans h))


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

private theorem lower_witness : 134 ∉ mixedMonoAPGuaranteeSet 3 12 := by
  let q (i : ℕ) : Fin 2 := if (0x100802450128800c0045202890040200 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 134, 0 < d.val → a.val + 2*d.val < 134 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 134, 0 < d.val → a.val + 11*d.val < 134 →
      ¬ ∀ i : Fin 12, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 12) q 1 hb
    exact blue a d hd hbound hc

/-- A colouring with a monochromatic progression in the sense of the hypotheses. -/
theorem exact_value : type_of% @Green14.W_3_12 := by
  have upper : 135 ∈ mixedMonoAPGuaranteeSet 3 12 := by
    intro c
    let r (i : ℕ) : Bool := if hi : i < 135 then decide (c ⟨i+1, by constructor <;> omega⟩ = 1) else false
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
        have := Nat.mul_le_mul_right d (show i.val ≤ 11 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [if_true]; omega)
        simpa [r, hi] using hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 12 134 ⟨135,upper⟩ lower_witness)

end OMA.W312

theorem OMA.solution : type_of% @Green14.W_3_12 := by
  exact OMA.W312.exact_value
