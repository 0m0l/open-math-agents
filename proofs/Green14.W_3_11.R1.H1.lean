import OMAReductions.R_Green14_W_3_11_R1

/-
Alexander Richard Towell (@queelius) with Shannon (Codex, GPT-6).
A shorter proof of Halldon's case H1 in #1046. Earlier proofs by
MrSeizy (#1879) and Vincent T. Mossman (#1419 and #1192), Apache-2.0.
This adapts MrSeizy's 113-position window and the mask arguments from
our revision of PanPapag's 12-term proof (#3245, #325195).

Translate the two possible centers to the same position 55 in a window
of length 113. The shared gap has 0 blue positions. A packed
convolution suggests an eleven-term progression with few red options.
The actual intersection certifies every forced move or contradiction.
The recursion checks both colors at any other split, with no stored trace.
-/

namespace OMA.Gap1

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
  ⟨1 <<< (7*(112-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 784) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 112) : Good R (mark q) := by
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
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 112) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x10000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000000000000000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (791 * (d-1))) % (1 <<< 791)

private def pattern (i : Nat) : Nat :=
  let d := i%11+1
  (base d) <<< (7*((i/11)%(113-10*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
  ((0x33414c72d017803435dd7ab1735523c3d6400493ee673150011808abd72260787c62db40598092e0000509290e31903c53d580754a6207c2a509960308b2201fec1c862009b23553aad1d9bca00c37595c2d0be031efe011b6467a400d018043da2a8106276ec153ab40277002119bb9c025 : Nat) >>> (7*((x ^^^ (x-1))%131))) % 128

private def slotIndex (x : Nat) : Nat :=
  ((0x13365000000000000002448009f4aa9a0000004ec0001e0351aef78550000006740024800084870800000c140037b440000bd00002a000003e9000000000000000002a0000000000000300000052c20000000001c800000026958000000660171905ac0000000000000000000428ed33a25800000043000b00001797928d0000004360000000065e4609000044e000000d10000010e2ce00000120000000000001f0000b8400000000000000003b80c400000000234279616a029c000000ac0000000027028000000044001302ef07c5088b10200052c140ff0000fc3b10f3b2000000612c4454000b536200000000000000000000000008c8001a8000000004d64b4c2150000820000002b2000000003d315c000550b29f89f95c13400000123136018ea0000009dc001511180000007d00000000037648c64000395b2530000002764956b000000000000000008f0cc0000000000000016ebb0f7800518dc08214f1e4b04dd8000000000a0001922580000031e000000041a600139800000a2cbdb0400e00000000000f7c2915a08c7d00000000079400000000000e237d0001dd2504b17d10400000142200003675f40d1ea1dd620000bc0001da0000010e000198000000000012a0970001280012b000fd05c000000add080001c8c8c000001de001f50000008c460000000000000000903d4000091240006a9f34a432c000001e800000000000000001d34c2000000b30006b8e38000002fc4e96089816c000002b6000000002ec000000000006cd4c0743b6001b88000007a0120fd5f1188c7000000d14000000fc000000000001b903940000000388000000009725e0920011f9fc0006c80000045400006000206000001360000000000077c2046c80000000171000000000000000008a00000065c0342e8000886c0de0dd0005c4000cd0008f47baf90d28cc0002f64a0000000000000000124604000000000000000000000000074027112000000000008140000000070c00000000b0c000005dc0000f23e0001f0000001cec6c002cc18e000000083244dd401a8000630002a225e00000000372000003460000005311e29a0000000070c000003915140000000000000000000000a59a20000004687523246c0000000000006c000f9000000df023000000b28005c8000000004960000712a428904d30000e600135108000000c80003fa000d380000000000000344000e48ad5ae00000000000000700c60000006111f4260002d2ae00074540a5600065c000000f6001e98000000015c1c611418000143000000000004ea001a880061a000de9453a47c40000033400008ad824224000000456000848000003cc00141000598003ff0006181288800079000000000000003870000a80000000000151800000a7c2880a2ae000001870010280021e40c0009102900000042b03304000001cf000000670df00000000058000000170001a4000be00000038cff0001580017b800000000b6000000254000003700000003a000000b780000060c0000035e190dd0ab82a001ae253226b34000000000000008f000ecc000000000000000021ac39131a5000000350000000c800000000000ce0c3000c3c0000000000000000228000003bd000854e703b5da2f03f9a41f4000ff8000001d4000000000000000013c0009a249000ce40d00000000080b880580000000000000000163000000000e90007c800021000aad2e800116140fd000000115ad8000001ac23819000ab400330000014000000000019d800000a243780000013800000000000000000000000000000000800294000000000000006340000030a0007b39c000250000002aa0005d80000004800000000000000dc0000000000054200000436000000f33a8000000000000000000000000064458065000000390000000600019973a001d380000091d8d0002ee001c900010c270000b40000006c2a00000006b01d000d98003c82c8000592aa000000201350004e8420000004e45e9de0003e000000000528e28004520018c21d000000588000000011a8001940012f87a01e000000002ac0000001c0000000b295000000000003a000038000000000000000001b0318000000000000069e30400000002000000007ea0000016e28c000000ee0000c215800000000000870bc1a00000000014c0008256c68c0000000079c0000000042cb828d026000000000f2000000006e40014b8000000000005c0005387121f4fe000000000009a55aa6c5580000801f41459c5b02d422b2c000ec33645c94867000d6800144150000510001bc2a541000066000002e30406b4000004e800000000000604002c2000000860420005b4000001fc17c7580b0000e000000000001be3b2000000000002600f4002093f624c00000 : Nat) >>> (11*((x ^^^ (x-1))%1259))) % 2048

private def slots : Nat := 0x40810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000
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
  bif !(Nat.beq z 0) then slotIndex z else 1243

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

-- Prefer an unset point in the second half when no short list is known.
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < 1243 then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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

private def available : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((mark 55, available), 1 <<< (7*55))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 52 initial (by decide +kernel)

private def Mono (r : Fin 114 → Bool) := ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
  a.val + (if b then 2 else 10) * d.val < 114 ∧
  ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
    r (Fin.ofNat 114 (a.val+t.val*d.val)) = b

private def Red (r : Fin 114 → Bool) (o x : Nat) :=
  x < 113 ∧ r (Fin.ofNat 114 (o+x)) = true

private lemma triple_free {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hn : ¬ Mono r) : NoTriple (Red r o) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨hb,hc⟩ := h₂
  apply hn
  refine ⟨true, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+2*d<114; omega, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he, Nat.add_assoc] using h₁.2
  · simpa [he, Nat.add_assoc] using hc

private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {r : Fin 114 → Bool} {o a d : Nat} (ho : o ≤ 1) (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+10*d < 113) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r o t := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+10*d<114; omega, ?_⟩
  intro t _
  have ht := Nat.mul_le_mul_right d (show t.val ≤ 10 by omega)
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t.val*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using base_bit ⟨d,by omega⟩ hd t
  apply Bool.eq_false_iff.mpr
  intro hred
  exact bad _ hm ⟨by omega, by simpa [Nat.add_assoc] using hred⟩

private lemma hit_all {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1) (hn : ¬ Mono r) :
    Hits (Red r o) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 113-10*(i%11+1) by omega)
  apply hit_at ho hn <;> omega

private lemma from_center {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hr : r (Fin.ofNat 114 (o+55)) = true)
    (gap : ∀ x : Nat, 55 < x → x ≤ 55 → r (Fin.ofNat 114 (o+x)) = false) : Mono r := by
  by_contra hn
  have hred : Red r o 55 := ⟨by decide, hr⟩
  have hb : ∀ x, Red r o x → x ≤ 112 := fun _ hx => Nat.le_of_lt_succ hx.1
  refine complete (Red r o) hb (triple_free ho hn) (hit_all ho hn) ?_ ?_
  · exact mark_good (triple_free ho hn) hred (by decide)
  · intro x hx
    have h : ∀ i : Fin 113, (i.val ≤ 55 ∨ 55 < i.val) →
        available.testBit (7*i.val) = true := by decide +kernel
    refine h ⟨x,hx.1⟩ ?_
    change x ≤ 55 ∨ 55 < x
    by_contra! inside
    have hfalse := gap x inside.1 inside.2
    exact Bool.noConfusion (hfalse.symm.trans hx.2)

end OMA.Gap1

-- Credit: @MrSeizy
theorem OMA.solution : OMA.R_Green14_W_3_11_R1.H1 := by
  intro r j hl hu hr gap
  let o := 1 - j.val
  apply OMA.Gap1.from_center (r:=r) (o:=o) (by unfold o; omega)
  · rw [show o+55 = 56-j.val by unfold o; omega]
    exact hr
  · intro x h₁ h₂
    have bound : o+x < 114 := by unfold o; omega
    have he : (Fin.ofNat 114 (o+x)).val = o+x := Nat.mod_eq_of_lt bound
    exact gap (Fin.ofNat 114 (o+x)) (by rw [he]; unfold o; omega)
      (by rw [he]; unfold o; omega)
