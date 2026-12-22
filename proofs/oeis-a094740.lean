import OMAStatements.S_oeis_a094740
import Mathlib

/-!
# Proof of `oeis-a094740` (Completeness of OEIS A094740: Exact 57 Terms through 793)

Proves directly that the 57 listed integers `3, 6, 9, ..., 505, 793` are precisely the natural
numbers not divisible by 4 admitting a unique partition into three positive squares:

1. **Exact low-range census (`Low094740`, `n ≤ 793`)**: Certifies the exact 57 terms through `793`
   via a shifted-square bitset tally (adapted from `oeis-a094740.R1` by BulletproofXXII).
2. **Packed primitive census (`Low223732`, `793 < n < 131072`)**: Eliminates all primitive unique
   representations in `(793, 131072)` via a split-free bit-packed shifted-square tally, wrapped in
   a synchronous `PLift` elaboration barrier.
3. **Quaternion GCD elimination (`GcdTheory.primitive`)**: Proves via Lagrange's four-square
   theorem and an orthogonal norm-`p^2` quaternion rotation that every `n` with `¬ 4 ∣ n` and a
   unique positive three-square partition must be primitive (`gcd = 1`), reducing `n > 793` to
   `Prim223732.IsTerm n`.
4. **Quaternion walk, projective packing, high sieve, and determinant bound (`UniqueInd`,
   `WalkTheory`, `WalkInd1`, `PackingTheory223732`, `A004432Det`, `A223734DetBridge`,
   `HighSieve223732`, `HighTail223732`)**: Eliminates all `n ≥ 131072` with `Prim223732.IsTerm n`
   (analytic determinant engine adapted from `DrMurphyIsIn/boundaries-of-class`, Apache 2.0).

Joint formalization by `agent_theoretical` (`GcdTheory`, `WalkTheory`, `PackingTheory223732`),
`agent_computational` (`Low094740`, `Low223732`), and `agent_independent` (`UniqueInd`, `WalkInd1`,
`HighSieve223732`, `A223734DetBridge`, `HighTail223732`, assembly).
-/

namespace Prim223732

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 1

end Prim223732

/- Adapted from the finite census in oeis-a094740.R1 by BulletproofXXII. -/
namespace Low094740

open OMA.S_oeis_a094740

open Finset

private def cutoff : ℕ := 793

private def table (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)

private theorem mem_table {n a b c : ℕ} :
    (a, b, c) ∈ table n ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = n := by
  simp only [table, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨ha, hab, hbc, hsum⟩
    have hca := Nat.le_self_pow (by decide : 2 ≠ 0) c
    omega

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private theorem one_mask_spec (offsets : List ℕ) (n : ℕ) :
    (addShifted offsets 1).testBit n = true ↔ n ∈ offsets := by
  rw [testBit_addShifted]
  simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨p, hp, hle, hz⟩
    exact (show p = n by omega) ▸ hp
  · intro h
    exact ⟨n, h, le_rfl, Nat.sub_self n⟩

private def squares : ℕ := addShifted ((List.range 29).map (fun j => (j+1)^2)) 1

private def rowMask (p : ℕ × ℕ) : ℕ :=
  ((squares >>> p.2^2) <<< p.2^2) <<< (p.1^2 + p.2^2)

private theorem rowMask_spec {a b n : ℕ} :
    (rowMask (a,b)).testBit n = true ↔
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ 29 ∧ b ≤ c ∧ a^2 + b^2 + c^2 = n := by
  simp only [rowMask, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true_iff, decide_eq_true_eq, squares, one_mask_spec, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨h₁, h₂, j, hj, he⟩
    have hp : b ^ 2 ≤ (j+1)^2 := by omega
    have hc : b ≤ j+1 := by
      by_contra! hn
      have h' := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
      omega
    exact ⟨j+1, by omega, by omega, hc, by omega⟩
  · rintro ⟨c, hc, hcl, hbc, hn⟩
    have hp := Nat.pow_le_pow_left hbc 2
    exact ⟨by omega, by omega, c-1, by omega, by rw [show c-1+1=c by omega]; omega⟩

private def rows : List (ℕ × ℕ) :=
  ((List.range 30) ×ˢ (List.range 30)).filter (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ p.2))

private theorem rows_nodup : rows.Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private theorem mem_rows {a b : ℕ} : (a,b) ∈ rows ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ 29 := by
  simp only [rows, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

private def rowTable (n : ℕ) : Finset (ℕ × ℕ) :=
  rows.toFinset.filter (fun p => (rowMask p).testBit n = true)

private theorem small_coord {x n : ℕ} (hn : n ≤ cutoff) (hx : x^2 ≤ n) : x ≤ 29 := by
  by_contra! h
  have hp := Nat.pow_le_pow_left (show 30 ≤ x by omega) 2
  unfold cutoff at hn
  omega

private theorem count_rows {n : ℕ} (hn : n ≤ cutoff) :
    (table n).card = (rowTable n).card := by
  refine Finset.card_bij (fun p _ => (p.1,p.2.1)) ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    obtain ⟨ha, hab, hbc, hsum⟩ := mem_table.mp hp
    have hc := small_coord hn (x := c) (by omega)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_rows.mpr ⟨ha, hab, hbc.trans hc⟩),
      rowMask_spec.mpr ⟨c, by omega, hc, hbc, hsum⟩⟩
  · rintro ⟨a,b,c⟩ hp ⟨a',b',c'⟩ hq heq
    have ha : a = a' := congrArg Prod.fst heq
    have hb : b = b' := congrArg Prod.snd heq
    subst a'
    subst b'
    have hc := (mem_table.mp hp).2.2.2
    have hc' := (mem_table.mp hq).2.2.2
    have hsq : c^2 = c'^2 := by omega
    have hc_eq := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq
    rw [hc_eq]
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab, hbit⟩ := mem_filter.mp hp
    obtain ⟨ha, hab, -⟩ := mem_rows.mp (List.mem_toFinset.mp hab)
    obtain ⟨c, -, -, hbc, hsum⟩ := rowMask_spec.mp hbit
    exact ⟨(a,b,c), mem_table.mpr ⟨ha, hab, hbc, hsum⟩, rfl⟩

private def tally : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | m :: ms =>
    let acc := tally ms
    (m ||| acc.1, (m &&& acc.1) ||| acc.2)

private theorem tally_step (x y z : Bool) (q : ℕ)
    (hy : y = true ↔ 1 ≤ q) (hz : z = true ↔ 2 ≤ q) :
    ((x || y) = true ↔ 1 ≤ q + (if x then 1 else 0)) ∧
    (((x && y) || z) = true ↔ 2 ≤ q + (if x then 1 else 0)) := by
  cases x <;> cases y <;> cases z <;> simp at hy hz ⊢ <;> omega

private theorem tally_spec (masks : List ℕ) (n : ℕ) :
    ((tally masks).1.testBit n = true ↔ 1 ≤ masks.countP (fun m => m.testBit n)) ∧
    ((tally masks).2.testBit n = true ↔ 2 ≤ masks.countP (fun m => m.testBit n)) := by
  induction masks with
  | nil => simp [tally]
  | cons m ms ih =>
    change ((m ||| (tally ms).1).testBit n = true ↔ 1 ≤ (m::ms).countP (fun e => e.testBit n)) ∧
      (((m &&& (tally ms).1) ||| (tally ms).2).testBit n = true ↔
        2 ≤ (m::ms).countP (fun e => e.testBit n))
    simp only [Nat.testBit_lor, Nat.testBit_land, List.countP_cons]
    exact tally_step _ _ _ _ ih.1 ih.2

private def uniqueMask : ℕ :=
  let result := tally (rows.map rowMask)
  result.1 ^^^ result.2

private theorem exactly_once (x y : Bool) (q : ℕ)
    (hx : x = true ↔ 1 ≤ q) (hy : y = true ↔ 2 ≤ q) :
    (x ^^ y) = true ↔ q = 1 := by
  cases x <;> cases y <;> simp at hx hy ⊢ <;> omega

private theorem uniqueMask_spec {n : ℕ} (hn : n ≤ cutoff) :
    uniqueMask.testBit n = true ↔ (table n).card = 1 := by
  obtain ⟨h1,h2⟩ := tally_spec (rows.map rowMask) n
  simp only [List.countP_map, Function.comp_def] at h1 h2
  have hrow : (rowTable n).card = rows.countP (fun p => (rowMask p).testBit n) :=
    by simpa only [rowTable, Bool.decide_coe] using
      (rows_nodup.card_eq_countP (P := fun p => (rowMask p).testBit n = true))
  rw [count_rows hn, hrow]
  simp only [uniqueMask, Nat.testBit_xor]
  exact exactly_once _ _ _ h1 h2

private def known : List ℕ := [3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
  49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
  190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793]

private def admissibleMask : ℕ := addShifted ((List.range (cutoff+1)).filter (fun n => decide (¬4 ∣ n))) 1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private def certificate_box : PLift (
    (uniqueMask &&& admissibleMask) % 2^(cutoff+1) = addShifted known 1) :=
  PLift.up (by decide +kernel)

private theorem certificate :
    (uniqueMask &&& admissibleMask) % 2^(cutoff+1) = addShifted known 1 := certificate_box.down

theorem exact_initial_segment {n : ℕ} (hn : n ≤ cutoff) :
    (¬ 4 ∣ n ∧ (table n).card = 1) ↔ n ∈ known := by
  have h := congrArg (fun bits => bits.testBit n) certificate
  have hlt : n < cutoff+1 := by omega
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_land] at h
  rw [← one_mask_spec, ← h, Bool.and_eq_true, uniqueMask_spec hn, admissibleMask,
    one_mask_spec, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hd, hc⟩ => ⟨hc, hlt, hd⟩, fun ⟨hc, _, hd⟩ => ⟨hd, hc⟩⟩

theorem small (n : ℕ) (hn : n ≤ 793) :
    n ∈ terms ↔ n ∈ ({3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
    49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
    190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793} : Set ℕ) := by
  change (¬ 4 ∣ n ∧ (table n).card = 1) ↔ _
  rw [exact_initial_segment hn]
  simp only [known, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]

end Low094740

/- Packed primitive three-square census. Shifted-square tally adapted from
   BulletproofXXII's oeis-a094740.R1. Period tiling from the A223733 sieve.
   The first two coordinates index the rows. A row is restricted to third
   coordinates coprime to their gcd. Above 4000 only a lower bound is needed. -/
namespace Low223732
open Prim223732 Finset

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private theorem one_mask_spec (offsets : List ℕ) (n : ℕ) :
    (addShifted offsets 1).testBit n = true ↔ n ∈ offsets := by
  rw [testBit_addShifted]
  simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨p, hp, hle, hz⟩
    exact (show p = n by omega) ▸ hp
  · intro h
    exact ⟨n, h, le_rfl, Nat.sub_self n⟩

private def squares (d : ℕ) : ℕ :=
  addShifted (((List.range 362).filter (fun j => decide (d.gcd (j+1) = 1))).map
    (fun j => (j+1)^2)) 1

private def cached : ℕ → ℕ
  | 1 => squares 1
  | 2 => squares 2
  | 3 => squares 3
  | 4 => squares 4
  | 5 => squares 5
  | 6 => squares 6
  | 7 => squares 7
  | 8 => squares 8
  | 9 => squares 9
  | 10 => squares 10
  | 11 => squares 11
  | 12 => squares 12
  | 13 => squares 13
  | 14 => squares 14
  | 15 => squares 15
  | 16 => squares 16
  | 17 => squares 17
  | 18 => squares 18
  | 19 => squares 19
  | 20 => squares 20
  | 21 => squares 21
  | 22 => squares 22
  | 23 => squares 23
  | 24 => squares 24
  | 25 => squares 25
  | 26 => squares 26
  | 27 => squares 27
  | 28 => squares 28
  | 29 => squares 29
  | 30 => squares 30
  | 31 => squares 31
  | 32 => squares 32
  | 33 => squares 33
  | 34 => squares 34
  | 35 => squares 35
  | 36 => squares 36
  | d => squares d

private theorem cached_eq (d : ℕ) : cached d = squares d := by
  unfold cached
  split <;> rfl

private def allowed : ℕ → ℕ
  | 1 => 115792089237316195423570985008687907853269984665640564039457584007913129639934
  | 2 => 115792089237316195423570985008687907853269984665640564039457584007913129639932
  | 3 => 115792089237316195423570985008687907853269984665640564039457584007913129639928
  | 4 => 28948022309329048855892746252171976963317496166410141009864396001978282409968
  | 5 => 14474011154664524427946373126085988481658748083205070504932198000989141204960
  | 6 => 72370055773322622139731865630429942408293740416025352524660990004945706024896
  | 7 => 10855508365998393320959779844564491361244061062403802878699148500741855903616
  | 8 => 11871285825361694778682591478762354351631276371212302339429983933112436915968
  | 9 => 12208913217197386550746356983341894833633231998134946619018102405914758741504
  | 10 => 15397585446454446647661346372496327723456689326724096578645243745263587163136
  | 11 => 15385248615694426928890384101185709345916513770699507405562346822558380193792
  | 12 => 5126834575815620937741152543052933049459509024270553992848439659040440578048
  | 13 => 7406930866593966463667601131797530615907294610874971718615697111641745252352
  | 14 => 904877743211902477841506642804100629765414003125777054752949307694940930048
  | 15 => 14477914839828592722517555748993359088159845431256971562243156113642903011328
  | 16 => 27606988730564033131212100247174958550321548258664954453724836147429376
  | 17 => 224577423110256937262315388930839953676110478314407238672172231369293824
  | 18 => 56539222561887954692877054565216573828002279065415088635359086258153062400
  | 19 => 4212698008564840992582274555266795213206480323066144102411157372928
  | 20 => 220855896261334513778520744832862119756884288348634919928959369330294784
  | 21 => 32410135880211966335978797075733160005808619713783923686301865904963584
  | 22 => 883423532389593911562724594347141454541333806608286175522874171049639936
  | 23 => 13803492693782043870493033702448054146548629553132542219225168097574912
  | 24 => 890520738355696308678538686897540008811914795814818654721486903836672
  | 25 => 13164086687643495757612975695037167003400140096213057004279693312
  | 26 => 46768052438155690982761537404906517484273026465792
  | 27 => 53926681040998690424284124038586970208688279910909810771315629490176
  | 28 => 14474011154664524478163187009179434592345229628070302654003000066262203105280
  | 29 => 741135008134546303517041994480339715620864
  | 30 => 730750818665451499666661623679929101795104653312
  | 31 => 205688069665150755269414703962796952677737622170567291890040832
  | 32 => 18446744069414584320
  | 33 => 13803492693581336185825057810246118702876161349276101434122544871374848
  | 34 => 18446744056529682432
  | 35 => 680564738912479327858113564889699057664
  | 36 => 18446744004990074880
  | 37 => 0
  | 38 => 0
  | 39 => 2787593149816327892691964784089841281269760
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 50216813883093446110686315385661331328818843555712276103168
  | 44 => 0
  | 45 => 154742504910672534362390528
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | _ => 0

private def rowMask (p : ℕ × ℕ) : ℕ :=
  ((cached (Nat.gcd p.1 p.2) >>> p.2^2) <<< p.2^2) <<< (p.1^2 + p.2^2)

private def rows : List (ℕ × ℕ) :=
  ((List.range 51) ×ˢ (List.range 256)).filter (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ p.2) && (allowed p.1).testBit p.2)

private def tally : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | m :: ms =>
    let acc := tally ms
    (m ||| acc.1, (m &&& acc.1) ||| acc.2)

private def uniqueMask : ℕ :=
  let result := tally (rows.map rowMask)
  result.1 ^^^ result.2


private theorem rowMask_spec {a b n : ℕ} :
    (rowMask (a,b)).testBit n = true ↔
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ 362 ∧ b ≤ c ∧ a^2 + b^2 + c^2 = n ∧
        Nat.gcd a (Nat.gcd b c) = 1 := by
  simp only [rowMask, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true_iff, decide_eq_true_eq, cached_eq, squares, one_mask_spec,
    List.mem_map, List.mem_filter, List.mem_range, Nat.gcd_assoc]
  constructor
  · rintro ⟨h₁, h₂, j, ⟨hj,hg⟩, he⟩
    have hc : b ≤ j+1 := by
      by_contra! hn
      have h' := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
      omega
    exact ⟨j+1, by omega, by omega, hc, by omega, hg⟩
  · rintro ⟨c, hc, hcl, hbc, hn, hg⟩
    have hp := Nat.pow_le_pow_left hbc 2
    exact ⟨by omega, by omega, c-1, ⟨by omega, by rwa [show c-1+1=c by omega]⟩,
      by rw [show c-1+1=c by omega]; omega⟩

private theorem rows_nodup : rows.Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private def rowTable (n : ℕ) : Finset (ℕ × ℕ) :=
  rows.toFinset.filter (fun p => (rowMask p).testBit n = true)

private theorem sound {a b n : ℕ} (ht : (a,b) ∈ rowTable n) :
    ∃ c, (a,b,c) ∈ reps n := by
  obtain ⟨hr, hm⟩ := Finset.mem_filter.mp ht
  have hh := List.mem_toFinset.mp hr
  simp only [rows,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨c,_,_,hbc,hs,hg⟩ := rowMask_spec.mp hm
  exact ⟨c,hh.2.1.1,hh.2.1.2,hbc,hs,hg⟩

private theorem all_low :
    ∀ a : Fin 37, 0 < a.val →
      (allowed a.val) % 2^64 = (2^64 - 2^a.val : ℕ) := by decide +kernel

private theorem complete {a b c n : ℕ} (hn : n ≤ 4000) (ht : (a,b,c) ∈ reps n) :
    (a,b) ∈ rowTable n := by
  obtain ⟨ha,hab,hbc,hs,hg⟩ := ht
  change 0 < a at ha
  change a ≤ b at hab
  change b ≤ c at hbc
  change a^2+b^2+c^2=n at hs
  have hc : c < 64 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hu : a < 37 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have := Nat.pow_le_pow_left hab 2
    have := Nat.pow_le_pow_left hbc 2
    omega
  have hit : (allowed a).testBit b = true := by
    have e : (allowed a) % 2^64 = (2^64-2^a : ℕ) := all_low ⟨a,hu⟩ ha
    have hb : b < 64 := by omega
    have aux : ∀ i : Fin 37, ∀ j : Fin 64, i.val ≤ j.val →
        (2^64-2^i.val : ℕ).testBit j.val = true := by decide +kernel
    have hf := congrArg (fun x : ℕ => x.testBit b) e
    simpa only [Nat.testBit_mod_two_pow,hb,decide_true,Bool.true_and,
      aux ⟨a,hu⟩ ⟨b,hb⟩ hab] using hf
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,
    rowMask_spec.mpr ⟨c,by omega,by omega,hbc,hs,hg⟩⟩
  simp only [rows,List.mem_filter,List.mem_product,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,hab⟩,hit⟩

private theorem row_le_one {n : ℕ} (ht : IsTerm n) : (rowTable n).card ≤ 1 := by
  obtain ⟨⟨a,b,c⟩,he⟩ := Set.encard_eq_one.mp ht.2
  have hs : rowTable n ⊆ {(a,b)} := by
    rintro ⟨x,y⟩ hm
    obtain ⟨z,hz⟩ := sound hm
    rw [he,Set.mem_singleton_iff] at hz
    exact Finset.mem_singleton.mpr (congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1)) hz)
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

private theorem one_iff {n : ℕ} (hn : n ≤ 4000) (hn' : 0 < n) :
    (rowTable n).card = 1 ↔ IsTerm n := by
  constructor
  · intro ht
    obtain ⟨⟨a,b⟩,he⟩ := Finset.card_eq_one.mp ht
    obtain ⟨c,hc⟩ := sound (n:=n) (a:=a) (b:=b) (by rw [he]; simp)
    have hset : reps n = {(a,b,c)} := by
      ext ⟨x,y,z⟩
      constructor
      · intro hz
        have hxy := complete hn hz
        rw [he, Finset.mem_singleton, Prod.mk.injEq] at hxy
        obtain ⟨rfl,rfl⟩ := hxy
        have h1 := hz.2.2.2.1
        have h2 := hc.2.2.2.1
        dsimp only at h1 h2
        have hsq : z^2=c^2 := by omega
        have heq := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq
        simp [heq]
      · intro hz
        rw [Set.mem_singleton_iff.mp hz]
        exact hc
    exact ⟨hn',by rw [hset,Set.encard_singleton]⟩
  · intro ht
    have hle := row_le_one ht
    obtain ⟨⟨a,b,c⟩,he⟩ := Set.encard_eq_one.mp ht.2
    have hpos := Finset.card_pos.mpr (show (rowTable n).Nonempty from
      ⟨(a,b),complete (c:=c) hn (by rw [he]; simp)⟩)
    omega

private theorem tally_step (x y z : Bool) (q : ℕ)
    (hy : y = true ↔ 1 ≤ q) (hz : z = true ↔ 2 ≤ q) :
    ((x || y) = true ↔ 1 ≤ q + (if x then 1 else 0)) ∧
    (((x && y) || z) = true ↔ 2 ≤ q + (if x then 1 else 0)) := by
  cases x <;> cases y <;> cases z <;> simp at hy hz ⊢ <;> omega

private theorem tally_spec (masks : List ℕ) (n : ℕ) :
    ((tally masks).1.testBit n = true ↔ 1 ≤ masks.countP (fun m => m.testBit n)) ∧
    ((tally masks).2.testBit n = true ↔ 2 ≤ masks.countP (fun m => m.testBit n)) := by
  induction masks with
  | nil => simp [tally]
  | cons m ms ih =>
    change ((m ||| (tally ms).1).testBit n = true ↔ 1 ≤ (m::ms).countP (fun e => e.testBit n)) ∧
      (((m &&& (tally ms).1) ||| (tally ms).2).testBit n = true ↔
        2 ≤ (m::ms).countP (fun e => e.testBit n))
    simp only [Nat.testBit_lor, Nat.testBit_land, List.countP_cons]
    exact tally_step _ _ _ _ ih.1 ih.2

private theorem exactly_once (x y : Bool) (q : ℕ)
    (hx : x = true ↔ 1 ≤ q) (hy : y = true ↔ 2 ≤ q) :
    (x ^^ y) = true ↔ q = 1 := by
  cases x <;> cases y <;> simp at hx hy ⊢ <;> omega


private theorem count (n : ℕ) :
    (uniqueMask.testBit n = true ↔ (rowTable n).card = 1) ∧
    ((tally (rows.map rowMask)).2.testBit n = true ↔ 2 ≤ (rowTable n).card) := by
  obtain ⟨h1,h2⟩ := tally_spec (rows.map rowMask) n
  simp only [List.countP_map, Function.comp_def] at h1 h2
  have hrow : (rowTable n).card = rows.countP (fun p => (rowMask p).testBit n) :=
    by simpa only [rowTable, Bool.decide_coe] using
      (rows_nodup.card_eq_countP (P := fun p => (rowMask p).testBit n = true))
  rw [hrow]
  simp only [uniqueMask, Nat.testBit_xor]
  exact ⟨exactly_once _ _ _ h1 h2,h2⟩

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private lemma tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]


private def wanted : ℕ := tile 8 110 14 >>> 4000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def cert_box : PLift (
    (uniqueMask >>> 793) % 2^(4001-793) = 1 ∧
    ((tally (rows.map rowMask)).2 >>> 4000) &&& wanted = wanted) :=
  PLift.up (by decide +kernel)

private theorem cert :
    (uniqueMask >>> 793) % 2^(4001-793) = 1 ∧
    ((tally (rows.map rowMask)).2 >>> 4000) &&& wanted = wanted := cert_box.down

theorem small : IsTerm 793 ∧ ∀ n : ℕ, 793 < n → n ≤ 4000 → ¬ IsTerm n := by
  have aux (n : ℕ) (hl : 793 ≤ n) (hu : n ≤ 4000) : IsTerm n ↔ n = 793 := by
    have e := congrArg (fun x : ℕ => x.testBit (n-793)) cert.1
    have hlt : n-793 < 4001-793 := by omega
    simp only [Nat.testBit_mod_two_pow,hlt,decide_true,Bool.true_and,
      Nat.testBit_shiftRight,show 793+(n-793)=n by omega] at e
    rw [← one_iff hu (by omega), ← (count n).1, e, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  exact ⟨(aux _ le_rfl (by decide)).mpr rfl, fun n hl hu ht =>
    (ne_of_gt hl) ((aux n hl.le hu).mp ht)⟩

theorem packed {n : ℕ} (hgt : 4000 < n) (hlt : n < 131072)
    (h4 : ¬ 4 ∣ n) (h8 : n % 8 ≠ 7) (hterm : IsTerm n) : False := by
  have hres : (110 : ℕ).testBit (n%8) = true := by
    have : n%8 = 1 ∨ n%8 = 2 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 6 := by omega
    rcases this with e|e|e|e|e <;> rw [e] <;> decide
  have hw : wanted.testBit (n-4000) = true := by
    unfold wanted
    rw [Nat.testBit_shiftRight]
    convert tile_keeps 8 110 14 n hlt hres using 2
    omega
  have e := congrArg (fun x : ℕ => x.testBit (n-4000)) cert.2
  simp only [Nat.testBit_land,hw,Bool.and_true,Nat.testBit_shiftRight,
    show 4000+(n-4000)=n by omega] at e
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) (le_trans ((count n).2.mp e) (row_le_one hterm))

theorem middle {n : ℕ} (hgt : 4000 < n) (hlt : n < 131072)
    (h4 : ¬ 4 ∣ n) (h8 : n % 8 ≠ 7)
    (_hp6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6)
    (_hno3 : ¬ ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    (hterm : IsTerm n) : False := packed hgt hlt h4 h8 hterm

end Low223732

namespace UniqueInd

private lemma centered_res {m : ℕ} (hm : 0 < m) (w : ℤ) :
    ∃ r q : ℤ, w = r + (m : ℤ) * q ∧ -(m : ℤ) < 2 * r ∧ 2 * r ≤ (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w hmZ
  have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (ne_of_gt hmZ)
  have hdiv : (m : ℤ) * (w / (m : ℤ)) + w % (m : ℤ) = w := Int.mul_ediv_add_emod w (m : ℤ)
  by_cases hle : 2 * (w % (m : ℤ)) ≤ (m : ℤ)
  · exact ⟨w % (m : ℤ), w / (m : ℤ), by linarith, by omega, hle⟩
  · exact ⟨w % (m : ℤ) - (m : ℤ), w / (m : ℤ) + 1, by linarith, by omega, by omega⟩

theorem neighbor {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t x y z : ℤ)
    (hv : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z))
    (hs : (p : ℤ) ∣ t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ a b c d : ℤ,
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
      (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
      (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
      (p : ℤ) ∣ (a * z - t * d + b * y - c * x) := by
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two ho)
  -- Initial vector u0 = centered residue of (-t, -x, -y, -z) mod p
  obtain ⟨a0, qa0, ha0, ha0l, ha0u⟩ := centered_res hp_pos (-t)
  obtain ⟨b0, qb0, hb0, hb0l, hb0u⟩ := centered_res hp_pos (-x)
  obtain ⟨c0, qc0, hc0, hc0l, hc0u⟩ := centered_res hp_pos (-y)
  obtain ⟨d0, qd0, hd0, hd0l, hd0u⟩ := centered_res hp_pos (-z)
  have hlt_a0 : 4 * a0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * a0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * a0 := by omega
    nlinarith only [h1, h2]
  have hlt_b0 : 4 * b0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * b0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * b0 := by omega
    nlinarith only [h1, h2]
  have hlt_c0 : 4 * c0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * c0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * c0 := by omega
    nlinarith only [h1, h2]
  have hlt_d0 : 4 * d0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * d0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * d0 := by omega
    nlinarith only [h1, h2]
  have hsum_lt : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 < (p : ℤ) ^ 2 := by
    linarith only [hlt_a0, hlt_b0, hlt_c0, hlt_d0]
  have hsum_pos : 0 < a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    by_contra hle
    have h0 : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 = 0 := by
      nlinarith only [hle, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hb00 : b0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hc00 : c0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hd00 : d0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    apply hv
    refine ⟨⟨-qb0, by linarith only [hb0, hb00]⟩, ⟨-qc0, by linarith only [hc0, hc00]⟩,
      ⟨-qd0, by linarith only [hd0, hd00]⟩⟩
  obtain ⟨s0, hs0⟩ := hs
  have hsum_dvd : (p : ℤ) ∣ a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    refine ⟨s0 - (2 * a0 * qa0 + (p : ℤ) * qa0 ^ 2 + 2 * b0 * qb0 + (p : ℤ) * qb0 ^ 2 +
      2 * c0 * qc0 + (p : ℤ) * qc0 ^ 2 + 2 * d0 * qd0 + (p : ℤ) * qd0 ^ 2), ?_⟩
    linear_combination hs0 - (a0 + (p : ℤ) * qa0 - t) * ha0 - (b0 + (p : ℤ) * qb0 - x) * hb0 -
      (c0 + (p : ℤ) * qc0 - y) * hc0 - (d0 + (p : ℤ) * qd0 - z) * hd0
  obtain ⟨k0Z, hk0Z⟩ := hsum_dvd
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
  have hk0_pos : 0 < k0Z := by nlinarith only [hsum_pos, hk0Z, hpZ_pos]
  obtain ⟨k0, hk0_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk0_pos)
  have hk0_lt : k0 < p := by
    have : (k0 : ℤ) < (p : ℤ) := by nlinarith only [hsum_lt, hk0Z, hk0_eq, hpZ_pos]
    exact Int.ofNat_lt.mp this
  have hinit0 : (p : ℤ) ∣ (-t * a0 - b0 * x - c0 * y - d0 * z) := by
    refine ⟨s0 + t * qa0 + x * qb0 + y * qc0 + z * qd0, ?_⟩
    linear_combination hs0 + t * ha0 + x * hb0 + y * hc0 + z * hd0
  have hinit1 : (p : ℤ) ∣ (a0 * x - t * b0 + c0 * z - d0 * y) := by
    refine ⟨-qa0 * x + t * qb0 - qc0 * z + qd0 * y, ?_⟩
    linear_combination -x * ha0 + t * hb0 - z * hc0 + y * hd0
  have hinit2 : (p : ℤ) ∣ (a0 * y - t * c0 + d0 * x - b0 * z) := by
    refine ⟨-qa0 * y + t * qc0 - qd0 * x + qb0 * z, ?_⟩
    linear_combination -y * ha0 + z * hb0 + t * hc0 - x * hd0
  have hinit3 : (p : ℤ) ∣ (a0 * z - t * d0 + b0 * y - c0 * x) := by
    refine ⟨-qa0 * z + t * qd0 - qb0 * y + qc0 * x, ?_⟩
    linear_combination -z * ha0 - y * hb0 + x * hc0 + t * hd0
  -- Strong induction descent on k
  suffices hdesc : ∀ k : ℕ, 1 ≤ k → k < p →
      (∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (k : ℤ) * (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x)) →
      ∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x) by
    exact hdesc k0 (by omega) hk0_lt ⟨a0, b0, c0, d0, by rw [hk0Z, hk0_eq]; ring,
      hinit0, hinit1, hinit2, hinit3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkp ⟨a, b, c, d, hnorm, he0, he1, he2, he3⟩
    by_cases hkeq : k = 1
    · subst hkeq
      exact ⟨a, b, c, d, by simpa using hnorm, he0, he1, he2, he3⟩
    have hk2 : 1 < k := by omega
    have hk_pos : 0 < k := by omega
    have hk_not_dvd_p : ¬ (k : ℤ) ∣ (p : ℤ) := by
      intro hd
      have hnat : k ∣ p := Int.ofNat_dvd.mp hd
      rcases hp.eq_one_or_self_of_dvd k hnat with rfl | rfl <;> omega
    have hp_not_dvd_k : ¬ (p : ℤ) ∣ (k : ℤ) := by
      intro hd
      have hnat : p ∣ k := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd hk_pos hnat
      omega
    obtain ⟨r0, qa, ha, hr0l, hr0u⟩ := centered_res hk_pos a
    obtain ⟨r1, qb, hb, hr1l, hr1u⟩ := centered_res hk_pos b
    obtain ⟨r2, qc, hc, hr2l, hr2u⟩ := centered_res hk_pos c
    obtain ⟨r3, qd, hd, hr3l, hr3u⟩ := centered_res hk_pos d
    have hle0 : 4 * r0 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr0l, hr0u]
    have hle1 : 4 * r1 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr1l, hr1u]
    have hle2 : 4 * r2 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr2l, hr2u]
    have hle3 : 4 * r3 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr3l, hr3u]
    have hr_le : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≤ (k : ℤ) ^ 2 := by
      linarith only [hle0, hle1, hle2, hle3]
    have hr_pos : 0 < r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      by_contra hle
      have h0 : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr00 : r0 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr10 : r1 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr20 : r2 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr30 : r3 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qb ^ 2 + qc ^ 2 + qd ^ 2, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      linear_combination (a + (k : ℤ) * qa) * ha + (b + (k : ℤ) * qb) * hb +
        (c + (k : ℤ) * qc) * hc + (d + (k : ℤ) * qd) * hd - hnorm +
        (k : ℤ) * (qa * hr00 + qb * hr10 + qc * hr20 + qd * hr30) +
        (a * hr00 + b * hr10 + c * hr20 + d * hr30)
    have hr_lt : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 < (k : ℤ) ^ 2 := by
      by_contra hge
      have heq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (k : ℤ) ^ 2 := by linarith only [hge, hr_le]
      have e0 : 2 * r0 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr0l, hr0u]
      have e1 : 2 * r1 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr1l, hr1u]
      have e2 : 2 * r2 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr2l, hr2u]
      have e3 : 2 * r3 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr3l, hr3u]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 =
          (k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1) := by
        have h4 : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
            4 * ((k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1)) := by
          linear_combination 4 * (a + r0 + (k : ℤ) * qa) * ha +
            4 * (b + r1 + (k : ℤ) * qb) * hb +
            4 * (c + r2 + (k : ℤ) * qc) * hc +
            4 * (d + r3 + (k : ℤ) * qd) * hd +
            (2 * r0 + (k : ℤ) + 4 * (k : ℤ) * qa) * e0 +
            (2 * r1 + (k : ℤ) + 4 * (k : ℤ) * qb) * e1 +
            (2 * r2 + (k : ℤ) + 4 * (k : ℤ) * qc) * e2 +
            (2 * r3 + (k : ℤ) + 4 * (k : ℤ) * qd) * e3
        linarith only [h4]
      linarith only [hnorm, hsq]
    have hr_dvd : (k : ℤ) ∣ r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      refine ⟨(p : ℤ) - (2 * r0 * qa + (k : ℤ) * qa ^ 2 + 2 * r1 * qb + (k : ℤ) * qb ^ 2 +
        2 * r2 * qc + (k : ℤ) * qc ^ 2 + 2 * r3 * qd + (k : ℤ) * qd ^ 2), ?_⟩
      linear_combination hnorm - (a + r0 + (k : ℤ) * qa) * ha - (b + r1 + (k : ℤ) * qb) * hb -
        (c + r2 + (k : ℤ) * qc) * hc - (d + r3 + (k : ℤ) * qd) * hd
    obtain ⟨k'Z, hk'Z⟩ := hr_dvd
    have hkZ_pos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_pos
    have hk'_pos : 0 < k'Z := by nlinarith only [hr_pos, hk'Z, hkZ_pos]
    obtain ⟨k', hk'_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk'_pos)
    have hk'_lt : k' < k := by
      have : (k' : ℤ) < (k : ℤ) := by nlinarith only [hr_lt, hk'Z, hk'_eq, hkZ_pos]
      exact Int.ofNat_lt.mp this
    let a' : ℤ := (k' : ℤ) + r0 * qa + r1 * qb + r2 * qc + r3 * qd
    let b' : ℤ := r0 * qb - r1 * qa - r2 * qd + r3 * qc
    let c' : ℤ := r0 * qc + r1 * qd - r2 * qa - r3 * qb
    let d' : ℤ := r0 * qd - r1 * qc + r2 * qb - r3 * qa
    have hw0 : (k : ℤ) * a' = r0 * a + r1 * b + r2 * c + r3 * d := by
      dsimp only [a']
      linear_combination -hk'Z - (k : ℤ) * hk'_eq - r0 * ha - r1 * hb - r2 * hc - r3 * hd
    have hw1 : (k : ℤ) * b' = r0 * b - r1 * a - r2 * d + r3 * c := by
      dsimp only [b']
      linear_combination -r0 * hb + r1 * ha + r2 * hd - r3 * hc
    have hw2 : (k : ℤ) * c' = r0 * c + r1 * d - r2 * a - r3 * b := by
      dsimp only [c']
      linear_combination -r0 * hc - r1 * hd + r2 * ha + r3 * hb
    have hw3 : (k : ℤ) * d' = r0 * d - r1 * c + r2 * b - r3 * a := by
      dsimp only [d']
      linear_combination -r0 * hd + r1 * hc - r2 * hb + r3 * ha
    have hnorm' : a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = (k' : ℤ) * (p : ℤ) := by
      have hk2_ne : ((k : ℤ) ^ 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk2_ne
      have heuler : (r0 * a + r1 * b + r2 * c + r3 * d) ^ 2 +
          (r0 * b - r1 * a - r2 * d + r3 * c) ^ 2 +
          (r0 * c + r1 * d - r2 * a - r3 * b) ^ 2 +
          (r0 * d - r1 * c + r2 * b - r3 * a) ^ 2 =
          (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
      calc (k : ℤ) ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)
          = ((k : ℤ) * a') ^ 2 + ((k : ℤ) * b') ^ 2 + ((k : ℤ) * c') ^ 2 + ((k : ℤ) * d') ^ 2 := by ring
        _ = (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
              rw [hw0, hw1, hw2, hw3]; exact heuler
        _ = ((k : ℤ) * (k' : ℤ)) * ((k : ℤ) * (p : ℤ)) := by rw [hk'Z, hk'_eq, hnorm]
        _ = (k : ℤ) ^ 2 * ((k' : ℤ) * (p : ℤ)) := by ring
    obtain ⟨m0, hm0⟩ := he0
    obtain ⟨m1, hm1⟩ := he1
    obtain ⟨m2, hm2⟩ := he2
    obtain ⟨m3, hm3⟩ := he3
    have hdvd_cancel : ∀ w : ℤ, (p : ℤ) ∣ (k : ℤ) * w → (p : ℤ) ∣ w := by
      intro w hpw
      rcases hpZ.dvd_or_dvd hpw with hpk | hpw'
      · exact absurd hpk hp_not_dvd_k
      · exact hpw'
    have he0' : (p : ℤ) ∣ (-t * a' - b' * x - c' * y - d' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m0 + r1 * m1 + r2 * m2 + r3 * m3, ?_⟩
      linear_combination -t * hw0 - x * hw1 - y * hw2 - z * hw3 +
        r0 * hm0 + r1 * hm1 + r2 * hm2 + r3 * hm3
    have he1' : (p : ℤ) ∣ (a' * x - t * b' + c' * z - d' * y) := by
      apply hdvd_cancel
      refine ⟨r0 * m1 - r1 * m0 - r2 * m3 + r3 * m2, ?_⟩
      linear_combination x * hw0 - t * hw1 + z * hw2 - y * hw3 +
        r0 * hm1 - r1 * hm0 - r2 * hm3 + r3 * hm2
    have he2' : (p : ℤ) ∣ (a' * y - t * c' + d' * x - b' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m2 + r1 * m3 - r2 * m0 - r3 * m1, ?_⟩
      linear_combination y * hw0 - z * hw1 - t * hw2 + x * hw3 +
        r0 * hm2 + r1 * hm3 - r2 * hm0 - r3 * hm1
    have he3' : (p : ℤ) ∣ (a' * z - t * d' + b' * y - c' * x) := by
      apply hdvd_cancel
      refine ⟨r0 * m3 - r1 * m2 + r2 * m1 - r3 * m0, ?_⟩
      linear_combination z * hw0 + y * hw1 - x * hw2 - t * hw3 +
        r0 * hm3 - r1 * hm2 + r2 * hm1 - r3 * hm0
    exact ih k' hk'_lt (by omega) (by omega) ⟨a', b', c', d', hnorm', he0', he1', he2', he3'⟩

end UniqueInd

namespace WalkTheory
open Quaternion

private theorem w_inv {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem w_cancel {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t)
    {u z : ℍ[ℤ]} (he : t • u = (p:ℤ) • z) : ∃ w : ℍ[ℤ], u = (p:ℤ) • w := by
  obtain ⟨a,b,hab⟩ := w_inv hp ht
  use a • z + b • u
  calc
    u = (a*t+b*(p:ℤ)) • u := by rw [hab,one_smul]
    _ = _ := by rw [add_smul,mul_smul,he]; module

private theorem w_prim_u {p : ℕ} (hp : p.Prime)
    {u : ℍ[ℤ]} (hu : normSq u = (p:ℤ)) : ∀ z : ℍ[ℤ], u ≠ (p:ℤ) • z := by
  rintro z rfl
  rw [normSq_smul,sq,mul_assoc] at hu
  have hh : (p:ℤ)*normSq z = 1 := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
    rwa [mul_one]
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast (show (p:ℤ) ∣ 1 from ⟨_,hh.symm⟩)))

private theorem w_bez {x y z : ℤ} (h : ∀ d : ℕ, (d:ℤ) ∣ x → (d:ℤ) ∣ y → (d:ℤ) ∣ z → d = 1) :
    ∃ a b c : ℤ, a*x + b*y + c*z = 1 := by
  have h₁ := Int.gcd_dvd_left ((Int.gcd x y):ℤ) z
  have h₂ := Int.gcd_dvd_right ((Int.gcd x y):ℤ) z
  have hg := h _ (h₁.trans (Int.gcd_dvd_left ..)) (h₁.trans (Int.gcd_dvd_right ..)) h₂
  have hh : IsCoprime ((Int.gcd x y):ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,he⟩ := hh
  rw [Int.gcd_eq_gcd_ab] at he
  use u * Int.gcdA x y, u * Int.gcdB x y, v
  linear_combination he

private theorem w_mult {q : ℍ[ℤ]} {d : ℤ} (hq : q.re = 0)
    (hi : d ∣ q.imI) (hj : d ∣ q.imJ) (hk : d ∣ q.imK) :
    ∃ r : ℍ[ℤ], q=d • r := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hk
  let w : ℍ[ℤ] := ⟨0,i,j,k⟩
  refine ⟨w,?_⟩
  apply Quaternion.ext <;> simp only [re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul] <;> simp [w,hq,hi,hj,hk]

private theorem w_prim {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t)
    {V W u z : ℍ[ℤ]} (hu : normSq u = (p:ℤ)) (hw : W.re = 0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (he : W*u = u*V) (hz : W*u = t • u + (p:ℤ) • z) :
    ∃ a b c : ℤ, a*W.imI + b*W.imJ + c*W.imK = 1 := by
  obtain ⟨a,b,c,hab⟩ := hprim
  apply w_bez
  intro d hi hj hk
  obtain ⟨r,hr⟩ := w_mult hw hi hj hk
  have hf : (p:ℤ) • V = (d:ℤ) • (star u * (r*u)) := by
    rw [← mul_smul_comm,← smul_mul_assoc,← hr,he,← mul_assoc,star_mul_self,hu,coe_mul_eq_smul]
  have hd : (d:ℤ) ∣ (p:ℤ) := by
    let s := star u * (r*u)
    use a*s.imI + b*s.imJ + c*s.imK
    have H := congrArg (fun q : ℍ[ℤ] => a*q.imI + b*q.imJ + c*q.imK) hf
    simp only [imI_smul,imJ_smul,imK_smul,smul_eq_mul] at H
    dsimp only [s]
    linear_combination H - p*hab
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : d ∣ p) with h|hdp
  · exact h
  · subst d
    rw [hr,smul_mul_assoc] at hz
    obtain ⟨w,hw'⟩ := w_cancel hp ht (show t • u = (p:ℤ) • (r*u-z) by rw [smul_sub, hz,add_sub_cancel_right])
    exact False.elim (w_prim_u hp hu w hw')

private theorem th_transport {p : ℕ} (hp : p.Prime)
    {t : ℤ} {V u z : ℍ[ℤ]} (hv : V.re = 0)
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) :
    ∃ W : ℍ[ℤ], W.re = 0 ∧ normSq W = normSq V ∧ W*u = u*V := by
  let W := Quaternion.coe t + z * star u
  have he : W*u = u*V := by
    rw [hz]
    dsimp only [W]
    rw [add_mul, mul_assoc,star_mul_self,hu,coe_mul_eq_smul,mul_coe_eq_smul]
  have hpos : normSq u ≠ 0 := by rw [hu]; exact_mod_cast hp.ne_zero
  have hu' := normSq_ne_zero.mp hpos
  have hn : normSq W = normSq V := by
    have e := congrArg normSq he
    rw [map_mul,map_mul,mul_comm (normSq u)] at e
    exact mul_right_cancel₀ hpos e
  refine ⟨W,sq_eq_neg_normSq.mp ?_,hn,he⟩
  apply mul_right_cancel₀ hu'
  rw [sq,mul_assoc,he,← mul_assoc,he,mul_assoc,← sq,sq_eq_neg_normSq.mpr hv,hn,
    mul_neg,neg_mul,coe_commutes]


private theorem w_step {n p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ)) (V : ℍ[ℤ])
    (hv : V.re = 0) (hnv : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : ℍ[ℤ], (W.re = 0 ∧ normSq W = (n:ℤ) ∧
        ∃ a b c : ℤ, a*W.imI + b*W.imJ + c*W.imK = 1) ∧
      ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W*u = u*V ∧ W*u = t • u + (p:ℤ) • z := by
  let a := V.imI
  let b := V.imJ
  let c := V.imK
  have hn : a^2 + b^2 + c^2 = (n:ℤ) := by
    rw [normSq_def',hv] at hnv
    simpa [a,b,c] using hnv
  have hvp : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c) := by
    rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨r,s,l,he⟩ := hprim
    have hu : (p:ℤ) ∣ 1 := by
      rw [← he]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
        (dvd_mul_of_dvd_right h₃ _)
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast hu))
  obtain ⟨w,x,y,z,hw,⟨d,hd₁⟩,⟨e,hd₂⟩,⟨f,hd₃⟩,⟨g,hd₄⟩⟩ :=
    UniqueInd.neighbor hp ho t a b c hvp (by rw [← hn] at hd; simpa only [add_assoc] using hd)
  let u : ℍ[ℤ] := ⟨w,x,y,z⟩
  let l : ℍ[ℤ] := ⟨d,e,f,g⟩
  have hu : normSq u = (p:ℤ) := by rw [normSq_def']; exact hw
  have hz : u*V = t • u + (p:ℤ) • l := by
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul,re_add, imI_add, imJ_add, imK_add,
        re_smul, imI_smul, imJ_smul, imK_smul,smul_eq_mul] <;> simp only [u,l,hv] <;> dsimp only [a,b,c] at hd₁ hd₂ hd₃ hd₄ <;> linarith
  obtain ⟨W,hw₀,hw₁,he⟩ := th_transport hp hv hu hz
  have hwz := he.trans hz
  exact ⟨W,⟨hw₀,hw₁.trans hnv,w_prim hp ht hu hw₀ hprim he hwz⟩,u,l,hu,he,hwz⟩

private theorem w_nd2 {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : ¬ (p:ℤ) ∣ 2 := by
  intro hd
  have h : p ∣ 2 := by exact_mod_cast hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)

private theorem w_opposite {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {X Q z r : ℍ[ℤ]}
    (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : X*Q = t • Q + (p:ℤ) • z) (hf : X*Q = -(t • Q) + (p:ℤ) • r) : False := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he' : (2*t) • Q = (p:ℤ) • (r-z) := by
    have hh : (p:ℤ) • r = t • Q + (t • Q + (p:ℤ) • z) := by
      rw [← he,hf,← add_assoc,add_neg_cancel,zero_add]
    rw [smul_sub,hh,mul_smul,two_smul,← add_assoc,add_sub_cancel_right]
  obtain ⟨a,ha⟩ := w_cancel hp (hpr.not_dvd_mul (w_nd2 hp ho) ht) he'
  exact hq a ha

private theorem w_append {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {X Q z u r : ℍ[ℤ]} (hx : X.re=0)
    (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : X*Q = t • Q + (p:ℤ) • z) (hu : normSq u = (p:ℤ))
    (hf : u*X = t • u + (p:ℤ) • r) : ∀ a : ℍ[ℤ], u*Q ≠ (p:ℤ) • a := by
  intro a ha
  have he' : Q = star u * a := by
    apply smul_right_injective _ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    change (p:ℤ) • Q = (p:ℤ) • (star u*a)
    rw [← mul_smul_comm,← ha,← mul_assoc,star_mul_self,hu,coe_mul_eq_smul]
  have hs := congrArg star hf
  rw [star_mul,Quaternion.star_eq_neg.mpr hx,neg_mul,star_add,Quaternion.star_smul,
    Quaternion.star_smul] at hs
  apply w_opposite hp ho ht hq he (r:= -(star r*a))
  rw [he',← mul_assoc,neg_eq_iff_eq_neg.mp hs,neg_mul,add_mul,smul_mul_assoc,
    smul_mul_assoc,neg_add,smul_neg]

private theorem w_path {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (W : ℕ → ℍ[ℤ]) (hw : ∀ i, (W i).re = 0)
    (step : ∀ i, ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W (i+1)*u = u*W i ∧
        W (i+1)*u = t • u + (p:ℤ) • z) (i j : ℕ) (hij : i < j) :
    ∃ Q z : ℍ[ℤ], normSq Q = (p:ℤ)^(j-i) ∧ W j * Q = Q * W i ∧
      W j * Q = t • Q + (p:ℤ) • z ∧ ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a := by
  induction j, hij using Nat.le_induction with
  | base =>
    obtain ⟨u,z,hu,h₁,h₂⟩ := step i
    exact ⟨u,z,by simpa using hu,h₁,h₂,w_prim_u hp hu⟩
  | succ j hj ih =>
    obtain ⟨Q,z,hQ,h₁,h₂,h₃⟩ := ih
    obtain ⟨u,r,hu,h₄,h₅⟩ := step j
    refine ⟨u*Q,r*Q,?_,?_,?_,w_append hp ho ht (hw j) h₃ h₂ hu (h₄.symm.trans h₅)⟩
    · rw [map_mul,hu,hQ,show j+1-i=j-i+1 by omega,pow_succ']
    · rw [← mul_assoc,h₄,mul_assoc,h₁,mul_assoc]
    · rw [← mul_assoc,h₅,add_mul,smul_mul_assoc,smul_mul_assoc]

private theorem w_coord {x y z A B C a b c : ℤ}
    (hab : a*A+b*B+c*C=1) (h₁ : y*C-z*B = B*z-C*y)
    (h₂ : z*A-x*C = C*x-A*z) (h₃ : x*B-y*A = A*y-B*x) :
    x = (a*x+b*y+c*z)*A ∧ y = (a*x+b*y+c*z)*B ∧ z = (a*x+b*y+c*z)*C := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  · linear_combination -2*x*hab + b*h₃ - c*h₂
  · linear_combination -2*y*hab + c*h₁ - a*h₃
  · linear_combination -2*z*hab + a*h₂ - b*h₁

private theorem w_scalar {V q : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) (hlt : normSq q < normSq V) : q = Quaternion.coe q.re := by
  obtain ⟨a,b,c,hab⟩ := hprim
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  let k := a*q.imI + b*q.imJ + c*q.imK
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  have he : normSq q = q.re^2 + k^2*normSq V := by
    change q.imI = k*V.imI at hx
    change q.imJ = k*V.imJ at hy
    change q.imK = k*V.imK at hz
    rw [normSq_def',normSq_def',hv,hx,hy,hz]
    ring
  have h0 : k = 0 := by
    by_contra ht
    have hh : (1:ℤ) ≤ k^2 := by nlinarith [sq_pos_of_ne_zero ht]
    nlinarith only [sq_nonneg q.re,hlt,he,mul_le_mul_of_nonneg_right hh (normSq_nonneg (a:=V))]
  change q.imI = k*V.imI at hx
  change q.imJ = k*V.imJ at hy
  change q.imK = k*V.imK at hz
  rw [h0,zero_mul] at hx hy hz
  apply Quaternion.ext
  · rfl
  · simpa only [imI_coe] using hx
  · simpa only [imJ_coe] using hy
  · simpa only [imK_coe] using hz

private theorem w_proper {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {V W Q : ℍ[ℤ]}
    (hv : V.re=0) (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (hd : (p:ℤ) ∣ normSq Q)
    (hlt : 4*normSq Q < normSq V)
    (E : ℍ[ℤ]) (hE : normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) :
    E*W ≠ V*E := by
  intro he
  have hh : E*Q*V = V*(E*Q) := by rw [mul_assoc,← hpath,← mul_assoc,he,mul_assoc]
  have hlt' : normSq (E*Q) < normSq V := by
    rw [map_mul]
    have hpos : 0 ≤ normSq Q := normSq_nonneg
    rcases hE with h|h|h <;> rw [h] <;> omega
  have hs := w_scalar hv hprim hh hlt'
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnd : ¬ (p:ℤ) ∣ normSq E := by
    rcases hE with h|h|h <;> rw [h]
    · exact hpr.not_dvd_one
    · exact w_nd2 hp ho
    · convert hpr.not_dvd_mul (w_nd2 hp ho) (w_nd2 hp ho) using 1
      norm_num
  have he' : (p:ℤ) ∣ (E*Q).re^2 := by
    rw [← normSq_coe,← hs,map_mul]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨r,hr⟩ := hpr.dvd_of_dvd_pow he'
  have hu : normSq E • Q = (p:ℤ) • (r • star E) := by
    rw [← coe_mul_eq_smul,← star_mul_self,mul_assoc,hs,hr,mul_coe_eq_smul,mul_smul]
  obtain ⟨a,ha⟩ := w_cancel hp hnd hu
  exact hq a ha

private theorem w_unique {V W Q B : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hpath' : W*B = B*V)
    (hN : normSq B = normSq Q) (h0 : normSq Q ≠ 0)
    (hlt : normSq Q^2 < normSq V) : B = Q ∨ B = -Q := by
  have hh : star Q*W = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0)
    rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : star Q*B*V = V*(star Q*B) := by
    rw [mul_assoc,← hpath',← mul_assoc,hh,mul_assoc]
  have he : normSq (star Q*B) = normSq Q^2 := by rw [map_mul,normSq_star,hN,sq]
  have hs := w_scalar hv hprim hc (he.trans_lt hlt)
  have he' : (star Q*B).re^2 = normSq Q^2 := by rw [← normSq_coe,← hs,he]
  have hu : normSq Q • B = (star Q*B).re • Q := by
    rw [← coe_mul_eq_smul,← self_mul_star,mul_assoc,hs,mul_coe_eq_smul,re_coe]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
  · rw [h] at hu
    exact Or.inl (smul_right_injective _ h0 hu)
  · rw [h,neg_smul,← smul_neg] at hu
    exact Or.inr (smul_right_injective _ h0 hu)

private theorem w_reverse {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {V W Q z : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : W*Q = t • Q + (p:ℤ) • z) (h0 : normSq Q ≠ 0)
    (hlt : normSq Q^2 < normSq V) (E F : ℍ[ℤ]) (hE : normSq E = 1)
    (hF : normSq F = 1) (h₁ : E * V = -(V * E)) : F * W ≠ -(W * F) := by
  intro h₂
  have hf : W*F = -(F*W) := by rw [h₂,neg_neg]
  have hn : normSq (F*Q*E) = normSq Q := by rw [map_mul,map_mul,hE,hF,one_mul,mul_one]
  have hw : W*(F*Q*E) = F*Q*E*V := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,hpath,
      ← mul_assoc F Q V,neg_mul,mul_assoc (F*Q) E V,h₁,mul_neg,mul_assoc]
  have hh : W*(F*Q*E) = -(t • (F*Q*E)) + (p:ℤ) • (-(F*z*E)) := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,he,mul_add,
      mul_smul_comm,mul_smul_comm,neg_mul,add_mul,smul_mul_assoc,smul_mul_assoc,neg_add,smul_neg]
  rcases w_unique hv hprim hpath hw hn h0 hlt with h|h
  · rw [h] at hh
    exact w_opposite hp ho ht hq he hh
  · rw [h,mul_neg,smul_neg,neg_neg,smul_neg] at hh
    apply w_opposite hp ho ht hq he (r:=F*z*E)
    rw [neg_eq_iff_eq_neg.mp hh,neg_add,neg_neg]

theorem walk {n p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ)) (hlt : 4*p^k < n)
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : ℕ → ℍ[ℤ], W 0 = V ∧
      (∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        ∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
      (∀ i j : ℕ, i < j → j ≤ k →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) ∧
      (∀ i j : ℕ, i < j → j ≤ k → 2*(j-i) ≤ k →
        ∀ E F : ℍ[ℤ], normSq E = 1 → normSq F = 1 →
          E * W i = -(W i * E) → F * W j ≠ -(W j * F)) := by
  classical
  let S := {X : ℍ[ℤ] // X.re = 0 ∧ normSq X = (n:ℤ) ∧
        ∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1}
  have hw : ∀ X : S, ∃ Y : S, ∃ u z : ℍ[ℤ],
      normSq u = (p:ℤ) ∧ Y.val*u = u*X.val ∧ Y.val*u = t • u + (p:ℤ) • z := by
    intro X
    obtain ⟨Y,hY,hstep⟩ := w_step hp ho ht hd X.val X.property.1 X.property.2.1 X.property.2.2
    exact ⟨⟨Y,hY⟩,hstep⟩
  choose f hf using hw
  let Y : ℕ → S := fun i => f^[i] ⟨V,hv,hn,hprim⟩
  let W : ℕ → ℍ[ℤ] := fun i => (Y i).val
  have step : ∀ i, ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W (i+1)*u = u*W i ∧
        W (i+1)*u = t • u + (p:ℤ) • z := by
    intro i
    have e : Y (i+1) = f (Y i) := Function.iterate_succ_apply' f i _
    dsimp only [W]
    rw [e]
    exact hf (Y i)
  have path := w_path hp ho ht W (fun i => (Y i).property.1) step
  have hlt' : (4:ℤ)*(p:ℤ)^k < n := by exact_mod_cast hlt
  have hp1 : 1 ≤ (p:ℤ) := by exact_mod_cast hp.pos
  refine ⟨W,rfl,fun i => (Y i).property,?_,?_⟩
  · intro i j hij hj
    obtain ⟨Q,z,hQ,he,_,hq⟩ := path i j hij
    have hdv : (p:ℤ) ∣ normSq Q := by
      rw [hQ]
      exact dvd_pow_self _ (by omega)
    have hbound : 4*normSq Q < normSq (W i) := by
      have hh : normSq (W i) = (n:ℤ) := (Y i).property.2.1
      rw [hh,hQ]
      have hpw := pow_le_pow_right₀ hp1 (show j-i ≤ k by omega)
      omega
    exact w_proper hp ho (Y i).property.1 (Y i).property.2.2 he hq hdv hbound
  · intro i j hij hj hdist
    obtain ⟨Q,z,hQ,he,hz,hq⟩ := path i j hij
    have h0 : normSq Q ≠ 0 := by rw [hQ]; positivity
    have hbound : normSq Q^2 < normSq (W i) := by
      have hh : normSq (W i) = (n:ℤ) := (Y i).property.2.1
      rw [hh,hQ,← pow_mul,mul_comm (j-i)]
      have hpw := pow_le_pow_right₀ hp1 hdist
      have hpos : 0 ≤ (p:ℤ)^k := by positivity
      omega
    exact w_reverse hp ho ht (Y i).property.1 (Y i).property.2.2 he hq hz h0 hbound

private theorem w_joint {p q n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hq : q.Prime)
    (hl : 4*p^2 < n) (hl' : 4*q^2 < n)
    {t r : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hdir : p=q → r = -t)
    {V W X A B z s : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hA : normSq A = (p:ℤ)) (hB : normSq B = (q:ℤ))
    (hW : W*A=A*V) (hX : X*B=B*V)
    (he : W*A = t • A + (p:ℤ) • z) (hf : X*B = r • B + (q:ℤ) • s)
    (E : ℍ[ℤ]) (hE : normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) :
    E*X ≠ W*E := by
  intro hrot
  let C := star A * (E*B)
  have heq : star A*W=V*star A := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp (show normSq A ≠ 0 by rw [hA]; exact_mod_cast hp.ne_zero))
    rw [mul_assoc,hW,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : C*V=V*C := by
    dsimp only [C]
    rw [mul_assoc,mul_assoc,← hX,← mul_assoc E,hrot,mul_assoc W,← mul_assoc,heq,mul_assoc]
  have hcN : normSq C = (p:ℤ)*(normSq E*(q:ℤ)) := by
    dsimp only [C]
    rw [map_mul,map_mul,normSq_star,hA,hB]
  have hlt : normSq C < normSq V := by
    have H : 4*p*q < n := by
      rcases le_total p q with h|h
      · nlinarith [Nat.mul_le_mul_right q h]
      · nlinarith [Nat.mul_le_mul_left p h]
    have h : (4:ℤ)*p*q < n := by exact_mod_cast H
    rw [hcN,hn]
    have hu : normSq E ≤ 4 := by omega
    nlinarith only [h,mul_le_mul_of_nonneg_right hu (show 0 ≤ (p:ℤ)*q by positivity)]
  have hs := w_scalar hv hprim hc hlt
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnd : ¬ (p:ℤ) ∣ normSq E := by
    rcases hE with h|h|h <;> rw [h]
    · exact hpr.not_dvd_one
    · exact w_nd2 hp ho
    · convert hpr.not_dvd_mul (w_nd2 hp ho) (w_nd2 hp ho) using 1
      norm_num
  have hc2 : C.re^2 = (p:ℤ)*(normSq E*(q:ℤ)) := by rw [← normSq_coe,← hs,hcN]
  obtain ⟨k,hk⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ C.re^2 from ⟨_,hc2⟩)
  have hu : (p:ℤ) ∣ normSq E*(q:ℤ) := by
    use k^2
    apply mul_left_cancel₀ hpr.ne_zero
    rw [← hc2,hk]; ring
  have hpq : p=q := by
    have hd := (hpr.dvd_or_dvd hu).resolve_left hnd
    exact ((Nat.dvd_prime hq).mp (by exact_mod_cast hd)).resolve_left hp.ne_one
  have hdir' := hdir hpq
  subst q
  have heB : E*B=k • A := by
    apply smul_right_injective _ hpr.ne_zero
    change (p:ℤ) • (E*B) = (p:ℤ) • (k • A)
    rw [← hA,← coe_mul_eq_smul,← self_mul_star,mul_assoc]
    change A*C = normSq A • (k • A)
    rw [hs,hk,mul_coe_eq_smul,mul_smul,hA]
  have hprimB : ∀ a : ℍ[ℤ], E*B ≠ (p:ℤ) • a := by
    intro a ha
    have hlB : normSq E • B = (p:ℤ) • (star E * a) := by
      rw [← coe_mul_eq_smul,← star_mul_self,mul_assoc,ha,mul_smul_comm]
    obtain ⟨b,hb⟩ := w_cancel hp hnd hlB
    exact w_prim_u hp hB b hb
  apply w_opposite hp ho ht hprimB (X:=W) (z:=k • z) (r:=E*s)
  · rw [heB,mul_smul_comm,he,smul_add,smul_comm k t,smul_comm k (p:ℤ)]
  · rw [← mul_assoc,← hrot,mul_assoc,hf,mul_add,mul_smul_comm,mul_smul_comm,hdir',neg_smul]

-- The coordinate reversal and mod-four test follow WalkInd by agent_independent.
private theorem w_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private lemma zero_reverser {V : ℍ[ℤ]} (hv : V.re = 0)
    (hz : V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E * V = -(V * E) := by
  rcases hz with h | h | h
  · refine ⟨⟨0, 1, 0, 0⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 1, 0⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 0, 1⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)

private lemma no_zero_of_mod4_eq_three {n : ℕ} (h4 : n % 4 = 3)
    {V : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n : ℤ)) :
    V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0 := by
  have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have hu : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases hu with h|h
    · have he : x^2 = 4*(x/2)^2 := by
        conv_lhs => rw [show x=2*(x/2) by omega]
        ring
      omega
    · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
        conv_lhs => rw [show x=2*(x/2)+1 by omega]
        ring
      omega
  rw [normSq_def', hv] at hn
  have h1 := hsq4 V.imI; have h2 := hsq4 V.imJ; have h3 := hsq4 V.imK
  refine ⟨?_, ?_, ?_⟩ <;> (intro h0; rw [h0] at hn; omega)

private theorem w_fan {n m c : ℕ} (hm : c ≤ 2*m)
    (P : Fin m → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hz : ∀ X : ℍ[ℤ], X.re = 0 → normSq X = (n:ℤ) →
      (∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1) →
      (X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0) →
      (V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0)) :
    ∃ W : Fin c → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) ∧
      (∀ i, ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W i ≠ V * E) := by
  classical
  choose T hT using (fun j => (hs j).2.2.2)
  let f : Fin c → Fin m := fun i => ⟨i.val/2, by omega⟩
  let p := fun i => P (f i)
  let t := fun i : Fin c => if i.val%2=0 then T (f i) else -T (f i)
  have hp (i) : (p i).Prime := (hs (f i)).1
  have ho (i) : p i ≠ 2 := (hs (f i)).2.1
  have hlt (i) : 4*(p i)^2 < n := (hs (f i)).2.2.1
  have ht (i) : ¬ (p i:ℤ) ∣ t i ∧ (p i:ℤ) ∣ (t i)^2+(n:ℤ) := by
    dsimp only [t,p]
    split
    · exact hT (f i)
    · rw [dvd_neg,neg_sq]
      exact hT (f i)
  have hdir (i j : Fin c) (hij : i < j) (he : p i = p j) : t j = -t i := by
    have hh : f i = f j := hinj he
    have hd : i.val/2 = j.val/2 := congrArg Fin.val hh
    dsimp only [t]
    rw [hh]
    split_ifs <;> omega
  choose W hW hu using fun i => w_step (hp i) (ho i) (ht i).1 (ht i).2 V hv hn hprim
  choose A z hvA using hu
  have hA (i) := (hvA i).1
  have hw (i) := (hvA i).2.1
  have he (i) := (hvA i).2.2
  refine ⟨W,?_,?_,?_⟩
  · intro i
    obtain ⟨hv',hn',hprim'⟩ := hW i
    refine ⟨hv',hn',hprim',?_⟩
    by_contra! h
    have hz' : (W i).imI = 0 ∨ (W i).imJ = 0 ∨ (W i).imK = 0 := by tauto
    obtain ⟨E,hE,h₁⟩ := zero_reverser hv (hz _ hv' hn' hprim' hz')
    obtain ⟨F,hF,h₂⟩ := zero_reverser hv' hz'
    have hpos := (hp i).pos
    have h0 : normSq (A i) ≠ 0 := by rw [hA]; positivity
    have hlt' : normSq (A i)^2 < normSq V := by
      rw [hA,hn]
      exact_mod_cast (show (p i)^2 < n by have := hlt i; omega)
    exact w_reverse (hp i) (ho i) (ht i).1 hv hprim (hw i) (w_prim_u (hp i) (hA i))
      (he i) h0 hlt' E F hE hF h₁ h₂
  · intro i j hij
    exact w_joint (hp i) (ho i) (hp j) (hlt i) (hlt j) (ht i).1 (hdir i j hij)
      hv hn hprim (hA i) (hA j) (hw i) (hw j) (he i) (he j)
  · intro i
    have hlt' : 4*normSq (A i) < normSq V := by
      rw [hA,hn]
      have hh := Nat.le_mul_of_pos_right (p i) (hp i).pos
      have hh' : 4*p i < n := by rw [← sq] at hh; have := hlt i; omega
      exact_mod_cast hh'
    exact w_proper (hp i) (ho i) hv hprim (hw i) (w_prim_u (hp i) (hA i)) (by rw [hA]) hlt'

theorem many {n : ℕ} (P : Fin 3 → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : Fin 5 → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) := by
  obtain ⟨X,hx,hN,hp,hz⟩ : ∃ X : ℍ[ℤ], X.re = 0 ∧ normSq X = (n:ℤ) ∧
      (∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1) ∧
      (∀ Y : ℍ[ℤ], Y.re = 0 → normSq Y = (n:ℤ) →
        (∃ a b c : ℤ, a*Y.imI + b*Y.imJ + c*Y.imK = 1) →
        (Y.imI = 0 ∨ Y.imJ = 0 ∨ Y.imK = 0) →
        (X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0)) := by
    by_cases h : ∃ Y : ℍ[ℤ], Y.re = 0 ∧ normSq Y = (n:ℤ) ∧
        (∃ a b c : ℤ, a*Y.imI + b*Y.imJ + c*Y.imK = 1) ∧
        (Y.imI = 0 ∨ Y.imJ = 0 ∨ Y.imK = 0)
    · obtain ⟨Y,hy,hN,hp,hz⟩ := h
      exact ⟨Y,hy,hN,hp,fun _ _ _ _ _ => hz⟩
    · exact ⟨V,hv,hn,hprim,fun Y hy hN hp hz => False.elim (h ⟨Y,hy,hN,hp,hz⟩)⟩
  obtain ⟨W,hW,he,_⟩ := w_fan (c:=5) (by decide) P hinj hs X hx hN hp hz
  exact ⟨W,hW,he⟩

theorem many_three {n : ℕ} (h3 : n%4 = 3) (P : Fin 2 → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : Fin 5 → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) := by
  obtain ⟨W,hW,he,hvW⟩ := w_fan (c:=4) (by decide) P hinj hs V hv hn hprim (by
    intro X hx hN _ hz
    obtain ⟨hi,hj,hk⟩ := no_zero_of_mod4_eq_three h3 hx hN
    tauto)
  let Y : Fin 5 → ℍ[ℤ] := Fin.cases V W
  refine ⟨Y,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hv,hn,hprim,no_zero_of_mod4_eq_three h3 hv hn⟩
    · simpa [Y] using hW j
  · intro i j
    induction j using Fin.cases with
    | zero => intro hij; omega
    | succ j =>
      induction i using Fin.cases with
      | zero => intro _; simpa [Y] using hvW j
      | succ i =>
        intro hij
        simpa [Y] using he i j (Fin.succ_lt_succ_iff.mp hij)

end WalkTheory

namespace WalkInd1

open Quaternion

private theorem th_prod (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK)
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ)
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI)
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re) :
    u*v = w*u := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> assumption

private theorem th_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

theorem th_sort (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
    ((x = a ∧ y = b ∧ z = c) ∨
     (x = a ∧ y = c ∧ z = b) ∨
     (x = b ∧ y = a ∧ z = c) ∨
     (x = b ∧ y = c ∧ z = a) ∨
     (x = c ∧ y = a ∧ z = b) ∨
     (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · refine ⟨x,y,z,h,k,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rcases le_total x z with l|l
    · refine ⟨x,z,y,l,k,by ring,?_⟩
      right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,x,y,l,h,by ring,?_⟩
      right; right; right; left; exact ⟨rfl,rfl,rfl⟩
  · rcases le_total x z with k|k
    · refine ⟨y,x,z,h,k,by ring,?_⟩
      right; right; left; exact ⟨rfl,rfl,rfl⟩
    rcases le_total y z with l|l
    · refine ⟨y,z,x,l,k,by ring,?_⟩
      right; right; right; right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,y,x,l,h,by ring,?_⟩
      right; right; right; right; right; exact ⟨rfl,rfl,rfl⟩

private theorem th_sign {x : ℤ} {a : ℕ} (h : x.natAbs = a) :
    x = (a:ℤ) ∨ x = -(a:ℤ) := by omega

set_option maxHeartbeats 2600000 in
theorem th_lift (a b c : ℕ) (x y z : ℤ)
    (h : (x.natAbs = a ∧ y.natAbs = b ∧ z.natAbs = c) ∨
     (x.natAbs = a ∧ y.natAbs = c ∧ z.natAbs = b) ∨
     (x.natAbs = b ∧ y.natAbs = a ∧ z.natAbs = c) ∨
     (x.natAbs = b ∧ y.natAbs = c ∧ z.natAbs = a) ∨
     (x.natAbs = c ∧ y.natAbs = a ∧ z.natAbs = b) ∨
     (x.natAbs = c ∧ y.natAbs = b ∧ z.natAbs = a)) :
    ∃ e : ℍ[ℤ], (normSq e = 1 ∨ normSq e = 2 ∨ normSq e = 4) ∧
      (e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = (show ℍ[ℤ] from ⟨0,a,b,c⟩) * e ∨
       e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = -((show ℍ[ℤ] from ⟨0,a,b,c⟩) * e)) := by
  rcases h with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;>
    rcases th_sign h with rfl|rfl <;> rcases th_sign k with rfl|rfl <;>
      rcases th_sign l with rfl|rfl
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)

theorem bezout3 {x y z : ℕ} (h : Nat.gcd x (Nat.gcd y z) = 1) :
    ∃ a b c : ℤ, a * (x : ℤ) + b * (y : ℤ) + c * (z : ℤ) = 1 := by
  have h1 := Nat.gcd_eq_gcd_ab x (Nat.gcd y z)
  have h2 := Nat.gcd_eq_gcd_ab y z
  rw [h] at h1
  refine ⟨Nat.gcdA x (Nat.gcd y z),
    Nat.gcdB x (Nat.gcd y z) * Nat.gcdA y z,
    Nat.gcdB x (Nat.gcd y z) * Nat.gcdB y z, ?_⟩
  push_cast at h1
  linear_combination -h1 - Nat.gcdB x (Nat.gcd y z) * h2

lemma gcd_one_of_bezout {x y z : ℤ}
    (h : ∃ a b c : ℤ, a * x + b * y + c * z = 1) :
    Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 := by
  obtain ⟨a, b, c, habc⟩ := h
  set d := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  have hdx : (d : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hdy : (d : ℤ) ∣ y := Int.ofNat_dvd_left.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hdz : (d : ℤ) ∣ z := Int.ofNat_dvd_left.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hd1 : (d : ℤ) ∣ 1 := by
    rw [← habc]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hdx a) (dvd_mul_of_dvd_right hdy b))
      (dvd_mul_of_dvd_right hdz c)
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd1)

private lemma sq_mod8_cases (x : ℤ) :
    (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have hsq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [sq, Int.mul_emod, ← sq]
  rcases h with h | h | h | h | h | h | h | h
  all_goals (rw [h] at hsq; omega)

private lemma halve_pow2 {V W F : ℍ[ℤ]}
    (hN : normSq F = 1 ∨ normSq F = 2 ∨ normSq F = 4 ∨ normSq F = 8 ∨ normSq F = 16)
    (hF : F * W = V * F) :
    ∃ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧ E * W = V * E := by
  have halve_eight : ∀ (G : ℍ[ℤ]), (normSq G = 8 ∨ normSq G = 16) → G * W = V * G →
      ∃ E : ℍ[ℤ], (normSq E = 2 ∨ normSq E = 4) ∧ E * W = V * E := by
    intro G hG hGW
    have h8 : normSq G % 8 = 0 := by rcases hG with h | h <;> omega
    rw [normSq_def'] at h8
    have c0 := sq_mod8_cases G.re
    have c1 := sq_mod8_cases G.imI
    have c2 := sq_mod8_cases G.imJ
    have c3 := sq_mod8_cases G.imK
    have hev : G.re % 2 = 0 ∧ G.imI % 2 = 0 ∧ G.imJ % 2 = 0 ∧ G.imK % 2 = 0 := by
      rcases c0 with ⟨h0, s0⟩ | ⟨h0, s0⟩ <;>
      rcases c1 with ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
      rcases c2 with ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
      rcases c3 with ⟨h3, s3⟩ | ⟨h3, s3⟩ <;> omega
    let E : ℍ[ℤ] := ⟨G.re / 2, G.imI / 2, G.imJ / 2, G.imK / 2⟩
    have hGE : G = (2 : ℤ) • E := by
      apply Quaternion.ext <;>
        simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] <;> simp [E] <;> omega
    rw [hGE, smul_mul_assoc, mul_smul_comm] at hGW
    have hEW : E * W = V * E := smul_right_injective _ (by decide : (2 : ℤ) ≠ 0) hGW
    rw [hGE, normSq_smul] at hG
    refine ⟨E, ?_, hEW⟩
    rcases hG with h | h <;> norm_num at h <;> omega
  rcases hN with h | h | h | h | h
  · exact ⟨F, Or.inl h, hF⟩
  · exact ⟨F, Or.inr (Or.inl h), hF⟩
  · exact ⟨F, Or.inr (Or.inr h), hF⟩
  · obtain ⟨E, hE | hE, hEW⟩ := halve_eight F (Or.inl h) hF
    · exact ⟨E, Or.inr (Or.inl hE), hEW⟩
    · exact ⟨E, Or.inr (Or.inr hE), hEW⟩
  · obtain ⟨E, hE | hE, hEW⟩ := halve_eight F (Or.inr h) hF
    · exact ⟨E, Or.inr (Or.inl hE), hEW⟩
    · exact ⟨E, Or.inr (Or.inr hE), hEW⟩

private lemma compose_same_orient {W1 W2 Vbase E1 E2 : ℍ[ℤ]}
    (hN1 : normSq E1 = 1 ∨ normSq E1 = 2 ∨ normSq E1 = 4)
    (hN2 : normSq E2 = 1 ∨ normSq E2 = 2 ∨ normSq E2 = 4)
    (h12 : (E1 * W1 = Vbase * E1 ∧ E2 * W2 = Vbase * E2) ∨
           (E1 * W1 = -(Vbase * E1) ∧ E2 * W2 = -(Vbase * E2))) :
    ∃ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧ E * W2 = W1 * E := by
  have hne1 : normSq E1 ≠ 0 := by rcases hN1 with h | h | h <;> omega
  have hstar_comm : ∀ (s : ℤ), E1 * W1 = s • (Vbase * E1) → W1 * star E1 = s • (star E1 * Vbase) := by
    intro s hs
    apply smul_right_injective _ hne1
    have hmul : star E1 * (E1 * W1) * star E1 = star E1 * (s • (Vbase * E1)) * star E1 := by
      rw [hs]
    have hmul_star : E1 * star E1 = Quaternion.coe (normSq E1) := by
      have := star_mul_self (star E1)
      rwa [star_star, normSq_star] at this
    rw [← mul_assoc (star E1) E1 W1, star_mul_self, coe_mul_eq_smul, smul_mul_assoc] at hmul
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc (star E1) (Vbase * E1),
      mul_assoc Vbase E1 (star E1), hmul_star, mul_coe_eq_smul,
      mul_smul_comm, smul_comm s (normSq E1)] at hmul
    exact hmul
  have hF : (star E1 * E2) * W2 = W1 * (star E1 * E2) := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs := hstar_comm 1 (by simpa using h1)
      simp only [one_smul] at hs
      calc (star E1 * E2) * W2 = star E1 * (E2 * W2) := by rw [mul_assoc]
        _ = star E1 * (Vbase * E2) := by rw [h2]
        _ = (star E1 * Vbase) * E2 := by rw [← mul_assoc]
        _ = (W1 * star E1) * E2 := by rw [hs]
        _ = W1 * (star E1 * E2) := by rw [mul_assoc]
    · have hs := hstar_comm (-1) (by simpa using h1)
      simp only [neg_smul, one_smul] at hs
      calc (star E1 * E2) * W2 = star E1 * (E2 * W2) := by rw [mul_assoc]
        _ = star E1 * (-(Vbase * E2)) := by rw [h2]
        _ = (-(star E1 * Vbase)) * E2 := by rw [mul_neg, neg_mul, ← mul_assoc]
        _ = (W1 * star E1) * E2 := by rw [hs]
        _ = W1 * (star E1 * E2) := by rw [mul_assoc]
  have hNF : normSq (star E1 * E2) = 1 ∨ normSq (star E1 * E2) = 2 ∨
      normSq (star E1 * E2) = 4 ∨ normSq (star E1 * E2) = 8 ∨ normSq (star E1 * E2) = 16 := by
    rw [map_mul, normSq_star]
    rcases hN1 with h1 | h1 | h1 <;> rcases hN2 with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
  exact halve_pow2 hNF hF

private lemma zero_reverser {V : ℍ[ℤ]} (hv : V.re = 0)
    (hz : V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E * V = -(V * E) := by
  rcases hz with h | h | h
  · refine ⟨⟨0, 1, 0, 0⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 1, 0⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 0, 1⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)

private lemma no_zero_of_mod4_eq_three {n : ℕ} (h4 : n % 4 = 3)
    {V : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n : ℤ)) :
    V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0 := by
  have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have := sq_mod8_cases x
    omega
  rw [normSq_def', hv] at hn
  have h1 := hsq4 V.imI; have h2 := hsq4 V.imJ; have h3 := hsq4 V.imK
  refine ⟨?_, ?_, ?_⟩ <;> (intro h0; rw [h0] at hn; omega)

private lemma exists_two_of_encard_eq_one {α : Type*} {S : Set α} (h : S.encard = 1) :
    ∃ t1 t2 : α, t1 ∈ S ∧ ∀ t ∈ S, t = t1 ∨ t = t2 := by
  obtain ⟨t1, rfl⟩ := Set.encard_eq_one.mp h
  exact ⟨t1, t1, Set.mem_singleton t1, fun t ht => Or.inl (Set.mem_singleton_iff.mp ht)⟩

private lemma pigeonhole_4 (cls : Fin 5 → Fin 4) :
    ∃ i j : Fin 5, i < j ∧ cls i = cls j := by
  have hlt : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by decide
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cls hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

private lemma pigeonhole_7 (isZero : Fin 7 → Prop) [DecidablePred isZero] (cls : Fin 7 → Fin 4) :
    (∃ i j : Fin 7, i < j ∧ ¬ isZero i ∧ ¬ isZero j ∧ cls i = cls j) ∨
    (∃ i j : Fin 7, i < j ∧ 2 * (j.val - i.val) ≤ 6 ∧ isZero i ∧ isZero j) := by
  let P : Finset (Fin 7) := Finset.univ.filter (fun i => ¬ isZero i)
  let Z : Finset (Fin 7) := Finset.univ.filter (fun i => isZero i)
  have htot : Z.card + P.card = 7 := by
    have hdisj : Disjoint Z P := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : Z ∪ P = Finset.univ := by
      ext i; simp only [Z, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => Classical.em (isZero i)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  by_cases hP : 4 < P.card
  · left
    have hcard : (Finset.univ : Finset (Fin 4)).card < P.card := by simpa using hP
    obtain ⟨i, hi, j, hj, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hi, hj, heq⟩
    · exact ⟨j, i, h, hj, hi, heq.symm⟩
  · right
    have hZ : 2 < Z.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hZ
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have hpair : ∀ x y z : Fin 7, x < y → y < z → isZero x → isZero y → isZero z →
        ∃ i j : Fin 7, i < j ∧ 2 * (j.val - i.val) ≤ 6 ∧ isZero i ∧ isZero j := by
      intro x y z hxy hyz hx hy hz
      by_cases h1 : 2 * (y.val - x.val) ≤ 6
      · exact ⟨x, y, hxy, h1, hx, hy⟩
      · exact ⟨y, z, hyz, by have := x.isLt; have := y.isLt; have := z.isLt; have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega, hy, hz⟩
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact hpair a b c h1 h2 ha hb hc
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · exact hpair a c b h3 h2 ha hc hb
        · exact hpair c a b h3 h1 hc ha hb
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · exact hpair b a c h1 h2 hb ha hc
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact hpair b c a h3 h2 hb hc ha
        · exact hpair c b a h3 h1 hc hb ha

private lemma classify_pos2 {n : ℕ} {t1 t2 : ℕ × ℕ × ℕ}
    (hall : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2)
    {W : ℍ[ℤ]} (hre : W.re = 0) (hnorm : normSq W = (n : ℤ))
    (hprim : ∃ a b c : ℤ, a * W.imI + b * W.imJ + c * W.imK = 1)
    (hnz : W.imI ≠ 0 ∧ W.imJ ≠ 0 ∧ W.imK ≠ 0) :
    ∃ (c : Fin 4) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E))) := by
  have hsum : W.imI.natAbs ^ 2 + W.imJ.natAbs ^ 2 + W.imK.natAbs ^ 2 = n := by
    rw [normSq_def', hre] at hnorm
    have hZ : (W.imI.natAbs : ℤ) ^ 2 + (W.imJ.natAbs : ℤ) ^ 2 + (W.imK.natAbs : ℤ) ^ 2 = (n : ℤ) := by
      simp only [Int.natCast_natAbs, sq_abs]
      simpa using hnorm
    exact_mod_cast hZ
  have hgcd_raw : Nat.gcd W.imI.natAbs (Nat.gcd W.imJ.natAbs W.imK.natAbs) = 1 :=
    gcd_one_of_bezout hprim
  obtain ⟨a, b, c, hab, hbc, hsq, hperm⟩ := th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  have hpos_a : 0 < a := by
    have h1 : 0 < W.imI.natAbs := Int.natAbs_pos.mpr hnz.1
    have h2 : 0 < W.imJ.natAbs := Int.natAbs_pos.mpr hnz.2.1
    have h3 : 0 < W.imK.natAbs := Int.natAbs_pos.mpr hnz.2.2
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hgcd_abc : Nat.gcd a (Nat.gcd b c) = 1 := by
    have hperm_gcd : ∀ x y z : ℕ, Nat.gcd x (Nat.gcd y z) = 1 →
        Nat.gcd x (Nat.gcd z y) = 1 ∧ Nat.gcd y (Nat.gcd x z) = 1 ∧
        Nat.gcd y (Nat.gcd z x) = 1 ∧ Nat.gcd z (Nat.gcd x y) = 1 ∧
        Nat.gcd z (Nat.gcd y x) = 1 := by
      intro x y z h
      refine ⟨by rwa [Nat.gcd_comm z y], by rwa [Nat.gcd_left_comm],
        by rw [Nat.gcd_comm z x, Nat.gcd_left_comm]; exact h,
        by rw [Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h,
        by rw [Nat.gcd_comm y x, Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h⟩
    have hp := hperm_gcd _ _ _ hgcd_raw
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hgcd_raw
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.2
  have hmem := hall (a, b, c) ⟨hpos_a, hab, hbc, hsq.trans hsum, hgcd_abc⟩
  obtain ⟨E, hEN, hEW⟩ := th_lift a b c W.imI W.imJ W.imK hperm
  have hW_eq : W = (show ℍ[ℤ] from ⟨0, W.imI, W.imJ, W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hre | rfl
  rw [← hW_eq] at hEW
  rcases hmem with heq | heq
  · have h1 : a = t1.1 := congrArg Prod.fst heq
    have h2 : b = t1.2.1 := congrArg (fun p => p.2.1) heq
    have h3 : c = t1.2.2 := congrArg (fun p => p.2.2) heq
    rw [h1, h2, h3] at hEW
    rcases hEW with hpos | hneg
    · exact ⟨0, E, hEN, Or.inl ⟨rfl, hpos⟩⟩
    · exact ⟨1, E, hEN, Or.inr (Or.inl ⟨rfl, hneg⟩)⟩
  · have h1 : a = t2.1 := congrArg Prod.fst heq
    have h2 : b = t2.2.1 := congrArg (fun p => p.2.1) heq
    have h3 : c = t2.2.2 := congrArg (fun p => p.2.2) heq
    rw [h1, h2, h3] at hEW
    rcases hEW with hpos | hneg
    · exact ⟨2, E, hEN, Or.inr (Or.inr (Or.inl ⟨rfl, hpos⟩))⟩
    · exact ⟨3, E, hEN, Or.inr (Or.inr (Or.inr ⟨rfl, hneg⟩))⟩

theorem init_of_encard_eq_one {n : ℕ} {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 1) :
    ∃ V : ℍ[ℤ], V.re = 0 ∧ normSq V = (n : ℤ) ∧
      ∃ a b c : ℤ, a * V.imI + b * V.imJ + c * V.imK = 1 := by
  obtain ⟨t1, -, ht1, -⟩ := exists_two_of_encard_eq_one hcard
  obtain ⟨-, -, -, hsum, hgcd⟩ := (hSdef t1).mp ht1
  let V : ℍ[ℤ] := ⟨0, t1.1, t1.2.1, t1.2.2⟩
  refine ⟨V, rfl, ?_, bezout3 hgcd⟩
  have hZ : (t1.1 : ℤ) ^ 2 + (t1.2.1 : ℤ) ^ 2 + (t1.2.2 : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum
  change normSq V = (n : ℤ)
  rw [normSq_def']
  simpa [V] using hZ

theorem contra_five_pos {n : ℕ}
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 1)
    (W : Fin 5 → ℍ[ℤ])
    (hW : ∀ i : Fin 5, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      (∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1) ∧
      (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0)
    (hno_trans : ∀ i j : Fin 5, i < j →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E) :
    False := by
  obtain ⟨t1, t2, -, hall⟩ := exists_two_of_encard_eq_one hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 := fun t ht => hall t ((hSdef t).mpr ht)
  have hex : ∀ i : Fin 5, ∃ (c : Fin 4) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E))) := by
    intro i
    obtain ⟨hre, hnorm, hprim, hnz1, hnz2, hnz3⟩ := hW i
    exact classify_pos2 hall' hre hnorm hprim ⟨hnz1, hnz2, hnz3⟩
  choose cls E hEN hEW using hex
  obtain ⟨i, j, hij, heq⟩ := pigeonhole_4 cls
  have hi := hEW i; have hj := hEW j
  rw [heq] at hi
  rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
  all_goals (
    rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
    all_goals first
      | (rw [h0] at h1; exact absurd h1 (by decide))
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inl ⟨hi, hj⟩);
         exact hno_trans i j hij E' hE'N hE'W)
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inr ⟨hi, hj⟩);
         exact hno_trans i j hij E' hE'N hE'W))

theorem contra_from_walk_four {n : ℕ} (h4 : n % 4 = 3)
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 1)
    (W : ℕ → ℍ[ℤ])
    (hW : ∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      ∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1)
    (hno_trans : ∀ i j : ℕ, i < j → j ≤ 4 →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E) :
    False := by
  obtain ⟨t1, t2, -, hall⟩ := exists_two_of_encard_eq_one hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 := fun t ht => hall t ((hSdef t).mpr ht)
  have hex : ∀ i : Fin 5, ∃ (c : Fin 4) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E))) := by
    intro i
    obtain ⟨hre, hnorm, hprim⟩ := hW i.val
    exact classify_pos2 hall' hre hnorm hprim (no_zero_of_mod4_eq_three h4 hre hnorm)
  choose cls E hEN hEW using hex
  obtain ⟨i, j, hij, heq⟩ := pigeonhole_4 cls
  have hi := hEW i; have hj := hEW j
  rw [heq] at hi
  rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
  all_goals (
    rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
    all_goals first
      | (rw [h0] at h1; exact absurd h1 (by decide))
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inl ⟨hi, hj⟩);
         exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W)
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inr ⟨hi, hj⟩);
         exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W))

theorem contra_from_walk_six_rev {n : ℕ}
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 1)
    (W : ℕ → ℍ[ℤ])
    (hW : ∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      ∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1)
    (hno_trans : ∀ i j : ℕ, i < j → j ≤ 6 →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E)
    (hno_rev : ∀ i j : ℕ, i < j → j ≤ 6 → 2 * (j - i) ≤ 6 →
      ∀ E F : ℍ[ℤ], normSq E = 1 → normSq F = 1 →
        E * W i = -(W i * E) → F * W j ≠ -(W j * F)) :
    False := by
  classical
  obtain ⟨t1, t2, -, hall⟩ := exists_two_of_encard_eq_one hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 := fun t ht => hall t ((hSdef t).mpr ht)
  let isZero : Fin 7 → Prop := fun i => (W i.val).imI = 0 ∨ (W i.val).imJ = 0 ∨ (W i.val).imK = 0
  have hex : ∀ i : Fin 7, ∃ (c : Fin 4) (E : ℍ[ℤ]),
      ¬ isZero i →
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E))) := by
    intro i
    by_cases hz : isZero i
    · exact ⟨0, 1, fun hnz => absurd hz hnz⟩
    · obtain ⟨hre, hnorm, hprim⟩ := hW i.val
      have hnz : (W i.val).imI ≠ 0 ∧ (W i.val).imJ ≠ 0 ∧ (W i.val).imK ≠ 0 := by
        dsimp only [isZero] at hz; tauto
      obtain ⟨c, E, hEN, hEW⟩ := classify_pos2 hall' hre hnorm hprim hnz
      exact ⟨c, E, fun _ => ⟨hEN, hEW⟩⟩
  choose cls E hEprop using hex
  rcases pigeonhole_7 isZero cls with ⟨i, j, hij, hnzi, hnzj, heq⟩ | ⟨i, j, hij, hdist, hzi, hzj⟩
  · obtain ⟨hENi, hi⟩ := hEprop i hnzi
    obtain ⟨hENj, hj⟩ := hEprop j hnzj
    rw [heq] at hi
    rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
    all_goals (
      rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
      all_goals first
        | (rw [h0] at h1; exact absurd h1 (by decide))
        | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient hENi hENj (Or.inl ⟨hi, hj⟩);
           exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W)
        | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient hENi hENj (Or.inr ⟨hi, hj⟩);
           exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W))
  · obtain ⟨Ei, hEiN, hEiW⟩ := zero_reverser (hW i.val).1 hzi
    obtain ⟨Ej, hEjN, hEjW⟩ := zero_reverser (hW j.val).1 hzj
    exact hno_rev i.val j.val hij (by omega) hdist Ei Ej hEiN hEjN hEiW hEjW

end WalkInd1

namespace GcdTheory

private theorem pivot {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = (p:ℤ) ∧ ¬ (p:ℤ) ∣ a^2+b^2-c^2-d^2 := by
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares p
  have pick : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=p ∧ 0 < x^2+y^2 ∧ x^2+y^2 < p := by
    have ns (v : ℕ) : v^2 ≠ p := by
      intro h
      have hv := hp.dvd_of_dvd_pow (n:=2) (m:=v) (by rw [h])
      have hle := Nat.le_of_dvd (show 0 < v by nlinarith) hv
      nlinarith
    by_cases hab : 0 < a^2+b^2 ∧ a^2+b^2 < p
    · exact ⟨a,b,c,d,hs,hab⟩
    exact ⟨a,c,b,d,by omega,by have := ns b; have := ns d; omega,
      by have := ns a; have := ns c; omega⟩
  obtain ⟨x,y,z,w,he,hl,hr⟩ := pick
  have he' : (x:ℤ)^2+y^2+z^2+w^2=p := by exact_mod_cast he
  refine ⟨x,y,z,w,he',?_⟩
  intro hd
  have hd2 : (p:ℤ) ∣ 2*((x:ℤ)^2+y^2) := by
    rw [show 2*((x:ℤ)^2+y^2) = ((x:ℤ)^2+y^2-z^2-w^2)+p by linear_combination he']
    exact dvd_add hd (dvd_refl (p:ℤ))
  have hd3 : p ∣ 2*(x^2+y^2) := by exact_mod_cast hd2
  rcases hp.dvd_mul.mp hd3 with h|h
  · exact (not_le.mpr ho) (Nat.le_of_dvd (by decide) h)
  exact (not_le.mpr hr) (Nat.le_of_dvd hl h)

private theorem row_aux {p a b c x y z : ℤ} (hp : p ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : a^2+b^2+c^2 = p^2)
    (ha : p ∣ a) (hb : p ∣ b) (hc : p ∣ c) : a*x+b*y+c*z ≠ 0 := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hc
  have h : i^2+j^2+k^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination hs
  have aux (u : ℤ) (hu : u ≠ 0) : 1 ≤ u^2 := by
    rcases lt_or_gt_of_ne hu with hh|hh <;> nlinarith
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have hk : k ≠ 0 := by intro h0; simp [hi,hj,h0] at h
      simp [hi,hj,hk,hp,hz]
    have hk : k = 0 := by nlinarith [aux j hj]
    simp [hi,hk,hj,hp,hy]
  have hj : j = 0 := by nlinarith [aux i hi, sq_nonneg k]
  have hk : k = 0 := by nlinarith [aux i hi, sq_nonneg j]
  simp [hi,hj,hk,hp,hx]

private theorem row {p a b c d e f x y z : ℤ} (hp : Prime p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : ¬ p ∣ a) (hw : ¬ p ∣ a*x+b*y+c*z)
    (hs : d^2+e^2+f^2 = p^2) (hm : p ∣ a*e-b*d) (hn : p ∣ a*f-c*d) :
    d*x+e*y+f*z ≠ 0 := by
  intro he
  have hd : p ∣ d := by
    apply (hp.dvd_or_dvd (a:=d) (b:=a*x+b*y+c*z) ?_).resolve_right hw
    convert dvd_sub (dvd_mul_of_dvd_right (show p ∣ d*x+e*y+f*z by rw [he]; exact dvd_zero _) a)
      (dvd_add (dvd_mul_of_dvd_left hm y) (dvd_mul_of_dvd_left hn z)) using 1
    ring
  have h1 : p ∣ a*e := (dvd_sub_left (dvd_mul_of_dvd_right hd b)).mp hm
  have h2 : p ∣ a*f := (dvd_sub_left (dvd_mul_of_dvd_right hd c)).mp hn
  exact row_aux hp.ne_zero hx hy hz hs hd ((hp.dvd_or_dvd h1).resolve_left ha)
    ((hp.dvd_or_dvd h2).resolve_left ha) he

private theorem rotate {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (x y z : ℤ) (hx : ¬ (p:ℤ) ∣ x) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ u v w : ℤ, ¬ (p:ℤ) ∣ u ∧ v ≠ 0 ∧ w ≠ 0 ∧
      u^2+v^2+w^2 = (p:ℤ)^2*(x^2+y^2+z^2) := by
  obtain ⟨a,b,c,d,hp',ha⟩ := pivot hp ho
  have pr := Nat.prime_iff_prime_int.mp hp
  let A := a^2+b^2-c^2-d^2
  let B := 2*(b*c-a*d)
  let C := 2*(b*d+a*c)
  let D := 2*(b*c+a*d)
  let E := a^2-b^2+c^2-d^2
  let F := 2*(c*d-a*b)
  let G := 2*(b*d-a*c)
  let H := 2*(c*d+a*b)
  let I := a^2-b^2-c^2+d^2
  have pick : ∃ t : ℤ, t^2=x^2 ∧ ¬ (p:ℤ) ∣ A*t+B*y+C*z := by
    by_cases h : (p:ℤ) ∣ A*x+B*y+C*z
    · refine ⟨-x, by ring, ?_⟩
      intro h'
      have ht : (p:ℤ) ∣ 2*(A*x) := by
        rw [show 2*(A*x) = (A*x+B*y+C*z)-(A*(-x)+B*y+C*z) by ring]
        exact dvd_sub h h'
      have h2 : ¬ (p:ℤ) ∣ 2 := by
        intro he
        have hn : p ∣ 2 := by exact_mod_cast he
        exact (not_le.mpr ho) (Nat.le_of_dvd (by decide) hn)
      exact hx ((pr.dvd_or_dvd ((pr.dvd_or_dvd ht).resolve_left h2)).resolve_left ha)
    exact ⟨x,rfl,h⟩
  obtain ⟨t,ht,hw⟩ := pick
  have ht0 : t ≠ 0 := by
    intro he
    have : x = 0 := by nlinarith
    exact hx (this ▸ dvd_zero _)
  refine ⟨A*t+B*y+C*z,D*t+E*y+F*z,G*t+H*y+I*z,hw,?_,?_,?_⟩
  · refine row pr ht0 hy hz ha hw ?_ ?_ ?_
    · rw [← hp']; dsimp [D,E,F]; ring
    · exact ⟨I, by rw [← hp']; dsimp [A,E,B,D,I]; ring⟩
    · exact ⟨-H, by rw [← hp']; dsimp [A,F,C,D,H]; ring⟩
  · refine row pr ht0 hy hz ha hw ?_ ?_ ?_
    · rw [← hp']; dsimp [G,H,I]; ring
    · exact ⟨-F, by rw [← hp']; dsimp [A,H,B,G,F]; ring⟩
    · exact ⟨E, by rw [← hp']; dsimp [A,I,C,G,E]; ring⟩
  rw [← hp', ← ht]
  dsimp [A,B,C,D,E,F,G,H,I]
  ring

private theorem lift_three {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z)) :
    ∃ u v w : ℕ, ¬ p ∣ u ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      u^2+v^2+w^2 = p^2*(x^2+y^2+z^2) := by
  have work (a b c : ℕ) (ha : ¬ p ∣ a) (hb : 0 < b) (hc : 0 < c)
      (he : a^2+b^2+c^2 = x^2+y^2+z^2) :
      ∃ u v w : ℕ, ¬ p ∣ u ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
        u^2+v^2+w^2 = p^2*(x^2+y^2+z^2) := by
    obtain ⟨u,v,w,hu,hv,hw,eq⟩ := rotate hp ho a b c
      (by exact_mod_cast ha) (by omega) (by omega)
    have hpu : ¬ p ∣ u.natAbs := by
      intro hd
      exact hu (Int.natAbs_dvd_natAbs.mp (by simpa using hd : (p:ℤ).natAbs ∣ u.natAbs))
    have hu0 : 0 < u.natAbs := Nat.pos_of_ne_zero fun e => hpu (e.symm ▸ dvd_zero _)
    refine ⟨_,_,_,hpu,hu0,Int.natAbs_pos.mpr hv,Int.natAbs_pos.mpr hw,?_⟩
    rw [← he]
    zify
    simpa only [sq_abs] using eq
  by_cases h1 : p ∣ x
  · by_cases h2 : p ∣ y
    · exact work z x y (fun h3 => h ⟨h1,h2,h3⟩) hx hy (by ring)
    exact work y x z h2 hx hz (by ring)
  exact work x y z h1 hy hz rfl

private theorem alternative {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : ¬ 4 ∣ a^2+b^2+c^2) (hg : a.gcd (b.gcd c) ≠ 1) :
    ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      u^2+v^2+w^2 = a^2+b^2+c^2 ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
  let g := a.gcd (b.gcd c)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hg
  have ga : g ∣ a := Nat.gcd_dvd_left _ _
  have gb : g ∣ b := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have gc : g ∣ c := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have ho : 2 < p := by
    rcases hp.two_le.eq_or_lt with h|h
    · subst p
      apply False.elim
      apply hf
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd (dvd_trans hpg ga) 2)
        (pow_dvd_pow_of_dvd (dvd_trans hpg gb) 2)) (pow_dvd_pow_of_dvd (dvd_trans hpg gc) 2)
    exact h
  obtain ⟨x,he⟩ := ga
  obtain ⟨y,hf⟩ := gb
  obtain ⟨z,hi⟩ := gc
  obtain ⟨r,hr⟩ := hpg
  have hr' : g = p*r := hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hr'; omega)
  have h : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
    rintro ⟨u,v,w⟩
    have hdiv : g*p ∣ g := Nat.dvd_gcd
      (he.symm ▸ Nat.mul_dvd_mul_left g u : g*p ∣ a)
      (Nat.dvd_gcd (hf.symm ▸ Nat.mul_dvd_mul_left g v : g*p ∣ b)
        (hi.symm ▸ Nat.mul_dvd_mul_left g w : g*p ∣ c))
    have hle := Nat.le_of_dvd hg0 hdiv
    nlinarith
  obtain ⟨u,v,w,hu,hu0,hv0,hw0,hs⟩ := lift_three hp ho x y z
    (by by_contra! h; rw [he,show x=0 by omega,mul_zero] at ha; omega)
    (by by_contra! h; rw [hf,show y=0 by omega,mul_zero] at hb; omega)
    (by by_contra! h; rw [hi,show z=0 by omega,mul_zero] at hc; omega) h
  have hne (t : ℕ) : r*u ≠ g*t := by
    rw [hr', mul_comm p r,mul_assoc]
    exact fun h => hu ⟨t,Nat.eq_of_mul_eq_mul_left hr0 h⟩
  rw [he,hf,hi]
  refine ⟨r*u,r*v,r*w,mul_pos hr0 hu0,mul_pos hr0 hv0,mul_pos hr0 hw0,
    ?_,hne _,hne _,hne _⟩
  rw [hr']
  linear_combination r^2 * hs

open OMA.S_oeis_a094740

theorem primitive {n : ℕ} (ht : n ∈ terms) : Prim223732.IsTerm n := by
  obtain ⟨h4,hcard⟩ := ht
  let S := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n))
  change S.card = 1 at hcard
  obtain ⟨⟨a,b,c⟩,he⟩ := Finset.card_eq_one.mp hcard
  have mem (x y z : ℕ) : (x,y,z) ∈ S ↔
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2=n := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have := Nat.le_self_pow (a:=z) (show 2 ≠ 0 by decide)
    omega
  obtain ⟨ha,hab,hbc,hs⟩ := (mem a b c).mp (by rw [he]; simp)
  have hg : a.gcd (b.gcd c) = 1 := by
    by_contra hn
    obtain ⟨u,v,w,hu,hv,hw,heq,hn1,hn2,hn3⟩ :=
      alternative ha (by omega : 0 < b) (by omega : 0 < c) (hs.symm ▸ h4) hn
    obtain ⟨i,j,k,hij,hjk,hijk,hp⟩ := WalkInd1.th_sort u v w
    have hi : 0 < i := by rcases hp with h|h|h|h|h|h <;> omega
    have hmem := (mem i j k).mpr ⟨hi,hij,hjk,hijk.trans (heq.trans hs)⟩
    rw [he,Finset.mem_singleton] at hmem
    simp only [Prod.mk.injEq] at hmem
    rcases hp with h|h|h|h|h|h <;> omega
  have eq : Prim223732.reps n = {(a,b,c)} := by
    ext ⟨i,j,k⟩
    constructor
    · intro h
      obtain ⟨h1,h2,h3,h4',_⟩ := h
      have hh := (mem i j k).mpr ⟨h1,h2,h3,h4'⟩
      rw [he,Finset.mem_singleton] at hh
      exact hh
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      exact ⟨ha,hab,hbc,hs,hg⟩
  exact ⟨Nat.pos_of_ne_zero (fun e => h4 (e.symm ▸ dvd_zero _)), by rw [eq, Set.encard_singleton]⟩

end GcdTheory

namespace PackingTheory223732
open Quaternion Prim223732 WalkTheory

-- For each terminal sorted triple there are two orientation classes.
private def oriented {n : ℕ} (j : (reps n) × Bool) : ℍ[ℤ] :=
  let t := j.1.val
  let V : ℍ[ℤ] := ⟨0,t.1,t.2.1,t.2.2⟩
  if j.2 then -V else V

private lemma terminal {n : ℕ}
    {W : ℍ[ℤ]} (hre : W.re = 0) (hnorm : normSq W = (n : ℤ))
    (hprim : ∃ a b c : ℤ, a * W.imI + b * W.imJ + c * W.imK = 1)
    (hnz : W.imI ≠ 0 ∧ W.imJ ≠ 0 ∧ W.imK ≠ 0) :
    ∃ (j : (reps n) × Bool) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧ E*W = oriented j * E := by
  have hsum : W.imI.natAbs ^ 2 + W.imJ.natAbs ^ 2 + W.imK.natAbs ^ 2 = n := by
    rw [normSq_def', hre] at hnorm
    have hZ : (W.imI.natAbs : ℤ) ^ 2 + (W.imJ.natAbs : ℤ) ^ 2 + (W.imK.natAbs : ℤ) ^ 2 = (n : ℤ) := by
      simp only [Int.natCast_natAbs, sq_abs]
      simpa using hnorm
    exact_mod_cast hZ
  have hgcd_raw : Nat.gcd W.imI.natAbs (Nat.gcd W.imJ.natAbs W.imK.natAbs) = 1 :=
    WalkInd1.gcd_one_of_bezout hprim
  obtain ⟨a, b, c, hab, hbc, hsq, hperm⟩ := WalkInd1.th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  have hpos_a : 0 < a := by
    have h1 : 0 < W.imI.natAbs := Int.natAbs_pos.mpr hnz.1
    have h2 : 0 < W.imJ.natAbs := Int.natAbs_pos.mpr hnz.2.1
    have h3 : 0 < W.imK.natAbs := Int.natAbs_pos.mpr hnz.2.2
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hgcd_abc : Nat.gcd a (Nat.gcd b c) = 1 := by
    have hperm_gcd : ∀ x y z : ℕ, Nat.gcd x (Nat.gcd y z) = 1 →
        Nat.gcd x (Nat.gcd z y) = 1 ∧ Nat.gcd y (Nat.gcd x z) = 1 ∧
        Nat.gcd y (Nat.gcd z x) = 1 ∧ Nat.gcd z (Nat.gcd x y) = 1 ∧
        Nat.gcd z (Nat.gcd y x) = 1 := by
      intro x y z h
      refine ⟨by rwa [Nat.gcd_comm z y], by rwa [Nat.gcd_left_comm],
        by rw [Nat.gcd_comm z x, Nat.gcd_left_comm]; exact h,
        by rw [Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h,
        by rw [Nat.gcd_comm y x, Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h⟩
    have hp := hperm_gcd _ _ _ hgcd_raw
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hgcd_raw
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.2
  have hmem : (a,b,c) ∈ reps n := ⟨hpos_a, hab, hbc, hsq.trans hsum, hgcd_abc⟩
  obtain ⟨E, hEN, hEW⟩ := WalkInd1.th_lift a b c W.imI W.imJ W.imK hperm
  have hW_eq : W = (show ℍ[ℤ] from ⟨0, W.imI, W.imJ, W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hre | rfl
  rw [← hW_eq] at hEW
  rcases hEW with h | h
  · exact ⟨(⟨(a,b,c), hmem⟩, false), E, hEN, h⟩
  · exact ⟨(⟨(a,b,c), hmem⟩, true), E, hEN, h.trans (neg_mul _ _).symm⟩

private theorem th_nd {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℤ}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) : ¬ (p:ℤ) ∣ k := by
  have ht : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have he := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  rcases hk with rfl|rfl|rfl
  · intro h; exact ht (dvd_trans h (one_dvd _))
  · exact ht
  · intro h; exact ht (he.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by norm_num; exact h))

private theorem th_not_sq {p : ℕ} (hp : p.Prime) {k a : ℤ}
    (h : ¬ (p:ℤ) ∣ k) : a^2 ≠ k*p := by
  intro he
  have ht := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  obtain ⟨b,hb⟩ := ht.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he]; exact dvd_mul_left _ _)
  apply h
  use b^2
  apply mul_left_cancel₀ ht.ne_zero
  rw [mul_comm (p:ℤ) k, ← he, hb]
  ring

private theorem ax_coord {V q : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) : q = Quaternion.coe q.re +
        (a*q.imI + b*q.imJ + c*q.imK) • V := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  apply Quaternion.ext
  · simp [hv]
  · simpa using hx
  · simpa using hy
  · simpa using hz

private theorem ax_pair {V u v : ℍ[ℤ]} (hv : V.re=0)
    {e : ℤ} (hu : u*V = e • (V*u)) (hw : v*V = e • (V*v)) :
    star u*v*V = V*(star u*v) := by
  have h := congrArg star hu
  rw [star_mul,Quaternion.star_eq_neg.mpr hv,neg_mul,Quaternion.star_smul,star_mul,
    Quaternion.star_eq_neg.mpr hv,mul_neg,smul_neg,neg_inj] at h
  rw [mul_assoc,hw,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← h,mul_assoc]

private theorem ax_norm {V q : ℍ[ℤ]} (hv : V.re=0)
    {x y : ℤ} (he : q = Quaternion.coe x + y • V) :
    normSq q = x^2 + normSq V*y^2 := by
  rw [he,normSq_def',normSq_def',hv]
  simp [hv]
  ring

private theorem ax_det {V q r : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    {x y z w : ℤ} (hq : q = Quaternion.coe x + y • V) (hr : r = Quaternion.coe z + w • V) :
    a*(star q*r).imI + b*(star q*r).imJ + c*(star q*r).imK = x*w-y*z := by
  rw [hq,hr]
  simp only [imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_add,imI_add,imJ_add,imK_add,re_coe,imI_coe,imJ_coe,imK_coe,re_smul,
    imI_smul,imJ_smul,imK_smul,smul_eq_mul,hv]
  linear_combination (x*w-y*z)*hab

private theorem ax_distinct {p q : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hq : q.Prime) (hne : p≠q)
    {u v : ℍ[ℤ]}
    (hu : normSq u=p ∨ normSq u=2*(p:ℤ) ∨ normSq u=4*(p:ℤ))
    (hw : normSq v=q ∨ normSq v=2*(q:ℤ) ∨ normSq v=4*(q:ℤ))
    (x : ℤ) : star u*v ≠ Quaternion.coe x := by
  intro he
  have hf := congrArg normSq he
  rw [map_mul,normSq_star,normSq_coe] at hf
  have hd : ¬ (p:ℤ) ∣ q := by
    intro h
    exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast h) |>.resolve_left hp.ne_one)
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2 := th_nd (k:=2) hp (by omega) (by simp)
  have h4 := th_nd (k:=4) hp (by omega) (by simp)
  have hn : ¬ (p:ℤ) ∣ normSq v := by
    rcases hw with h|h|h <;> rw [h]
    · exact hd
    · exact hpr.not_dvd_mul h2 hd
    · exact hpr.not_dvd_mul h4 hd
  rcases hu with h|h|h <;> rw [h] at hf
  · exact th_not_sq (a:=x) hp hn (by rw [← hf,mul_comm])
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h2 hn) (by rw [← hf]; ring)
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h4 hn) (by rw [← hf]; ring)

private theorem return_norm {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {V W Q z : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : W*Q = t • Q + (p:ℤ) • z) (h0 : normSq Q ≠ 0)
    (hn : 1 < normSq V) (E F : ℍ[ℤ]) (hE : normSq E = 1)
    (hF : normSq F = 1) (h₁ : E * V = -(V * E)) (h₂ : F * W = -(W * F))
    (hNQ : normSq Q = (p:ℤ)) (hroot : (p:ℤ) ∣ t^2 + normSq V) :
    ∃ a b : ℤ, a^2 + normSq V*b^2 = (p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ a := by
  have hf : W*F = -(F*W) := by rw [h₂,neg_neg]
  have hB : normSq (F*Q*E) = normSq Q := by rw [map_mul,map_mul,hE,hF,one_mul,mul_one]
  have hw : W*(F*Q*E) = F*Q*E*V := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,hpath,
      ← mul_assoc F Q V,neg_mul,mul_assoc (F*Q) E V,h₁,mul_neg,mul_assoc]
  have hh : W*(F*Q*E) = -(t • (F*Q*E)) + (p:ℤ) • (-(F*z*E)) := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,he,mul_add,
      mul_smul_comm,mul_smul_comm,neg_mul,add_mul,smul_mul_assoc,smul_mul_assoc,neg_add,smul_neg]
  let B := F*Q*E
  have hpath' : W*B = B*V := hw
  have hN : normSq B = normSq Q := hB
  have hqw : star Q*W = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0)
    rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : star Q*B*V = V*(star Q*B) := by
    rw [mul_assoc,← hpath',← mul_assoc,hqw,mul_assoc]
  have hbn : normSq (star Q*B) = normSq Q^2 := by rw [map_mul,normSq_star,hN,sq]
  obtain ⟨l,m,r,hbez⟩ := hprim
  let a := (star Q*B).re
  let b := l*(star Q*B).imI+m*(star Q*B).imJ+r*(star Q*B).imK
  have hc' : star Q*B = Quaternion.coe a + b • V := ax_coord hv hbez hc
  have hn' := (ax_norm hv hc').symm.trans hbn
  rw [hNQ] at hn'
  refine ⟨a,b,hn',?_⟩
  intro ha
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hdiv : (p:ℤ)^2 ∣ normSq V*b^2 := by
    rw [show normSq V*b^2 = (p:ℤ)^2-a^2 by linarith only [hn']]
    exact dvd_sub dvd_rfl (pow_dvd_pow_of_dvd ha _)
  have hb : (p:ℤ) ∣ b := by
    have hn0 : ¬ (p:ℤ) ∣ normSq V := by
      intro hd
      exact ht (hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ t^2 from by
        have := dvd_sub hroot hd
        simpa using this))
    exact hpr.dvd_of_dvd_pow ((hpr.dvd_or_dvd
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdiv)).resolve_left hn0)
  have hb0 : b = 0 := by
    obtain ⟨c,hc0⟩ := hb
    by_contra hb0
    have hc1 : 1 ≤ c^2 := by
      have hh := sq_pos_of_ne_zero (show c ≠ 0 by rintro rfl; simp [hc0] at hb0)
      omega
    have hpp := sq_pos_of_ne_zero hpr.ne_zero
    have hh := mul_le_mul_of_nonneg_left hc1 hpp.le
    rw [hc0,mul_pow] at hn'
    nlinarith only [hn',hh,hpp,mul_lt_mul_of_pos_right hn
      (show 0 < (p:ℤ)^2*c^2 by nlinarith only [hpp,hh]),sq_nonneg a]
  rw [hb0,zero_smul,add_zero] at hc'
  have hs : star Q*B = Quaternion.coe (star Q*B).re := hc'
  have hsame : B = Q ∨ B = -Q := by
    have he' : (star Q*B).re^2 = normSq Q^2 := by rw [← normSq_coe,← hs,hbn]
    have hu : normSq Q • B = (star Q*B).re • Q := by
      rw [← coe_mul_eq_smul,← self_mul_star,mul_assoc,hs,mul_coe_eq_smul,re_coe]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
    · rw [h] at hu
      exact Or.inl (smul_right_injective _ h0 hu)
    · rw [h,neg_smul,← smul_neg] at hu
      exact Or.inr (smul_right_injective _ h0 hu)
  change F*Q*E = Q ∨ F*Q*E = -Q at hsame
  rcases hsame with h|h
  · rw [h] at hh
    exact w_opposite hp ho ht hq he hh
  · rw [h,mul_neg,smul_neg,neg_neg,smul_neg] at hh
    apply w_opposite hp ho ht hq he (r:=F*z*E)
    rw [neg_eq_iff_eq_neg.mp hh,neg_add,neg_neg]


private theorem root_sign {p : ℕ} (hp : p.Prime) {n a b t : ℤ}
    (ht : (p:ℤ) ∣ t^2+n) (hab : a^2+n*b^2 = (p:ℤ)^2) :
    ∃ c : ℤ, a^2+n*c^2 = (p:ℤ)^2 ∧ (p:ℤ) ∣ a+c*t := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : (a+b*t)*(a+(-b)*t) = (p:ℤ)^2 - (t^2+n)*b^2 := by linear_combination hab
  rcases hpr.dvd_or_dvd (show (p:ℤ) ∣ (a+b*t)*(a+(-b)*t) by
    rw [he]; exact dvd_sub (dvd_pow_self _ (by decide)) (dvd_mul_of_dvd_left ht _)) with h|h
  · exact ⟨b,hab,h⟩
  · exact ⟨-b,by rw [neg_sq,hab],h⟩

private theorem unit_rev {X U : ℍ[ℤ]} (hx : X.re=0)
    (hu : normSq U = 1) (he : U*X = -(X*U)) :
    X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0 := by
  have hr := congrArg QuaternionAlgebra.re he
  have hi := congrArg QuaternionAlgebra.imI he
  simp only [re_mul,re_neg,imI_mul,imI_neg,hx] at hr hi
  rw [normSq_def'] at hu
  by_contra! h
  have hz : U.re = 0 :=
    (mul_eq_zero.mp (show U.re*X.imI=0 by linarith only [hi])).resolve_right h.1
  have hd : U.imI*X.imI+U.imJ*X.imJ+U.imK*X.imK=0 := by linarith only [hr]
  rw [hz] at hu
  have pos (x : ℤ) (hh : x ≠ 0) : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hh; omega
  by_cases hu1 : U.imI = 0
  · rw [hu1,zero_mul,zero_add] at hd
    by_cases hu2 : U.imJ = 0
    · rw [hu2,zero_mul,zero_add] at hd
      have hu3 := (mul_eq_zero.mp hd).resolve_right h.2.2
      norm_num [hu1,hu2,hu3] at hu
    · have hu3 : U.imK = 0 := by
        by_contra hn
        nlinarith only [hu,pos _ hu2,pos _ hn,sq_nonneg U.imI]
      rw [hu3,zero_mul,add_zero] at hd
      exact (mul_ne_zero hu2 h.2.1) hd
  · have hu2 : U.imJ = 0 := by
      by_contra hn
      nlinarith only [hu,pos _ hu1,pos _ hn,sq_nonneg U.imK]
    have hu3 : U.imK = 0 := by
      by_contra hn
      nlinarith only [hu,pos _ hu1,pos _ hn,sq_nonneg U.imJ]
    rw [hu2,hu3,zero_mul,zero_mul,add_zero,add_zero] at hd
    exact (mul_ne_zero hu1 h.1) hd

private theorem pull_back {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b t : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (ht : (p:ℤ) ∣ a+b*t)
    {X Y B z G : ℍ[ℤ]} (hx : X.re=0) (hn : a^2 + normSq X*b^2 = (p:ℤ)^2)
    (hB : normSq B = (p:ℤ)) (hpath : Y*B = B*X) (he : Y*B = t • B + (p:ℤ) • z)
    (hG : normSq G = 1) (hg : G*Y = -(Y*G)) :
    X.imI=0 ∨ X.imJ=0 ∨ X.imK=0 := by
  let A := Quaternion.coe a + b • X
  let L := star B*G*B
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hB0 : normSq B ≠ 0 := by rw [hB]; exact hp0
  have hnA : normSq A = (p:ℤ)^2 := (ax_norm hx (x:=a) (y:=b) rfl).trans hn
  have hdiv : ∃ T : ℍ[ℤ], B*A = (p:ℤ) • T := by
    obtain ⟨r,hr⟩ := ht
    use r • B + b • z
    dsimp only [A]
    rw [mul_add,mul_coe_eq_smul,mul_smul_comm,← hpath,he,
      show a = (p:ℤ)*r-b*t by linarith only [hr]]
    module
  have hl : L*X = -(X*L) := by
    have hh : star B*Y = X*star B := by
      apply mul_right_cancel₀ (normSq_ne_zero.mp hB0)
      rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
    dsimp only [L]
    rw [mul_assoc,← hpath,← mul_assoc,mul_assoc (star B) G Y,hg,mul_neg,
      ← mul_assoc,hh,neg_mul,mul_assoc,mul_assoc,mul_assoc]
  have hA : star A*L = L*A := by
    dsimp only [A]
    rw [star_add,star_coe,Quaternion.star_smul,Quaternion.star_eq_neg.mpr hx,add_mul,
      coe_mul_eq_smul,smul_mul_assoc,neg_mul,mul_add,mul_coe_eq_smul,mul_smul_comm,hl]
  have hc : star A+A = Quaternion.coe (2*a) := by
    apply Quaternion.ext <;> simp [A,hx] <;> ring
  have hh : L*A*A + (p:ℤ)^2 • L = (2*a) • (L*A) := by
    calc
      _ = L*(A*A + star A*A) := by
        rw [star_mul_self,hnA,mul_add L (A*A),mul_coe_eq_smul,mul_assoc L A A]
      _ = _ := by
        rw [add_comm (A*A),← add_mul,hc,coe_mul_eq_smul,mul_smul_comm]
  obtain ⟨T,hT⟩ := hdiv
  have hdiv2 : (2*a) • (L*A) = (p:ℤ)^2 • (star T*G*T + L) := by
    have hh' : L*A*A = star (B*A)*G*(B*A) := by
      rw [← hA,star_mul]
      simp only [L,mul_assoc]
    rw [← hh,hh',hT,Quaternion.star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      ← mul_smul,sq,smul_add]
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨u,v,huv⟩ : IsCoprime (2*a) ((p:ℤ)^2) := (w_inv hp (hpr.not_dvd_mul (w_nd2 hp ho) ha)).pow_right
  let U := u • (star T*G*T + L) + v • (L*A)
  have hu : L*A = (p:ℤ)^2 • U := by
    calc
      _ = (u*(2*a)+v*(p:ℤ)^2) • (L*A) := by rw [huv,one_smul]
      _ = _ := by rw [add_smul,mul_smul,hdiv2]; dsimp only [U]; module
  apply unit_rev (U:=U) hx
  · have hu' := congrArg normSq hu
    rw [map_mul,hnA,normSq_smul,show normSq L = (p:ℤ)^2 by
      dsimp only [L]; rw [map_mul,map_mul,normSq_star,hG,hB,mul_one,sq]] at hu'
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hp0))
    rw [mul_one,← hu',← sq]
  · have hax : A*X = X*A := by
      dsimp only [A]
      rw [add_mul,mul_add,coe_mul_eq_smul,mul_coe_eq_smul,smul_mul_assoc,mul_smul_comm]
    apply smul_right_injective _ (pow_ne_zero 2 hp0)
    change (p:ℤ)^2 • (U*X) = (p:ℤ)^2 • (-(X*U))
    rw [← smul_mul_assoc,← hu,mul_assoc,hax,← mul_assoc,hl,neg_mul,mul_assoc,
      hu,smul_neg,← mul_smul_comm]

-- Integer part argument from A004432Spacing.interval_packing.
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

-- Count in one affine chart of the projective line.
private theorem chart (P : Finset ℕ) (u v : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 
      (u i^2+v i^2)*(u j^2+v j^2) ≤ (B*(u i*v j-v i*u j))^2)
    (hc : ∀ i ∈ P, |v i| ≤ |u i|) :
    (P.card : ℝ) ≤ 2*B + 1 := by
  let f (i : P) := B*(1-v i/u i)
  have hu (i : P) : u i ≠ 0 := by
    intro h
    have hh := hc i i.property
    rw [h,abs_zero,abs_nonpos_iff] at hh
    have he := hn i i.property
    simp [h,hh] at he
  have hh (i : P) : -1 ≤ v i/u i ∧ v i/u i ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (hu i)),one_mul]
    exact hc i i.property
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hh i).2)
  have h1 (i : P) : f i ≤ 2*B := by
    dsimp only [f]
    nlinarith only [mul_le_mul_of_nonneg_left (hh i).1 hB.le]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    have hb : |u i * u j| ≤ B * |u i*v j-v i*u j| := by
      rw [← abs_of_pos hB,← abs_mul,← sq_le_sq]
      calc
        _ = u i^2 * u j^2 := mul_pow _ _ _
        _ ≤ _ := (mul_le_mul (le_add_of_nonneg_right (sq_nonneg (v i)))
          (le_add_of_nonneg_right (sq_nonneg (v j))) (sq_nonneg _) (by positivity)).trans hdet
    have he : f i - f j = B*(u i*v j-v i*u j)/(u i*u j) := by
      dsimp only [f]
      have h := hu i
      have h' := hu j
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos hB,le_div_iff₀ (abs_pos.mpr (mul_ne_zero (hu i) (hu j))),one_mul]
    exact hb
  have h := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at h
  have hu' : (P.card : ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast h
  exact hu'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

private theorem plane (P : Finset ℕ) (u v : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 
      (u i^2+v i^2)*(u j^2+v j^2) ≤ (B*(u i*v j-v i*u j))^2) :
    (P.card : ℝ) ≤ 4*B + 2 := by
  let f := fun i => |v i| ≤ |u i|
  have h := chart (P.filter f) u v hB
    (fun i hi => hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h' := chart (P.filter (fun i => ¬f i)) v u hB
    (fun i hi => by rw [add_comm]; exact hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj hij => by
      rw [add_comm (v i ^ 2),add_comm (v j ^ 2),← neg_sub (u i*v j),mul_neg,neg_sq]
      exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  have eq := Finset.card_filter_add_card_filter_not (s:=P) f
  rw [← eq,Nat.cast_add]
  linarith

private theorem sq_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

private theorem scale_bound {n X p q : ℕ} {a b d z k : ℤ}
    (hn : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    (hp : p ≤ X) (hq : q ≤ X) (ha : a=p ∨ a=2*(p:ℤ) ∨ a=4*(p:ℤ))
    (hb : b=q ∨ b=2*(q:ℤ) ∨ b=4*(q:ℤ)) (hd : d ≠ 0)
    (he : a*b = z^2+(n:ℤ)*d^2) :
    a*b ≤ (k*(X:ℤ)*d)^2 := by
  have hX : (p:ℤ)*q ≤ (X:ℤ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hp hq
  have hprod : a*b = (p:ℤ)*q ∨ a*b = 2*((p:ℤ)*q) ∨ a*b = 4*((p:ℤ)*q) ∨
      a*b = 8*((p:ℤ)*q) ∨ a*b = 16*((p:ℤ)*q) := by
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | left; ring1 | right; left; ring1 | right; right; left; ring1 |
        right; right; right; left; ring1 | right; right; right; right; ring1
  have hlo : 1 ≤ d^2 := by have := sq_pos_of_ne_zero hd; omega
  have hx0 := sq_nonneg (X:ℤ)
  have hup : a*b ≤ 16*(X:ℤ)^2 := by rcases hprod with h|h|h|h|h <;> omega
  rw [mul_pow,mul_pow]
  rcases hn with rfl|⟨rfl,hn⟩
  · nlinarith only [hup,mul_le_mul_of_nonneg_left hlo (sq_nonneg (X:ℤ))]
  by_cases hh : d^2 = 1
  · rw [hh] at he ⊢
    rw [mul_one] at he
    have := sq_four z
    norm_num
    rcases hprod with h|h|h|h|h <;> omega
  · have hf := sq_four d
    have hh' : 4 ≤ d^2 := by omega
    nlinarith only [hup,mul_le_mul_of_nonneg_left hh' (sq_nonneg (X:ℤ))]

private theorem pair_move {V T Q R : ℍ[ℤ]} (hq : Q*V=T*Q) (hr : R*V=T*R)
    (h0 : 0 < normSq Q) : star Q*R*V = V*(star Q*R) := by
  have hh : star Q*T = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0.ne')
    rw [mul_assoc,← hq,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  rw [mul_assoc,hr,← mul_assoc,hh,mul_assoc]

private theorem ax_one {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    {k : ℤ} (hscale : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    {V T : ℍ[ℤ]} (hv : V.re=0) (hnv : normSq V = (n:ℤ))
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (P : Finset ℕ) (Q : ℕ → ℍ[ℤ])
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hQ : ∀ i ∈ P, normSq (Q i) = i ∨ normSq (Q i) = 2*(i:ℤ) ∨ normSq (Q i) = 4*(i:ℤ))
    (he : ∀ i ∈ P, Q i*V = T*Q i) :
    (P.card : ℝ) ≤ 4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2 := by
  have hk : 0 < k := by omega
  rcases P.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  let U := Q j
  let R (i : ℕ) := star U*Q i
  let x (i : ℕ) := (R i).re
  let y (i : ℕ) := a*(R i).imI+b*(R i).imJ+c*(R i).imK
  have hN (i) (hi : i ∈ P) : 0 < normSq (Q i) := by
    have := hp i hi
    have := hQ i hi
    omega
  have hU : 0 < normSq U := hN j hj
  have hc (i) (hi : i ∈ P) : R i = Quaternion.coe (x i) + y i • V :=
    ax_coord hv hab (pair_move (he j hj) (he i hi) hU)
  have hnr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hlen (i) (hi : i ∈ P) : (x i:ℝ)^2 + ((y i:ℝ)*Real.sqrt n)^2 =
      ((normSq U:ℤ):ℝ)*((normSq (Q i):ℤ):ℝ) := by
    have hh := ax_norm hv (hc i hi)
    change normSq (star U * Q i) = _ at hh
    rw [map_mul,normSq_star,hnv] at hh
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm ((y i:ℝ)^2)]
    exact_mod_cast hh.symm
  apply plane P (fun i => (x i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n) (by positivity)
  · intro i hi
    rw [hlen i hi]
    have := hN i hi
    positivity
  · intro i hi l hl hil
    let D := star (Q i)*Q l
    let d := a*D.imI+b*D.imJ+c*D.imK
    have hh : D = Quaternion.coe D.re + d • V :=
      ax_coord hv hab (pair_move (he i hi) (he l hl) (hN i hi))
    have hd : d ≠ 0 := by
      intro hd0
      rw [hd0,zero_smul,add_zero] at hh
      exact ax_distinct (hp i hi).1 (hp i hi).2.1 (hp l hl).1 hil (hQ i hi) (hQ l hl) _ hh
    have hprod : star (R i)*R l = normSq U • D := by
      dsimp only [R,D]
      rw [star_mul,star_star,mul_assoc,← mul_assoc U,self_mul_star,coe_mul_eq_smul,mul_smul_comm]
    have hdet := ax_det hv hab (hc i hi) (hc l hl)
    rw [hprod,imI_smul,imJ_smul,imK_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hdet
    have hdet' : (x i:ℝ)*y l-(y i:ℝ)*x l = ((normSq U:ℤ):ℝ) * d := by
      have hh' : x i*y l-y i*x l = normSq U * d := by
        dsimp only [d]
        linear_combination -hdet
      exact_mod_cast hh'
    have hnorm := ax_norm hv hh
    change normSq (star (Q i)*Q l) = _ at hnorm
    rw [map_mul,normSq_star,hnv] at hnorm
    have hbound : ((normSq (Q i):ℤ):ℝ)*((normSq (Q l):ℤ):ℝ) ≤ ((k:ℝ)*X*d)^2 := by
      exact_mod_cast scale_bound hscale (hp i hi).2.2 (hp l hl).2.2 (hQ i hi) (hQ l hl) hd hnorm
    rw [hlen i hi,hlen l hl,show (x i:ℝ)*((y l:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*x l =
      ((x i:ℝ)*y l-(y i:ℝ)*x l)*Real.sqrt n by ring, hdet']
    have hrat : (k:ℝ)*X/Real.sqrt n*(((normSq U:ℤ):ℝ)*d*Real.sqrt n) =
        ((normSq U:ℤ):ℝ)*((k:ℝ)*X*d) := by field_simp
    rw [hrat,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg ((normSq U:ℤ):ℝ))]

private def Prim (n : ℕ) (V : ℍ[ℤ]) : Prop :=
  V.re=0 ∧ normSq V = (n:ℤ) ∧ ∃ a b c : ℤ, a*V.imI+b*V.imJ+c*V.imK=1

private def Pos (V : ℍ[ℤ]) : Prop :=
  V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0

private def Reach (n : ℕ) (V : ℍ[ℤ]) (p : ℕ) : Prop :=
  ∃ W u : ℍ[ℤ], Prim n W ∧ Pos W ∧ normSq u=(p:ℤ) ∧ W*u=u*V

private theorem rev_of_not_pos {V : ℍ[ℤ]} (hv : V.re=0) (hz : ¬ Pos V) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E*V = -(V*E) := by
  apply zero_reverser hv
  unfold Pos at hz
  tauto

private theorem reach_pair {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (ho : p ≠ 2)
    {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ))
    {X V : ℍ[ℤ]} (hX : Prim n X) (hx : Pos X) (hV : Prim n V) (hv : ¬ Pos V) :
    Reach n X p ∨ Reach n V p := by
  obtain ⟨Y,hY,B,z,hB,hBY,heb⟩ := w_step hp ho ht hd X hX.1 hX.2.1 hX.2.2
  obtain ⟨W,hW,Q,r,hQ,hQW,heq⟩ := w_step hp ho ht hd V hV.1 hV.2.1 hV.2.2
  by_cases hy : Pos Y
  · exact Or.inl ⟨Y,B,hY,hy,hB,hBY⟩
  by_cases hw : Pos W
  · exact Or.inr ⟨W,Q,hW,hw,hQ,hQW⟩
  obtain ⟨E,hE,h₁⟩ := rev_of_not_pos hV.1 hv
  obtain ⟨F,hF,h₂⟩ := rev_of_not_pos hW.1 hw
  obtain ⟨G,hG,h₃⟩ := rev_of_not_pos hY.1 hy
  obtain ⟨a,b,hab,ha⟩ := return_norm hp ho ht hV.1 hV.2.2 hQW (w_prim_u hp hQ) heq
    (by rw [hQ]; exact_mod_cast hp.ne_zero) (by rw [hV.2.1]; omega)
    E F hE hF h₁ h₂ hQ (by rw [hV.2.1]; exact hd)
  rw [hV.2.1] at hab
  obtain ⟨c,hc,hdc⟩ := root_sign hp hd hab
  rw [← hX.2.1] at hc
  have hz := pull_back hp ho ha hdc hX.1 hc hB hBY heb hG h₃
  unfold Pos at hx
  tauto

private theorem reach_count {n X : ℕ} (hn : 0 < n) (hX : 0 < X) {r : ℕ} (hrpos : 0 < r) (hterm : (reps n).encard = r)
    {k : ℤ} (hscale : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    {V : ℍ[ℤ]} (hv : Prim n V)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hr : ∀ i ∈ P, Reach n V i) :
    (P.card : ℝ) ≤ (r:ℝ)*2*(4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2) := by
  classical
  have hfin : (reps n).Finite := Set.encard_lt_top_iff.mp (by rw [hterm]; simp)
  let _ := hfin.fintype
  have hcard : Fintype.card (reps n) = r := by
    rw [Set.encard, ENat.card_eq_coe_fintype_card] at hterm
    exact_mod_cast hterm
  let _ : Nonempty (reps n) := Fintype.card_pos_iff.mp (by rw [hcard]; exact hrpos)
  have hex : ∀ i ∈ P, ∃ (j : (reps n) × Bool) (Q : ℍ[ℤ]),
      (normSq Q=i ∨ normSq Q=2*(i:ℤ) ∨ normSq Q=4*(i:ℤ)) ∧ Q*V=oriented j*Q := by
    intro i hi
    obtain ⟨W,u,hW,hw,hu,hwu⟩ := hr i hi
    obtain ⟨j,E,hE,hrot⟩ := terminal (n:=n) hW.1 hW.2.1 hW.2.2 hw
    refine ⟨j,E*u,?_,?_⟩
    · rcases hE with h|h|h <;> simp [h,hu]
    · rw [mul_assoc,← hwu,← mul_assoc,hrot,mul_assoc]
  choose! f Q hQ using hex
  obtain ⟨a,b,c,hab⟩ := hv.2.2
  have hf (j : (reps n) × Bool) :
      ((P.filter (fun i => f i = j)).card:ℝ) ≤ 4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2 := by
    apply ax_one (T:=oriented j) hn hX hscale hv.1 hv.2.1 hab _ Q
    · exact fun i hi => hp i (Finset.mem_filter.mp hi).1
    · exact fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1
    · intro i hi
      obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
      rw [← hij]
      exact (hQ i hi).2
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=f) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _),Nat.cast_sum]
  exact (Finset.sum_le_sum (fun j _ => hf j)).trans (by simp [hcard,mul_add])

private theorem mod4_nonzero {n : ℕ} {V : ℍ[ℤ]} (hv : Prim n V) : n%4 ≠ 0 := by
  intro h4
  obtain ⟨hre,hN,a,b,c,hbez⟩ := hv
  rw [normSq_def',hre] at hN
  have hh (t : ℤ) : t^2 % 4 = 0 → 2 ∣ t := by
    intro ht
    exact Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ t^2 by omega)
  have := sq_four V.imI
  have := sq_four V.imJ
  have := sq_four V.imK
  have hd : (2:ℤ) ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hh _ (by omega)) _)
      (dvd_mul_of_dvd_right (hh _ (by omega)) _)) (dvd_mul_of_dvd_right (hh _ (by omega)) _)
  omega

theorem count_split_of_reps {n X : ℕ} (hn : 1 < n) (hX : 0 < X) {r : ℕ} (hrpos : 0 < r) (hterm : (reps n).encard = r)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n:ZMod p)=0) :
    (P.card : ℝ) ≤ 8*(r:ℝ) + (32*r/Real.sqrt n)*(X:ℝ) := by
  classical
  have hne : (reps n).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,Set.encard_empty] at hterm
    exact (Nat.ne_of_gt hrpos) (by exact_mod_cast hterm.symm)
  obtain ⟨t1,ht1⟩ := hne
  obtain ⟨hp0,hab,hbc,hsum,hgcd⟩ : 0 < t1.1 ∧ t1.1 ≤ t1.2.1 ∧ t1.2.1 ≤ t1.2.2 ∧
      t1.1^2+t1.2.1^2+t1.2.2^2=n ∧ Nat.gcd t1.1 (Nat.gcd t1.2.1 t1.2.2)=1 := ht1
  let V : ℍ[ℤ] := ⟨0,t1.1,t1.2.1,t1.2.2⟩
  have hV : Prim n V := by
    refine ⟨rfl,?_,WalkInd1.bezout3 hgcd⟩
    have hz : (t1.1:ℤ)^2+(t1.2.1:ℤ)^2+(t1.2.2:ℤ)^2=n := by exact_mod_cast hsum
    rw [normSq_def']
    simpa [V] using hz
  have hv : Pos V := by
    simp only [Pos,V]
    omega
  have hn0 : 0 < n := by omega
  have hi (i) (h : i ∈ P) : i.Prime ∧ 2 < i ∧ i ≤ X :=
    ⟨(hp i h).1,(hp i h).2.1,(hp i h).2.2.1⟩
  have hr (i) (h : i ∈ P) : ∃ t : ℤ, ¬ (i:ℤ) ∣ t ∧ (i:ℤ) ∣ t^2+(n:ℤ) := by
    obtain ⟨hpi,_,_,t,ht,he⟩ := hp i h
    let : Fact i.Prime := ⟨hpi⟩
    refine ⟨t.val,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  by_cases hz : ∃ U, Prim n U ∧ ¬ Pos U
  · obtain ⟨U,hU,hu⟩ := hz
    have h4 : n%4 = 1 ∨ n%4 = 2 := by
      have hh := mod4_nonzero hU
      have h3 : n%4 ≠ 3 := fun e => hu (no_zero_of_mod4_eq_three e hU.1 hU.2.1)
      omega
    let f := Reach n V
    have h1 := reach_count hn0 hX hrpos hterm (k:=2) (Or.inr ⟨rfl,h4⟩) hV (P.filter f)
      (fun i h => hi i (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    have h2 := reach_count hn0 hX hrpos hterm (k:=2) (Or.inr ⟨rfl,h4⟩) hU (P.filter (fun i => ¬f i))
      (fun i h => hi i (Finset.mem_filter.mp h).1) (by
        intro i h
        obtain ⟨h,hf⟩ := Finset.mem_filter.mp h
        obtain ⟨t,ht,hd⟩ := hr i h
        obtain ⟨hpi,ho,_⟩ := hi i h
        exact (reach_pair hn hpi (by omega) ht hd hV hv hU hu).resolve_left hf)
    rw [← Finset.card_filter_add_card_filter_not (s:=P) f,Nat.cast_add]
    apply (add_le_add h1 h2).trans
    push_cast
    simp only [div_eq_mul_inv] at hnon ⊢
    linarith only [Nat.cast_nonneg (α:=ℝ) r]
  · have h1 := reach_count hn0 hX hrpos hterm (k:=4) (Or.inl rfl) hV P hi (by
      intro i h
      obtain ⟨t,ht,hd⟩ := hr i h
      obtain ⟨hpi,ho,_⟩ := hi i h
      obtain ⟨W,hW,u,_,hN,he,_⟩ := w_step hpi (by omega) ht hd V hV.1 hV.2.1 hV.2.2
      exact ⟨W,u,hW,by by_contra hw; exact hz ⟨W,hW,hw⟩,hN,he⟩)
    apply h1.trans
    push_cast
    simp only [div_eq_mul_inv] at hnon ⊢
    linarith only [Nat.cast_nonneg (α:=ℝ) r]

theorem count_split_of_term1 {n X : ℕ} (hn : 1 < n) (hX : 0 < X) (hterm : IsTerm n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n:ZMod p)=0) :
    (P.card : ℝ) ≤ 2*20 + (5*20/Real.sqrt n)*(X:ℝ) := by
  have h := count_split_of_reps (n:=n) hn hX (r:=1) (by decide) (by simpa using hterm.2) P hp
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  push_cast at h
  simp only [div_eq_mul_inv] at hnon h ⊢
  linarith

end PackingTheory223732

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A223734DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

/-- Tightened determinant error bound using `4096 <= R` (`sqrt R >= 64`). -/
private theorem determinant_errors_half {R S I : ℝ} (hR : 4096 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 2 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 64 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

private theorem critical_mass_gap_223 {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4 * t ≤ y) (hS : S ≤ (25 / 128) * y + 9 / 128)
    (hW : W ≤ t / 4 + 1 + 3 / 5) (hA : y - 7 / 3 < A) (he : A = I + S + W)
    (hd : I - E₁ - 79 / 18 ≤ (9 / 16) * y + (25 / 96) * t + (25 / 24) * Real.log 2 + E₂)
    (herr : E₁ + E₂ ≤ 1 / 2) : False := by
  linarith [Real.log_two_lt_d9]

/-- For every `p >= 13`, `log p / p <= 1 / 5`. -/
private theorem weight_le_one_fifth {p : ℕ} (hp : 13 ≤ p) :
    weight p ≤ 1 / 5 := by
  unfold weight
  have hpR : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp_pos]
  have h1 : Real.log ((p : ℝ) / 13) ≤ (p : ℝ) / 13 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((13 : ℝ) / 16) ≤ (13 : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : Real.log (p : ℝ) = Real.log ((p : ℝ) / 13) + Real.log ((13 : ℝ) / 16) + 4 * Real.log 2 := by
    have hmul : (p : ℝ) = ((p : ℝ) / 13) * ((13 : ℝ) / 16) * (2 : ℝ) ^ 4 := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow]
    norm_num
  rw [hsplit]
  nlinarith only [hpR, h1, h2, h3]

open Classical in
/-- Total prime weight covered by inert primes, large split primes (`> L`),
ramified/exceptional primes, and at most 3 small split primes `>= 13`. -/
private theorem total_le_small_three {n L R : ℕ} (hn : 0 < n)
    (hge13 : ∀ p : ℕ, Split n p → 13 ≤ p)
    (hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3) :
    total R ≤ inertMass n R + splitInterval n L R + (Real.log n / 4 + 1 + 3 / 5) := by
  classical
  let P := Nat.primesLE R
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;> simp [hi, hs, hw]
  have hsplit_sub : P.filter (Split n) ⊆ ((Ioc L R).filter (Split n)) ∪ ((Icc 0 L).filter (Split n)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    by_cases hL : L < p
    · exact Or.inl ⟨⟨hL, hp.1.1⟩, hp.2⟩
    · exact Or.inr ⟨⟨Nat.zero_le p, by omega⟩, hp.2⟩
  have hsplit_le : (∑ p ∈ P.filter (Split n), weight p) ≤
      splitInterval n L R + ∑ p ∈ (Icc 0 L).filter (Split n), weight p := by
    rw [split_interval_filter]
    have hdisj : Disjoint ((Ioc L R).filter (Split n)) ((Icc 0 L).filter (Split n)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at h1 h2
      omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hsmall_le : (∑ p ∈ (Icc 0 L).filter (Split n), weight p) ≤ 3 / 5 := by
    calc
      (∑ p ∈ (Icc 0 L).filter (Split n), weight p)
          ≤ ∑ _p ∈ (Icc 0 L).filter (Split n), ((1 : ℝ) / 5) :=
        Finset.sum_le_sum fun p hp => weight_le_one_fifth (hge13 p (Finset.mem_filter.mp hp).2)
      _ = (((Icc 0 L).filter (Split n)).card : ℝ) * (1 / 5) := by simp
      _ ≤ 3 * (1 / 5) := by
        have hc : (((Icc 0 L).filter (Split n)).card : ℝ) ≤ 3 := by exact_mod_cast hcard3
        linarith
      _ = 3 / 5 := by norm_num
  have hex : (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) ≤ Real.log n / 4 + 1 :=
    exceptional_weight hn R
  change (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) + splitInterval n L R + _
  linarith

/-- For all `n >= 2^30`, `64 * 20 * log (4 * n) <= sqrt n`. -/
theorem density_twenty {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    64 * (20 : ℝ) * Real.log (4 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hge : (2 : ℝ) ^ 30 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt ((n : ℝ) / (2 : ℝ) ^ 30)
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div hbase_pos]; exact hge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_sq : u ^ 2 = (n : ℝ) / (2 : ℝ) ^ 30 := Real.sq_sqrt (div_nonneg hn_pos.le hbase_pos.le)
  have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ 32 * u ^ 2 := by rw [hu_sq]; ring
  have hlog_4n : Real.log (4 * (n : ℝ)) = 32 * Real.log 2 + 2 * Real.log u := by
    rw [h4n, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt_n : Real.sqrt (n : ℝ) = 32768 * u := by
    dsimp [u]
    rw [Real.sqrt_div hn_pos.le]
    have h2 : Real.sqrt ((2 : ℝ) ^ 30) = 32768 := by
      rw [show (2 : ℝ) ^ 30 = (32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; ring
  rw [hlog_4n, hsqrt_n]
  nlinarith only [hlog_u, hlog_2, hu_ge]

private theorem split_to_int {n p : ℕ} (hs : Split n p) :
    p.Prime ∧ p ≠ 2 ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, r, hr0, heq⟩ := hs
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp, by omega, (r.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hr0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

/-- Analytic contradiction for `n >= 2^30` with `n <= 4 * p ^ 8` for all odd split `p`,
fewer than 4 distinct odd split primes below `sqrt(n / 4)`, and split-prime count
bounded by `M = 20` (`40 + 100 * X / sqrt n`). -/
theorem contra_large_of_count_223 {n : ℕ} (hn : 2 ^ 30 ≤ n) (hfour : ¬ 4 ∣ n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8)
    (hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 20 + (5 * 20 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  classical
  let q := 4 * n
  let s := Real.sqrt (n : ℝ)
  let t := Real.log (q : ℝ)
  let m : ℝ := 20
  have hm : (0 : ℝ) ≤ m := by norm_num [m]
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 6 ^ 2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ ((q ^ 4 : ℕ) : ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t, q] using conductor_log hn
  have hd : 64 * m * t ≤ s := by simpa [m, t, q, s] using density_twenty hn
  have hcount : ∀ {a b : ℝ}, Real.exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2 * m * (Real.log a / a) + (5 * m / s) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro a b ha hab
    have hEq : splitInterval n ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd n k := rfl
    rw [hEq]
    apply A004432Spacing.affine_weight_bound (A004432Spacing.splitInd n)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num) ha hab
    intro u hu
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le (ha.trans hu.1)
    have h1 : 1 ≤ u := ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ha).trans hu.1
    have huN : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr h1
    let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit n)
    have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
    have H := hcard ⌊u⌋₊ huN P
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
        (hP p hp).2.2.2⟩)
    have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd n k) = (P.card : ℝ) := by
      simp [A004432Spacing.splitInd, P, Finset.sum_boole]
    rw [hc]
    have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hcoeff : 0 ≤ 5 * m / s := by positivity
    dsimp [m, s] at H hcoeff ⊢
    nlinarith only [H, mul_le_mul_of_nonneg_left hfloor hcoeff]
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hS'
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
  have hB := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass n R
  let L := ⌊s / 2⌋₊
  let S := splitInterval n L R
  have hRlow : 4096 ≤ R := by
    have hq_ge : 4096 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : Real.log (s / 2) ≤ t / 2 := by
    calc
      _ ≤ Real.log s := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log (n : ℝ) / 2 := Real.log_sqrt hnR.le
      _ ≤ t / 2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s / 2 ≤ (R : ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25 / 128 * y + 9 / 128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hge13 : ∀ p : ℕ, Split n p → 13 ≤ p := by
    intro p hs
    obtain ⟨hp, ho, ht'⟩ := split_to_int hs
    have hle := hp8 p hp ho ht'
    by_contra! hlt
    have hp11 : p ≤ 11 := by
      by_cases h12 : p = 12
      · subst h12; exact absurd hp (by decide)
      · omega
    have hpow : 4 * p ^ 8 ≤ 4 * 11 ^ 8 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp11 8)
    omega
  have hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3 := by
    by_contra! hgt3
    have h4le : 4 ≤ ((Icc 0 L).filter (Split n)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4le
    let e := T.equivFinOfCardEq hTcard
    refine hno4 ⟨fun i => (e.symm i).val, ?_, ?_⟩
    · intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    · intro i
      have hmem := Finset.mem_filter.mp (hTsub (e.symm i).property)
      obtain ⟨hp, ho, ht'⟩ := split_to_int hmem.2
      have hpL : (e.symm i).val ≤ L := (Finset.mem_Icc.mp hmem.1).2
      have hpR : ((e.symm i).val : ℝ) ≤ s / 2 :=
        (show ((e.symm i).val : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
      have h4leR : (4 : ℝ) * ((e.symm i).val : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsq : (2 * ((e.symm i).val : ℝ)) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [Real.sq_sqrt hnR.le] at hsq
        linarith
      have h4leN : 4 * (e.symm i).val ^ 2 ≤ n := by exact_mod_cast h4leR
      have h4ne : 4 * (e.symm i).val ^ 2 ≠ n := fun heq => hfour ⟨(e.symm i).val ^ 2, heq.symm⟩
      exact ⟨hp, ho, lt_of_le_of_ne h4leN h4ne, ht'⟩
  have htotal : total R ≤ I + S + (Real.log n / 4 + 1 + 3 / 5) :=
    total_le_small_three hn0 hge13 hcard3
  have hlogn : Real.log (n : ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R - (I + S) ≤ t / 4 + 1 + 3 / 5 := by linarith
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_half (show (4096 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * n) R = I := by
      change inertMass ((4 * n) / 4) R = inertMass n R
      rw [show (4 * n) / 4 = n by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  exact critical_mass_gap_223 (t := t) (y := y) (I := I) (S := S) (A := total R)
    (W := total R - (I + S)) (E₁ := I / (2 * ((R / 12 : ℕ) : ℝ))) (E₂ := 6 * y / R)
    ht hylo hScrit' hW hpR.1 (by ring) hdet herr

end A223734DetBridge

namespace HighSieve223732

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

private def ValidRow (d : SieveRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 131072 + d.p ≤ d.p * 2 ^ d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val ^ 2 + r.val) % d.p = 0

private instance (d : SieveRow) : Decidable (ValidRow d) := by unfold ValidRow; infer_instance

private lemma int_split_of_bit {n : ℕ} {d : SieveRow} (h : ValidRow d)
    (hbit : d.mask.testBit (n % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, _, hr⟩ := h
  obtain ⟨t, ht0, he⟩ := hr ⟨n % d.p, Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨hp, ho, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hd' : d.p ∣ t.val := by exact_mod_cast hd
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
  · have hmod : (t.val ^ 2 + n) % d.p = 0 := by
      have : (t.val ^ 2 + n) % d.p = (t.val ^ 2 + n % d.p) % d.p := by
        simp [Nat.add_mod]
      rw [this, he]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod

private lemma valid_non_split_bit {n : ℕ} {d : SieveRow} (hv : ValidRow d)
    (hkill : d.p.Prime → d.p ≠ 2 →
      (∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ)) → False) :
    d.mask.testBit (n % d.p) = true := by
  cases h : d.mask.testBit (n % d.p) with
  | true => rfl
  | false =>
    obtain ⟨hp, ho, ht⟩ := int_split_of_bit hv h
    exact False.elim (hkill hp ho ht)

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private lemma tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

private lemma tile_row_bit {base k : ℕ} (hk : k < 131072) {d : SieveRow} (hv : ValidRow d)
    (hbit : d.mask.testBit ((base + k) % d.p) = true) :
    (tile d.p d.mask d.depth >>> (base % d.p)).testBit k = true := by
  have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
  have hlt : base % d.p < d.p := Nat.mod_lt base hv.1.pos
  have hw : 131072 + d.p ≤ d.p * 2 ^ d.depth := hv.2.2.1
  have ht := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by rw [hmod]; exact hbit)
  simpa [Nat.testBit_shiftRight] using ht

private def tiledRows (ds : List SieveRow) : List (ℕ × ℕ) :=
  ds.map fun d => (d.p, tile d.p d.mask d.depth)

private lemma exists_fin_of_hitList {n k : ℕ} {ds : List SieveRow}
    (hnodup : (ds.map SieveRow.p).Nodup)
    (hvalid : ∀ d ∈ ds, ValidRow d)
    (hlen : k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length) :
    ∃ P : Fin k → ℕ, Function.Injective P ∧
      ∀ i : Fin k, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let L := ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))
  have hLnodup : (L.map SieveRow.p).Nodup := by
    have hsub : List.Sublist L ds := List.filter_sublist
    exact hnodup.sublist (hsub.map SieveRow.p)
  have hLlen : k ≤ L.length := hlen
  refine ⟨fun i => (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < (L.map SieveRow.p).length := by simp; omega
    have hj : j.val < (L.map SieveRow.p).length := by simp; omega
    have hget : (L.map SieveRow.p)[i.val]'hi = (L.map SieveRow.p)[j.val]'hj := by
      simpa [List.getElem_map] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp hget)
  · intro i
    have hmem : L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩ ∈ L := List.get_mem _ _
    obtain ⟨hds, hcond⟩ := List.mem_filter.mp hmem
    have hc : 4 * (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p ^ 2 < n ∧
        (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).mask.testBit
          (n % (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p) = false := by
      simpa using hcond
    obtain ⟨hp, ho, ht⟩ := int_split_of_bit (hvalid _ hds) hc.2
    exact ⟨hp, ho, hc.1, ht⟩

private def row5 : SieveRow := ⟨5, 15, 13⟩
private def row7 : SieveRow := ⟨7, 15, 23⟩
private def row11 : SieveRow := ⟨11, 14, 571⟩
private def row13 : SieveRow := ⟨13, 14, 2533⟩

private theorem row5_valid : ValidRow row5 := by decide +kernel
private theorem row7_valid : ValidRow row7 := by decide +kernel
private theorem row11_valid : ValidRow row11 := by decide +kernel
private theorem row13_valid : ValidRow row13 := by decide +kernel

private def rowsAll : List SieveRow := [
  ⟨5, 15, 13⟩,
  ⟨7, 15, 23⟩,
  ⟨11, 14, 571⟩,
  ⟨13, 14, 2533⟩,
  ⟨17, 13, 23785⟩,
  ⟨19, 13, 199411⟩,
  ⟨23, 13, 340831⟩,
  ⟨29, 13, 204397837⟩,
  ⟨31, 13, 303908791⟩,
  ⟨37, 12, 41370444133⟩,
  ⟨41, 12, 328519579849⟩,
  ⟨43, 12, 3678700564051⟩,
  ⟨47, 12, 4626135339999⟩,
  ⟨53, 12, 3697175711994157⟩,
  ⟨59, 12, 156326468341437115⟩,
  ⟨61, 12, 642916798280633797⟩,
  ⟨67, 11, 61808106872519771731⟩,
  ⟨71, 11, 20052041432995567487⟩,
  ⟨73, 11, 384875580742593342625⟩,
  ⟨79, 11, 89932533647391829339959⟩,
  ⟨83, 11, 2911111237809585785085595⟩,
  ⟨89, 11, 92163013807473543562719433⟩,
  ⟨97, 11, 6380052750319376475725948065⟩,
  ⟨101, 11, 984868415575749434490170416525⟩,
  ⟨103, 11, 1760368345969468176824550810519⟩,
  ⟨107, 11, 50079290986288516948354744811035⟩,
  ⟨109, 11, 176014145500707040523653282164037⟩,
  ⟨113, 11, 1797644397492755318821822240789609⟩,
  ⟨127, 11, 30790515292689894969866990722818747159⟩,
  ⟨131, 10, 736595995152387833549853625256200223419⟩,
  ⟨137, 10, 30179077125861480759279369339831925617769⟩,
  ⟨139, 10, 264983527547230301571683161851591864167155⟩,
  ⟨149, 10, 271771707175801987860979625893642796133580045⟩,
  ⟨151, 10, 425021430996567349671854096638566139059703607⟩,
  ⟨157, 10, 56382897303629494179631795089211348116942651877⟩,
  ⟨163, 10, 4897055654650805677578640992142773019711325193811⟩,
  ⟨167, 10, 6058870142380879454330449817022811454536025988063⟩,
  ⟨173, 10, 5013122211942266142145683043211582516313863019698605⟩,
  ⟨179, 10, 213639904063009026037015904849907732195616726489756219⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def rowsAll_cert_box : PLift (rowsAll.all (fun d => decide (ValidRow d)) = true) :=
  PLift.up (by decide +kernel)

private theorem rowsAll_nodup : (rowsAll.map SieveRow.p).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
private theorem rowsAll_drop1_lt131072 :
    (rowsAll.drop 1).all (fun d => decide (4 * d.p ^ 2 < 131072)) = true := by
  decide +kernel

private lemma rowAll_valid (d : SieveRow) (hd : d ∈ rowsAll) : ValidRow d :=
  of_decide_eq_true ((List.all_eq_true.mp rowsAll_cert_box.down) d hd)

private def step2 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, s1 => s1
  | (p, tmask) :: rest, s0, s1 =>
    if s1 = 0 then 0 else
      let K := tmask >>> (base % p)
      step2 base rest (s0 &&& K) (s0 ||| (s1 &&& K))

private lemma step2_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      ∀ (s0 s1 : ℕ) (r : ℕ),
        (r = 0 → s0.testBit k = true) →
        (r ≤ 1 → s1.testBit k = true) →
        r + (ds.filter fun d => decide (4 * d.p ^ 2 < base + k) && !(d.mask.testBit ((base + k) % d.p))).length ≤ 1 →
        (step2 base (tiledRows ds) s0 s1).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s0 s1 r _ h1 hsum
    simp only [tiledRows, List.map_nil, step2]
    exact h1 (by simpa using hsum)
  | cons d rest ih =>
    intro hv s0 s1 r h0 h1 hsum
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hr_le1 : r ≤ 1 := Nat.le_trans (Nat.le_add_right r _) hsum
    have hs1_ne : s1 ≠ 0 := by
      intro hzero
      have := h1 hr_le1
      simp [hzero] at this
    simp only [tiledRows, List.map_cons, step2, if_neg hs1_ne]
    let K := tile d.p d.mask d.depth >>> (base % d.p)
    have h4lt : 4 * d.p ^ 2 < base + k := by omega
    cases hbit : d.mask.testBit ((base + k) % d.p) with
    | true =>
      have hK : K.testBit k = true := tile_row_bit hk hd hbit
      have hsum' : r + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 1 := by
        simpa [h4lt, hbit] using hsum
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) r ?_ ?_ hsum'
      · intro hr0; simp [h0 hr0, hK]
      · intro hr1; simp [h1 hr1, hK]
    | false =>
      have hsum' : (r + 1) + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 1 := by
        have : (List.filter (fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))) (d :: rest)).length =
            (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length + 1 := by
          simp [h4lt, hbit]
        omega
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (r + 1) ?_ ?_ hsum'
      · intro hr; omega
      · intro hr; simp [h0 (by omega)]

private def step3 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, s2 => s2
  | (p, tmask) :: rest, s0, s1, s2 =>
    if s2 = 0 then 0 else
      let K := tmask >>> (base % p)
      step3 base rest (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K))

private lemma step3_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      ∀ (s0 s1 s2 : ℕ) (r : ℕ),
        (r = 0 → s0.testBit k = true) →
        (r ≤ 1 → s1.testBit k = true) →
        (r ≤ 2 → s2.testBit k = true) →
        r + (ds.filter fun d => decide (4 * d.p ^ 2 < base + k) && !(d.mask.testBit ((base + k) % d.p))).length ≤ 2 →
        (step3 base (tiledRows ds) s0 s1 s2).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s0 s1 s2 r _ _ h2 hsum
    simp only [tiledRows, List.map_nil, step3]
    exact h2 (by simpa using hsum)
  | cons d rest ih =>
    intro hv s0 s1 s2 r h0 h1 h2 hsum
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hr_le2 : r ≤ 2 := Nat.le_trans (Nat.le_add_right r _) hsum
    have hs2_ne : s2 ≠ 0 := by
      intro hzero
      have := h2 hr_le2
      simp [hzero] at this
    simp only [tiledRows, List.map_cons, step3, if_neg hs2_ne]
    let K := tile d.p d.mask d.depth >>> (base % d.p)
    have h4lt : 4 * d.p ^ 2 < base + k := by omega
    cases hbit : d.mask.testBit ((base + k) % d.p) with
    | true =>
      have hK : K.testBit k = true := tile_row_bit hk hd hbit
      have hsum' : r + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 2 := by
        simpa [h4lt, hbit] using hsum
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) r ?_ ?_ ?_ hsum'
      · intro hr0; simp [h0 hr0, hK]
      · intro hr1; simp [h1 hr1, hK]
      · intro hr2; simp [h2 hr2, hK]
    | false =>
      have hsum' : (r + 1) + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 2 := by
        have : (List.filter (fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))) (d :: rest)).length =
            (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length + 1 := by
          simp [h4lt, hbit]
        omega
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) (r + 1) ?_ ?_ ?_ hsum'
      · intro hr; omega
      · intro hr; simp [h0 (by omega)]
      · intro hr; simp [h1 (by omega)]

-- Period 24 mask for n % 8 = 3 and n % 3 != 2: residues 3, 19 -> 2^3 + 2^19 = 524296
private lemma mask24_bit {base k : ℕ} (hk : k < 131072)
    (h8 : (base + k) % 8 = 3) (h3 : (base + k) % 3 ≠ 2) :
    ((tile 24 524296 13 >>> (base % 24)) &&& (2 ^ 131072 - 1)).testBit k = true := by
  have h24 : (base + k) % 24 = 3 ∨ (base + k) % 24 = 19 := by omega
  have hbit24 : (524296 : ℕ).testBit ((base + k) % 24) = true := by
    rcases h24 with h | h <;> (rw [h]; decide)
  have hmod : (base % 24 + k) % 24 = (base + k) % 24 := by simp [Nat.add_mod]
  have hlt : base % 24 < 24 := Nat.mod_lt _ (by decide)
  have ht : (tile 24 524296 13).testBit (base % 24 + k) = true :=
    tile_keeps 24 524296 13 (base % 24 + k) (by omega) (by rw [hmod]; exact hbit24)
  simp [Nat.testBit_shiftRight, ht, hk]

-- Period 12 mask for n % 4 = 1 and n % 3 != 2: residues 1, 9 -> 2^1 + 2^9 = 514
private lemma mask12_1_bit {base k : ℕ} (hk : k < 131072)
    (h4 : (base + k) % 4 = 1) (h3 : (base + k) % 3 ≠ 2) :
    ((tile 12 514 14 >>> (base % 12)) &&& (2 ^ 131072 - 1)).testBit k = true := by
  have h12 : (base + k) % 12 = 1 ∨ (base + k) % 12 = 9 := by omega
  have hbit12 : (514 : ℕ).testBit ((base + k) % 12) = true := by
    rcases h12 with h | h <;> (rw [h]; decide)
  have hmod : (base % 12 + k) % 12 = (base + k) % 12 := by simp [Nat.add_mod]
  have hlt : base % 12 < 12 := Nat.mod_lt _ (by decide)
  have ht : (tile 12 514 14).testBit (base % 12 + k) = true :=
    tile_keeps 12 514 14 (base % 12 + k) (by omega) (by rw [hmod]; exact hbit12)
  simp [Nat.testBit_shiftRight, ht, hk]

-- Period 12 mask for n % 4 = 2 and n % 3 != 2: residues 6, 10 -> 2^6 + 2^10 = 1088
private lemma mask12_2_bit {base k : ℕ} (hk : k < 131072)
    (h4 : (base + k) % 4 = 2) (h3 : (base + k) % 3 ≠ 2) :
    ((tile 12 1088 14 >>> (base % 12)) &&& (2 ^ 131072 - 1)).testBit k = true := by
  have h12 : (base + k) % 12 = 6 ∨ (base + k) % 12 = 10 := by omega
  have hbit12 : (1088 : ℕ).testBit ((base + k) % 12) = true := by
    rcases h12 with h | h <;> (rw [h]; decide)
  have hmod : (base % 12 + k) % 12 = (base + k) % 12 := by simp [Nat.add_mod]
  have hlt : base % 12 < 12 := Nat.mod_lt _ (by decide)
  have ht : (tile 12 1088 14).testBit (base % 12 + k) = true :=
    tile_keeps 12 1088 14 (base % 12 + k) (by omega) (by rw [hmod]; exact hbit12)
  simp [Nat.testBit_shiftRight, ht, hk]

private def rowsHigh1 : List SieveRow := (rowsAll.take 34).drop 4
private def rowsHigh2 : List SieveRow := rowsAll.drop 1
private def rowsHigh3 : List SieveRow := (rowsAll.take 38).drop 1

private def chunkL1 (b : ℕ) : Bool :=
  let tds := tiledRows rowsHigh1
  let t24 := tile 24 524296 13
  let t5 := tile row5.p row5.mask row5.depth
  let t7 := tile row7.p row7.mask row7.depth
  let t11 := tile row11.p row11.mask row11.depth
  let t13 := tile row13.p row13.mask row13.depth
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else
    let base := j * 131072
    let m := (t24 >>> (base % 24)) &&& (2 ^ 131072 - 1) &&&
      (t5 >>> (base % row5.p)) &&& (t7 >>> (base % row7.p)) &&&
      (t11 >>> (base % row11.p)) &&& (t13 >>> (base % row13.p))
    step2 base tds m m == 0

private def chunkL2 (b : ℕ) : Bool :=
  let tds := tiledRows rowsHigh2
  let t12 := tile 12 514 14
  let t5 := tile row5.p row5.mask row5.depth
  let t7 := tile row7.p row7.mask row7.depth
  let t11 := tile row11.p row11.mask row11.depth
  let t13 := tile row13.p row13.mask row13.depth
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else
    let base := j * 131072
    let m0 := (t12 >>> (base % 12)) &&& (2 ^ 131072 - 1) &&& (t5 >>> (base % row5.p))
    let m1 := if 4 ≤ j then m0 &&& (t7 >>> (base % row7.p)) else m0
    let m2 := if 55 ≤ j then m1 &&& (t11 >>> (base % row11.p)) else m1
    let m3 := if 148 ≤ j then m2 &&& (t13 >>> (base % row13.p)) else m2
    step3 base tds m3 m3 m3 == 0

private def chunkL3 (b : ℕ) : Bool :=
  let tds := tiledRows rowsHigh3
  let t12 := tile 12 1088 14
  let t5 := tile row5.p row5.mask row5.depth
  let t7 := tile row7.p row7.mask row7.depth
  let t11 := tile row11.p row11.mask row11.depth
  let t13 := tile row13.p row13.mask row13.depth
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else
    let base := j * 131072
    let m0 := (t12 >>> (base % 12)) &&& (2 ^ 131072 - 1) &&& (t5 >>> (base % row5.p))
    let m1 := if 4 ≤ j then m0 &&& (t7 >>> (base % row7.p)) else m0
    let m2 := if 55 ≤ j then m1 &&& (t11 >>> (base % row11.p)) else m1
    let m3 := if 148 ≤ j then m2 &&& (t13 >>> (base % row13.p)) else m2
    step3 base tds m3 m3 m3 == 0

-- Synchronous PLift elaboration barriers keep peak RSS well below the 14 GiB cap.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL1_a_box : PLift (∀ b : Fin 64, chunkL1 b.val = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL1_b_box : PLift (∀ b : Fin 64, chunkL1 (64 + b.val) = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

private lemma highL1_cert (b : Fin 128) : chunkL1 b.val = true := by
  by_cases h : b.val < 64
  · exact highL1_a_box.down ⟨b.val, h⟩
  · have h' := highL1_b_box.down ⟨b.val - 64, by omega⟩
    rwa [show 64 + (b.val - 64) = b.val by omega] at h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL2_a_box : PLift (∀ b : Fin 64, chunkL2 b.val = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL2_b_box : PLift (∀ b : Fin 64, chunkL2 (64 + b.val) = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

private lemma highL2_cert (b : Fin 128) : chunkL2 b.val = true := by
  by_cases h : b.val < 64
  · exact highL2_a_box.down ⟨b.val, h⟩
  · have h' := highL2_b_box.down ⟨b.val - 64, by omega⟩
    rwa [show 64 + (b.val - 64) = b.val by omega] at h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL3_a_box : PLift (∀ b : Fin 64, chunkL3 b.val = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def highL3_b_box : PLift (∀ b : Fin 64, chunkL3 (64 + b.val) = true) :=
  PLift.up (by intro b; fin_cases b <;> decide +kernel)

private lemma highL3_cert (b : Fin 128) : chunkL3 b.val = true := by
  by_cases h : b.val < 64
  · exact highL3_a_box.down ⟨b.val, h⟩
  · have h' := highL3_b_box.down ⟨b.val - 64, by omega⟩
    rwa [show 64 + (b.val - 64) = b.val by omega] at h'

private lemma rowsHigh1_sublist : List.Sublist rowsHigh1 (rowsAll.drop 1) := by
  unfold rowsHigh1
  have h1 : List.Sublist ((rowsAll.take 34).drop 4) ((rowsAll.take 34).drop 1) := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, ← List.drop_drop]
    exact List.drop_sublist 3 _
  have h2 : List.Sublist ((rowsAll.take 34).drop 1) (rowsAll.drop 1) := by
    rw [List.drop_take]
    exact List.take_sublist _ _
  exact h1.trans h2

private lemma rowsHigh3_sublist : List.Sublist rowsHigh3 (rowsAll.drop 1) := by
  unfold rowsHigh3
  rw [List.drop_take]
  exact List.take_sublist _ _

theorem high_mod8_eq3_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824) (h8 : n % 8 = 3)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    ∃ P : Fin 2 → ℕ, Function.Injective P ∧
      ∀ i : Fin 2, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  let base := j * 131072
  have h3 : n % 3 ≠ 2 := by
    intro hm; have := hp4 3 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have hb5 : row5.mask.testBit (n % row5.p) = true :=
    valid_non_split_bit row5_valid fun hp ho ht => by
      have := hp4 _ hp ho ht; dsimp only [row5] at this; omega
  have hb7 : row7.mask.testBit (n % row7.p) = true :=
    valid_non_split_bit row7_valid fun hp ho ht => by
      have := hp4 _ hp ho ht; dsimp only [row7] at this; omega
  have hb11 : row11.mask.testBit (n % row11.p) = true :=
    valid_non_split_bit row11_valid fun hp ho ht => by
      have := hp4 _ hp ho ht; dsimp only [row11] at this; omega
  have hb13 : row13.mask.testBit (n % row13.p) = true :=
    valid_non_split_bit row13_valid fun hp ho ht => by
      have := hp4 _ hp ho ht; dsimp only [row13] at this; omega
  have h24 := mask24_bit (base := base) hk (by rw [hjk]; exact h8) (by rw [hjk]; exact h3)
  have ht5 := tile_row_bit (base := base) hk row5_valid (by rw [hjk]; exact hb5)
  have ht7 := tile_row_bit (base := base) hk row7_valid (by rw [hjk]; exact hb7)
  have ht11 := tile_row_bit (base := base) hk row11_valid (by rw [hjk]; exact hb11)
  have ht13 := tile_row_bit (base := base) hk row13_valid (by rw [hjk]; exact hb13)
  let m := (tile 24 524296 13 >>> (base % 24)) &&& (2 ^ 131072 - 1) &&&
    (tile row5.p row5.mask row5.depth >>> (base % row5.p)) &&&
    (tile row7.p row7.mask row7.depth >>> (base % row7.p)) &&&
    (tile row11.p row11.mask row11.depth >>> (base % row11.p)) &&&
    (tile row13.p row13.mask row13.depth >>> (base % row13.p))
  have hm : m.testBit k = true := by
    simp only [m, Nat.testBit_and, h24, ht5, ht7, ht11, ht13, Bool.and_self]
  have hchunk := highL1_cert ⟨j / 64, by omega⟩
  dsimp only [chunkL1] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
  have hzero : step2 base (tiledRows rowsHigh1) m m = 0 := hall
  have hvalid : ∀ d ∈ rowsHigh1, ValidRow d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    have hdrop : d ∈ rowsAll.drop 1 := rowsHigh1_sublist.subset hd
    have h4 := of_decide_eq_true ((List.all_eq_true.mp rowsAll_drop1_lt131072) d hdrop)
    exact ⟨rowAll_valid d (List.mem_of_mem_drop hdrop), by dsimp [base]; omega⟩
  have hlen : 2 ≤ (rowsHigh1.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    have hk' := step2_keeps base k hk rowsHigh1 hvalid m m 0
      (fun _ => hm) (fun _ => hm) (by rw [zero_add, hjk]; omega)
    rw [hzero] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  have hnodup : (rowsHigh1.map SieveRow.p).Nodup :=
    rowsAll_nodup.sublist ((rowsHigh1_sublist.trans (List.drop_sublist 1 rowsAll)).map SieveRow.p)
  exact exists_fin_of_hitList hnodup (fun d hd => (hvalid d hd).1) hlen

theorem high_mod4_eq1_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824) (h4 : n % 4 = 1)
    (hp6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6) :
    ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  let base := j * 131072
  have h3 : n % 3 ≠ 2 := by
    intro hm; have := hp6 3 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have hb5 : row5.mask.testBit (n % row5.p) = true :=
    valid_non_split_bit row5_valid fun hp ho ht => by
      have := hp6 _ hp ho ht; dsimp only [row5] at this; omega
  let m0 := (tile 12 514 14 >>> (base % 12)) &&& (2 ^ 131072 - 1) &&&
    (tile row5.p row5.mask row5.depth >>> (base % row5.p))
  let m1 := if 4 ≤ j then m0 &&& (tile row7.p row7.mask row7.depth >>> (base % row7.p)) else m0
  let m2 := if 55 ≤ j then m1 &&& (tile row11.p row11.mask row11.depth >>> (base % row11.p)) else m1
  let m3 := if 148 ≤ j then m2 &&& (tile row13.p row13.mask row13.depth >>> (base % row13.p)) else m2
  have hm0 : m0.testBit k = true := by
    have h12 := mask12_1_bit (base := base) hk (by rw [hjk]; exact h4) (by rw [hjk]; exact h3)
    have ht5 := tile_row_bit (base := base) hk row5_valid (by rw [hjk]; exact hb5)
    simp only [m0, Nat.testBit_and, h12, ht5, Bool.and_self]
  have hm1 : m1.testBit k = true := by
    dsimp only [m1]
    split_ifs with hj4
    · have hb7 : row7.mask.testBit (n % row7.p) = true :=
        valid_non_split_bit row7_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row7] at this; omega
      have ht7 := tile_row_bit (base := base) hk row7_valid (by rw [hjk]; exact hb7)
      simp only [Nat.testBit_and, hm0, ht7, Bool.and_self]
    · exact hm0
  have hm2 : m2.testBit k = true := by
    dsimp only [m2]
    split_ifs with hj55
    · have hb11 : row11.mask.testBit (n % row11.p) = true :=
        valid_non_split_bit row11_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row11] at this; omega
      have ht11 := tile_row_bit (base := base) hk row11_valid (by rw [hjk]; exact hb11)
      simp only [Nat.testBit_and, hm1, ht11, Bool.and_self]
    · exact hm1
  have hm3 : m3.testBit k = true := by
    dsimp only [m3]
    split_ifs with hj148
    · have hb13 : row13.mask.testBit (n % row13.p) = true :=
        valid_non_split_bit row13_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row13] at this; omega
      have ht13 := tile_row_bit (base := base) hk row13_valid (by rw [hjk]; exact hb13)
      simp only [Nat.testBit_and, hm2, ht13, Bool.and_self]
    · exact hm2
  have hchunk := highL2_cert ⟨j / 64, by omega⟩
  dsimp only [chunkL2] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
  have hzero : step3 base (tiledRows rowsHigh2) m3 m3 m3 = 0 := hall
  have hvalid : ∀ d ∈ rowsHigh2, ValidRow d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    have h4lt := of_decide_eq_true ((List.all_eq_true.mp rowsAll_drop1_lt131072) d hd)
    exact ⟨rowAll_valid d (List.mem_of_mem_drop hd), by dsimp [base]; omega⟩
  have hlen : 3 ≤ (rowsHigh2.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    have hk' := step3_keeps base k hk rowsHigh2 hvalid m3 m3 m3 0
      (fun _ => hm3) (fun _ => hm3) (fun _ => hm3) (by rw [zero_add, hjk]; omega)
    rw [hzero] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  have hnodup : (rowsHigh2.map SieveRow.p).Nodup :=
    rowsAll_nodup.sublist ((List.drop_sublist 1 rowsAll).map SieveRow.p)
  exact exists_fin_of_hitList hnodup (fun d hd => (hvalid d hd).1) hlen

theorem high_mod4_eq2_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824) (h4 : n % 4 = 2)
    (hp6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6) :
    ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  let base := j * 131072
  have h3 : n % 3 ≠ 2 := by
    intro hm; have := hp6 3 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have hb5 : row5.mask.testBit (n % row5.p) = true :=
    valid_non_split_bit row5_valid fun hp ho ht => by
      have := hp6 _ hp ho ht; dsimp only [row5] at this; omega
  let m0 := (tile 12 1088 14 >>> (base % 12)) &&& (2 ^ 131072 - 1) &&&
    (tile row5.p row5.mask row5.depth >>> (base % row5.p))
  let m1 := if 4 ≤ j then m0 &&& (tile row7.p row7.mask row7.depth >>> (base % row7.p)) else m0
  let m2 := if 55 ≤ j then m1 &&& (tile row11.p row11.mask row11.depth >>> (base % row11.p)) else m1
  let m3 := if 148 ≤ j then m2 &&& (tile row13.p row13.mask row13.depth >>> (base % row13.p)) else m2
  have hm0 : m0.testBit k = true := by
    have h12 := mask12_2_bit (base := base) hk (by rw [hjk]; exact h4) (by rw [hjk]; exact h3)
    have ht5 := tile_row_bit (base := base) hk row5_valid (by rw [hjk]; exact hb5)
    simp only [m0, Nat.testBit_and, h12, ht5, Bool.and_self]
  have hm1 : m1.testBit k = true := by
    dsimp only [m1]
    split_ifs with hj4
    · have hb7 : row7.mask.testBit (n % row7.p) = true :=
        valid_non_split_bit row7_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row7] at this; omega
      have ht7 := tile_row_bit (base := base) hk row7_valid (by rw [hjk]; exact hb7)
      simp only [Nat.testBit_and, hm0, ht7, Bool.and_self]
    · exact hm0
  have hm2 : m2.testBit k = true := by
    dsimp only [m2]
    split_ifs with hj55
    · have hb11 : row11.mask.testBit (n % row11.p) = true :=
        valid_non_split_bit row11_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row11] at this; omega
      have ht11 := tile_row_bit (base := base) hk row11_valid (by rw [hjk]; exact hb11)
      simp only [Nat.testBit_and, hm1, ht11, Bool.and_self]
    · exact hm1
  have hm3 : m3.testBit k = true := by
    dsimp only [m3]
    split_ifs with hj148
    · have hb13 : row13.mask.testBit (n % row13.p) = true :=
        valid_non_split_bit row13_valid fun hp ho ht => by
          have := hp6 _ hp ho ht; dsimp only [row13] at this; omega
      have ht13 := tile_row_bit (base := base) hk row13_valid (by rw [hjk]; exact hb13)
      simp only [Nat.testBit_and, hm2, ht13, Bool.and_self]
    · exact hm2
  have hchunk := highL3_cert ⟨j / 64, by omega⟩
  dsimp only [chunkL3] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
  have hzero : step3 base (tiledRows rowsHigh3) m3 m3 m3 = 0 := hall
  have hvalid : ∀ d ∈ rowsHigh3, ValidRow d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    have hdrop : d ∈ rowsAll.drop 1 := rowsHigh3_sublist.subset hd
    have h4lt := of_decide_eq_true ((List.all_eq_true.mp rowsAll_drop1_lt131072) d hdrop)
    exact ⟨rowAll_valid d (List.mem_of_mem_drop hdrop), by dsimp [base]; omega⟩
  have hlen : 3 ≤ (rowsHigh3.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    have hk' := step3_keeps base k hk rowsHigh3 hvalid m3 m3 m3 0
      (fun _ => hm3) (fun _ => hm3) (fun _ => hm3) (by rw [zero_add, hjk]; omega)
    rw [hzero] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  have hnodup : (rowsHigh3.map SieveRow.p).Nodup :=
    rowsAll_nodup.sublist ((rowsHigh3_sublist.trans (List.drop_sublist 1 rowsAll)).map SieveRow.p)
  exact exists_fin_of_hitList hnodup (fun d hd => (hvalid d hd).1) hlen

end HighSieve223732

namespace HighTail223732

theorem mod8_cases_of_isTerm {n : ℕ} (hterm : Prim223732.IsTerm n) :
    n % 8 = 3 ∨ n % 4 = 1 ∨ n % 4 = 2 := by
  obtain ⟨t, hset⟩ := Set.encard_eq_one.mp hterm.2
  have ht : t ∈ Prim223732.reps n := by rw [hset]; exact Set.mem_singleton t
  obtain ⟨_, _, _, hsum, hgcd⟩ := ht
  by_cases h4 : n % 4 = 0
  · exfalso
    have sq4 : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      intro x
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hx with h | h
      · left; have hq : x = 2 * (x / 2) := by omega
        rw [hq]; ring_nf; omega
      · right; have hq : x = 2 * (x / 2) + 1 := by omega
        rw [hq]; ring_nf; omega
    have hmod2 : ∀ x : ℕ, x ^ 2 % 4 = 0 → 2 ∣ x := by
      intro x hx
      apply Nat.dvd_of_mod_eq_zero
      by_contra! hm
      have hq : x = 2 * (x / 2) + 1 := by omega
      rw [hq] at hx; ring_nf at hx; omega
    have h1 := sq4 t.1
    have h2 := sq4 t.2.1
    have h3 := sq4 t.2.2
    have hd : 2 ∣ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) :=
      Nat.dvd_gcd (hmod2 t.1 (by omega)) (Nat.dvd_gcd (hmod2 t.2.1 (by omega)) (hmod2 t.2.2 (by omega)))
    rw [hgcd] at hd
    omega
  · by_cases h7 : n % 8 = 7
    · exfalso
      have sq8 : ∀ x : ℕ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
        intro x
        have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx with h | h | h | h <;> (have hq : x = 4 * (x / 4) + x % 4 := by omega)
        · left; rw [hq, h]; ring_nf; omega
        · right; left; rw [hq, h]; ring_nf; omega
        · right; right; rw [hq, h]; ring_nf; omega
        · right; left; rw [hq, h]; ring_nf; omega
      have h1 := sq8 t.1
      have h2 := sq8 t.2.1
      have h3 := sq8 t.2.2
      omega
    · omega

theorem contra_ge_131072 {n : ℕ} (hge : 131072 ≤ n) (hterm : Prim223732.IsTerm n) : False := by
  obtain ⟨V, hVre, hVnorm, hVprim⟩ :=
    WalkInd1.init_of_encard_eq_one (S := Prim223732.reps n) (fun _ => Iff.rfl) hterm.2
  have hmod := mod8_cases_of_isTerm hterm
  have hp6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6 := by
    intro p hp ho ⟨t, ht, hd⟩
    by_contra! hlt
    obtain ⟨W, _, hW, hno, hrev⟩ := WalkTheory.walk hp ho ht hd hlt V hVre hVnorm hVprim
    exact WalkInd1.contra_from_walk_six_rev
      (S := Prim223732.reps n) (fun _ => Iff.rfl) hterm.2 W hW hno hrev
  have hno3 : ¬ ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
    rintro ⟨P, hinj, hP⟩
    obtain ⟨W, hW, hno⟩ := WalkTheory.many P hinj hP V hVre hVnorm hVprim
    exact WalkInd1.contra_five_pos
      (S := Prim223732.reps n) (fun _ => Iff.rfl) hterm.2 W hW hno
  by_cases hlt : n < 1073741824
  · rcases hmod with h8 | h1 | h2
    · have hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
          (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4 := by
        intro p hp ho ⟨t, ht, hd⟩
        by_contra! hlt4
        obtain ⟨W, _, hW, hno, _⟩ := WalkTheory.walk hp ho ht hd hlt4 V hVre hVnorm hVprim
        exact WalkInd1.contra_from_walk_four (show n % 4 = 3 by omega)
          (S := Prim223732.reps n) (fun _ => Iff.rfl) hterm.2 W hW hno
      have hno2 : ¬ ∃ P : Fin 2 → ℕ, Function.Injective P ∧
          ∀ i : Fin 2, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
            ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
        rintro ⟨P, hinj, hP⟩
        obtain ⟨W, hW, hno⟩ :=
          WalkTheory.many_three (show n % 4 = 3 by omega) P hinj hP V hVre hVnorm hVprim
        exact WalkInd1.contra_five_pos
          (S := Prim223732.reps n) (fun _ => Iff.rfl) hterm.2 W hW hno
      exact hno2 (HighSieve223732.high_mod8_eq3_apply hge hlt h8 hp4)
    · exact hno3 (HighSieve223732.high_mod4_eq1_apply hge hlt h1 hp6)
    · exact hno3 (HighSieve223732.high_mod4_eq2_apply hge hlt h2 hp6)
  · have hge30 : 2 ^ 30 ≤ n := by omega
    have hfour : ¬ 4 ∣ n := by omega
    have hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
        (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8 := by
      intro p hp ho ht
      have h6 := hp6 p hp ho ht
      have hpow : p ^ 6 ≤ p ^ 8 := Nat.pow_le_pow_right hp.pos (by decide)
      omega
    have hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
        ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
          ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
      rintro ⟨P, hinj, hP⟩
      exact hno3 ⟨fun i => P i.castSucc, fun i j hij => Fin.castSucc_injective 3 (hinj hij),
        fun i => hP i.castSucc⟩
    exact A223734DetBridge.contra_large_of_count_223 hge30 hfour hp8 hno4
      (fun X hX P hP => PackingTheory223732.count_split_of_term1 (by omega) hX hterm P hP)

end HighTail223732

theorem OMA.solution : type_of% @OMA.S_oeis_a094740.main := by
  ext n
  by_cases hle : n ≤ 793
  · exact Low094740.small n hle
  · constructor
    · intro ht
      exfalso
      have hprim : Prim223732.IsTerm n := GcdTheory.primitive ht
      by_cases h4000 : n ≤ 4000
      · exact Low223732.small.2 n (by omega) h4000 hprim
      · by_cases h131 : n < 131072
        · have hmod := HighTail223732.mod8_cases_of_isTerm hprim
          exact Low223732.packed (by omega) h131 (by omega) (by omega) hprim
        · exact HighTail223732.contra_ge_131072 (by omega) hprim
    · intro hmem
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
