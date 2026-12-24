import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Replays four RUP proofs after identifying reflected board positions.
namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2
private def literal (c : Nat → Bool) (l : Nat) : Prop :=
  c (l / 2) = (l % 2 == 1)

private def flip (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

private theorem flip_false (c : Nat → Bool) {l : Nat} (h : literal c l) :
    ¬ literal c (flip l) := by
  unfold literal at h ⊢
  unfold flip
  split <;> rename_i hParity
  · rw [show (l + 1) / 2 = l / 2 by omega, show (l + 1) % 2 = 1 by omega, h]
    simp [hParity]
  · rw [show (l - 1) / 2 = l / 2 by omega, show (l - 1) % 2 = 0 by omega, h]
    simp [show l % 2 = 1 by omega]

private def Satisfied (c : Nat → Bool) (m : Nat) : Prop :=
  ∃ l, m.testBit l = true ∧ literal c l

private def Falsified (c : Nat → Bool) (m : Nat) : Prop :=
  ∀ l, m.testBit l = true → ¬ literal c l

private inductive Valid (c : Nat → Bool) : List Nat → Prop
  | nil : Valid c []
  | cons : Satisfied c m → Valid c ms → Valid c (m :: ms)

private def remaining (clause knownFalse : Nat) : Nat := clause ^^^ (clause &&& knownFalse)

private theorem remaining_sat {c : Nat → Bool} {clause knownFalse : Nat}
    (hs : Satisfied c clause) (hf : Falsified c knownFalse) :
    Satisfied c (remaining clause knownFalse) := by
  obtain ⟨l, hl, ht⟩ := hs
  have hm : knownFalse.testBit l = false := by
    cases h : knownFalse.testBit l
    · rfl
    · exact (hf l h ht).elim
  exact ⟨l, by simp [remaining, hl, hm], ht⟩

private theorem pow_sat {c : Nat → Bool} {l : Nat}
    (h : Satisfied c (2 ^ l)) : literal c l := by
  obtain ⟨j, hj, ht⟩ := h
  have : l = j := by simpa [Nat.testBit_two_pow] using hj
  rwa [this]

private def parityMask (odd : Bool) : Nat :=
  if odd then
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  else
    0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem parity_of_bit (odd : Bool) (l : Nat) (h : (parityMask odd).testBit l = true) :
    l % 2 = (if odd then 1 else 0) := by
  have small : parityMask odd < 2 ^ 640 := by cases odd <;> decide +kernel
  have hl : l < 640 := by
    by_contra! hn
    have hle : 2 ^ 640 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hn
    rw [Nat.testBit_lt_two_pow (small.trans_le hle)] at h
    contradiction
  have bits : ∀ j : Fin 640,
      (parityMask odd).testBit j.val = (j.val % 2 == (if odd then 1 else 0)) := by
    cases odd <;> decide +kernel
  have he := bits ⟨l, hl⟩
  exact beq_iff_eq.mp (he ▸ h)

private def swapMask (r : Nat) : Nat :=
  ((r &&& parityMask false) <<< 1) ||| ((r &&& parityMask true) >>> 1)

private theorem swap_false {c : Nat → Bool} {r : Nat}
    (hp : r.isPowerOfTwo) (hs : Satisfied c r) : Falsified c (swapMask r) := by
  obtain ⟨l, rfl⟩ := hp
  have hLit := pow_sat hs
  intro j hj
  simp only [swapMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  have heq : flip l = j := by
    rcases hj with ⟨hle, he, hEven⟩ | ⟨he, hOdd⟩
    · have hParity := parity_of_bit false _ hEven
      have h : l % 2 = 0 := by simpa [← he] using hParity
      simp [flip, h]
      omega
    · have hParity := parity_of_bit true _ hOdd
      have h : l % 2 = 1 := by simpa [← he] using hParity
      simp [flip, h]
      omega
  rw [← heq]
  exact flip_false c hLit

private theorem union_false {c : Nat → Bool} {r s : Nat}
    (hr : Falsified c r) (hs : Falsified c s) : Falsified c (r ||| s) := by
  intro l hl
  simp only [Nat.testBit_or, Bool.or_eq_true] at hl
  exact hl.elim (hr l) (hs l)

private def rup : List Nat → Nat → Bool
  | [], _ => false
  | m :: ms, knownFalse =>
    let r := remaining m knownFalse
    if r = 0 then true
    else if (r &&& (r - 1)) = 0 then rup ms (knownFalse ||| swapMask r)
    else false

private theorem rup_false {c : Nat → Bool} {ms : List Nat} (hs : Valid c ms)
    {m : Nat} (hm : Falsified c m) (hc : rup ms m = true) : False := by
  induction hs generalizing m with
  | nil => simp [rup] at hc
  | @cons cl rest hCl hRest ih =>
    have hSat := remaining_sat hCl hm
    simp only [rup] at hc
    split at hc
    · rename_i hz
      rw [hz] at hSat
      simp [Satisfied] at hSat
    · rename_i hn
      split at hc
      · rename_i hs
        have hp := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp hs
        exact ih (union_false hm (swap_false hp hSat)) hc
      · contradiction

private theorem rup_sound {c : Nat → Bool} {ms : List Nat} {m : Nat} (hs : Valid c ms)
    (hc : rup ms m = true) : Satisfied c m := by
  classical
  by_contra hn
  have hFalse : Falsified c m := fun l hb hl => hn ⟨l, hb, hl⟩
  exact rup_false hs hFalse hc

private def point (x : Nat) (b : Bool) : Nat := 2 * x + if b then 1 else 0

private theorem point_literal (c : Nat → Bool) (x : Nat) (b : Bool) :
    literal c (point x b) ↔ c x = b := by
  cases b with
  | false =>
    change c ((2 * x) / 2) = ((2 * x) % 2 == 1) ↔ c x = false
    rw [show (2 * x) / 2 = x by omega, show (2 * x) % 2 = 0 by omega]
    rfl
  | true =>
    change c ((2 * x + 1) / 2) = ((2 * x + 1) % 2 == 1) ↔ c x = true
    rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    rfl

private def pack (ls : List Nat) : Nat :=
  ls.foldr (fun l m => (1 <<< l) ||| m) 0

private theorem pack_bit {ls : List Nat} {l : Nat} (hl : l ∈ ls) :
    (pack ls).testBit l = true := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at hl
    change ((1 <<< x) ||| pack xs).testBit l = true
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
    rcases hl with rfl | hl
    · exact Or.inl (by simp)
    · exact Or.inr (ih hl)

private theorem pack_sat {c : Nat → Bool} {ls : List Nat} {x : Nat} {b : Bool}
    (hl : point x b ∈ ls) (hx : c x = b) : Satisfied c (pack ls) :=
  ⟨point x b, pack_bit hl, (point_literal c x b).mpr hx⟩

private def width (b : Bool) : Nat := if b then 2 else 16



private def Avoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → a + width b * d < 279 →
    ¬ ∀ t : Nat, t ≤ width b → c (a + t * d) = b

private def Symmetric (c : Nat → Bool) : Prop :=
  ∀ i : Nat, i < 279 → c (278 - i) = c i

private def folded (i : Nat) : Nat := min i (278 - i)

private theorem folded_color {c : Nat → Bool} (h : Symmetric c) {i : Nat} (hi : i < 279) :
    c (folded i) = c i := by
  unfold folded
  by_cases hle : i ≤ 278 - i
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega)]
    exact h i hi

private def validCode (code : Nat) : Bool :=
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  decide (0 < d ∧ a + width b * d < 279)

private def foldedClause (code : Nat) : Nat :=
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  pack ((List.range (width b + 1)).map (fun t => point (folded (a + t * d)) (!b)))

private theorem unit_sat {c : Nat → Bool} {i : Nat} {b : Bool} (h : c i = b) :
    Satisfied c (pack [point i b]) := pack_sat (by simp) h

private theorem folded_sat {c : Nat → Bool} (hav : Avoid c) (hs : Symmetric c)
    {code : Nat} (hc : validCode code = true) : Satisfied c (foldedClause code) := by
  classical
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  change decide (0 < d ∧ a + width b * d < 279) = true at hc
  obtain ⟨hd, hab⟩ := of_decide_eq_true hc
  have hn : ¬ ∀ t : Nat, t ≤ width b → c (a + t * d) = b := hav b a d hd hab
  push Not at hn
  obtain ⟨t, ht, hne⟩ := hn
  have hmul := Nat.mul_le_mul_right d ht
  have hlt : a + t * d < 279 := by omega
  have hcolor : c (folded (a + t * d)) = !b :=
    (folded_color hs hlt).trans (Bool.eq_not_of_ne hne)
  have ht' : t < width b + 1 := by omega
  exact pack_sat (List.mem_map.mpr ⟨t, List.mem_range.mpr ht', rfl⟩) hcolor

private theorem empty_unsat {c : Nat → Bool} (h : Satisfied c 0) : False := by
  simp [Satisfied] at h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem edge274 {c : Nat → Bool} (hav : Avoid c) (hs : Symmetric c)
    (he : c 274 = true) (ht : ∀ j : Nat, 274 < j → j < 279 → c j = false)
    (h126 : c 126 = true) (h128 : c 128 = true) : False := by
  have input (code) (hc) := folded_sat hav hs (code := code) hc
  have t1 := input 1208 (by decide +kernel)
  have t2 := input 1212 (by decide +kernel)
  have t3 := input 1216 (by decide +kernel)
  have t4 := input 1218 (by decide +kernel)
  have t5 := input 1220 (by decide +kernel)
  have t6 := input 1222 (by decide +kernel)
  have t7 := input 1226 (by decide +kernel)
  have t8 := input 1228 (by decide +kernel)
  have t9 := input 1230 (by decide +kernel)
  have t10 := input 1234 (by decide +kernel)
  have t11 := input 1238 (by decide +kernel)
  have t12 := input 1242 (by decide +kernel)
  have t13 := input 2124 (by decide +kernel)
  have t14 := input 2128 (by decide +kernel)
  have t15 := input 2132 (by decide +kernel)
  have t16 := input 2176 (by decide +kernel)
  have t17 := input 2192 (by decide +kernel)
  have t18 := input 2196 (by decide +kernel)
  have t19 := input 2204 (by decide +kernel)
  have t20 := input 2212 (by decide +kernel)
  have t21 := input 2228 (by decide +kernel)
  have t22 := input 2232 (by decide +kernel)
  have t23 := input 3184 (by decide +kernel)
  have t24 := input 3196 (by decide +kernel)
  have t25 := input 3214 (by decide +kernel)
  have t26 := input 4136 (by decide +kernel)
  have t27 := input 4212 (by decide +kernel)
  have t28 := input 4242 (by decide +kernel)
  have t29 := input 5202 (by decide +kernel)
  have t30 := input 5220 (by decide +kernel)
  have t31 := input 5244 (by decide +kernel)
  have t32 := input 5250 (by decide +kernel)
  have t33 := input 5254 (by decide +kernel)
  have t34 := input 6192 (by decide +kernel)
  have t35 := input 6196 (by decide +kernel)
  have t36 := input 7220 (by decide +kernel)
  have t37 := input 7254 (by decide +kernel)
  have t38 := input 7260 (by decide +kernel)
  have t39 := input 7274 (by decide +kernel)
  have t40 := input 7288 (by decide +kernel)
  have t41 := input 7296 (by decide +kernel)
  have t42 := input 7302 (by decide +kernel)
  have t43 := input 7310 (by decide +kernel)
  have t44 := input 7316 (by decide +kernel)
  have t45 := input 7324 (by decide +kernel)
  have t46 := input 8196 (by decide +kernel)
  have t47 := input 8280 (by decide +kernel)
  have t48 := input 8292 (by decide +kernel)
  have t49 := input 8296 (by decide +kernel)
  have t50 := input 8308 (by decide +kernel)
  have t51 := input 8312 (by decide +kernel)
  have t52 := input 8324 (by decide +kernel)
  have t53 := input 8328 (by decide +kernel)
  have t54 := input 8340 (by decide +kernel)
  have t55 := input 9348 (by decide +kernel)
  have t56 := input 10246 (by decide +kernel)
  have t57 := input 10330 (by decide +kernel)
  have t58 := input 10334 (by decide +kernel)
  have t59 := input 10342 (by decide +kernel)
  have t60 := input 11264 (by decide +kernel)
  have t61 := input 11308 (by decide +kernel)
  have t62 := input 11332 (by decide +kernel)
  have t63 := input 11346 (by decide +kernel)
  have t64 := input 11356 (by decide +kernel)
  have t65 := input 12292 (by decide +kernel)
  have t66 := input 12364 (by decide +kernel)
  have t67 := input 13312 (by decide +kernel)
  have t68 := input 13316 (by decide +kernel)
  have t69 := input 13348 (by decide +kernel)
  have t70 := input 13364 (by decide +kernel)
  have t71 := input 14352 (by decide +kernel)
  have t72 := input 15366 (by decide +kernel)
  have t73 := input 15384 (by decide +kernel)
  have t74 := input 15396 (by decide +kernel)
  have t75 := input 4274 (by decide +kernel)
  have t76 := input 4278 (by decide +kernel)
  have t77 := input 5288 (by decide +kernel)
  have t78 := input 1282 (by decide +kernel)
  have t79 := input 4290 (by decide +kernel)
  have t80 := input 1284 (by decide +kernel)
  have t81 := input 4298 (by decide +kernel)
  have t82 := input 4302 (by decide +kernel)
  have t83 := input 5308 (by decide +kernel)
  have t84 := input 6308 (by decide +kernel)
  have t85 := input 8318 (by decide +kernel)
  have t86 := input 9332 (by decide +kernel)
  have t87 := input 10328 (by decide +kernel)
  have t88 := input 1286 (by decide +kernel)
  have t89 := input 2294 (by decide +kernel)
  have t90 := input 3302 (by decide +kernel)
  have t91 := input 4306 (by decide +kernel)
  have t92 := input 4310 (by decide +kernel)
  have t93 := input 6320 (by decide +kernel)
  have t94 := input 6326 (by decide +kernel)
  have t95 := input 7334 (by decide +kernel)
  have t96 := input 8334 (by decide +kernel)
  have t97 := input 8342 (by decide +kernel)
  have t98 := input 9350 (by decide +kernel)
  have t99 := input 10348 (by decide +kernel)
  have t100 := input 12374 (by decide +kernel)
  have t101 := input 14376 (by decide +kernel)
  have t102 := input 15398 (by decide +kernel)
  have t103 := input 16390 (by decide +kernel)
  have t104 := input 16406 (by decide +kernel)
  have t105 := input 17414 (by decide +kernel)
  have t106 := input 1189 (by decide +kernel)
  have t107 := input 1191 (by decide +kernel)
  have t108 := input 1215 (by decide +kernel)
  have t109 := input 1217 (by decide +kernel)
  have t110 := input 1219 (by decide +kernel)
  have t111 := input 1239 (by decide +kernel)
  have t112 := input 1243 (by decide +kernel)
  have t113 := input 1247 (by decide +kernel)
  have t114 := input 1257 (by decide +kernel)
  have t115 := input 1263 (by decide +kernel)
  have t116 := input 1277 (by decide +kernel)
  have t117 := input 1287 (by decide +kernel)
  have t118 := input 1289 (by decide +kernel)
  have t119 := input 1291 (by decide +kernel)
  have t120 := input 1295 (by decide +kernel)
  have t121 := input 2217 (by decide +kernel)
  have t122 := input 2225 (by decide +kernel)
  have t123 := input 2239 (by decide +kernel)
  have t124 := input 2243 (by decide +kernel)
  have t125 := input 2247 (by decide +kernel)
  have t126 := input 2251 (by decide +kernel)
  have t127 := input 2263 (by decide +kernel)
  have t128 := input 2269 (by decide +kernel)
  have t129 := input 2271 (by decide +kernel)
  have t130 := input 2277 (by decide +kernel)
  have t131 := input 2287 (by decide +kernel)
  have t132 := input 2297 (by decide +kernel)
  have t133 := input 2301 (by decide +kernel)
  have t134 := input 2307 (by decide +kernel)
  have t135 := input 3237 (by decide +kernel)
  have t136 := input 3243 (by decide +kernel)
  have t137 := input 3291 (by decide +kernel)
  have t138 := input 3297 (by decide +kernel)
  have t139 := input 3313 (by decide +kernel)
  have t140 := input 3317 (by decide +kernel)
  have t141 := input 3319 (by decide +kernel)
  have t142 := input 3323 (by decide +kernel)
  have t143 := input 3325 (by decide +kernel)
  have t144 := input 3329 (by decide +kernel)
  have t145 := input 4197 (by decide +kernel)
  have t146 := input 4257 (by decide +kernel)
  have t147 := input 4265 (by decide +kernel)
  have t148 := input 4273 (by decide +kernel)
  have t149 := input 4287 (by decide +kernel)
  have t150 := input 4295 (by decide +kernel)
  have t151 := input 4319 (by decide +kernel)
  have t152 := input 4327 (by decide +kernel)
  have t153 := input 4333 (by decide +kernel)
  have t154 := input 4339 (by decide +kernel)
  have t155 := input 4347 (by decide +kernel)
  have t156 := input 4353 (by decide +kernel)
  have t157 := input 5303 (by decide +kernel)
  have t158 := input 5353 (by decide +kernel)
  have t159 := input 5357 (by decide +kernel)
  have t160 := input 5363 (by decide +kernel)
  have t161 := input 5367 (by decide +kernel)
  have t162 := input 5373 (by decide +kernel)
  have t163 := input 6297 (by decide +kernel)
  have t164 := input 6339 (by decide +kernel)
  have t165 := input 6343 (by decide +kernel)
  have t166 := input 6351 (by decide +kernel)
  have t167 := input 6363 (by decide +kernel)
  have t168 := input 6367 (by decide +kernel)
  have t169 := input 6373 (by decide +kernel)
  have t170 := input 6389 (by decide +kernel)
  have t171 := input 6403 (by decide +kernel)
  have t172 := input 7339 (by decide +kernel)
  have t173 := input 7393 (by decide +kernel)
  have t174 := input 7397 (by decide +kernel)
  have t175 := input 7399 (by decide +kernel)
  have t176 := input 7407 (by decide +kernel)
  have t177 := input 7411 (by decide +kernel)
  have t178 := input 7425 (by decide +kernel)
  have t179 := input 8375 (by decide +kernel)
  have t180 := input 8399 (by decide +kernel)
  have t181 := input 8407 (by decide +kernel)
  have t182 := input 8413 (by decide +kernel)
  have t183 := input 8417 (by decide +kernel)
  have t184 := input 8419 (by decide +kernel)
  have t185 := input 8429 (by decide +kernel)
  have t186 := input 8433 (by decide +kernel)
  have t187 := input 8435 (by decide +kernel)
  have t188 := input 8445 (by decide +kernel)
  have t189 := input 9395 (by decide +kernel)
  have t190 := input 9397 (by decide +kernel)
  have t191 := input 9423 (by decide +kernel)
  have t192 := input 9437 (by decide +kernel)
  have t193 := input 9451 (by decide +kernel)
  have t194 := input 9455 (by decide +kernel)
  have t195 := input 9469 (by decide +kernel)
  have t196 := input 9473 (by decide +kernel)
  have t197 := input 10385 (by decide +kernel)
  have t198 := input 10427 (by decide +kernel)
  have t199 := input 10435 (by decide +kernel)
  have t200 := input 10447 (by decide +kernel)
  have t201 := input 10457 (by decide +kernel)
  have t202 := input 10473 (by decide +kernel)
  have t203 := input 11489 (by decide +kernel)
  have t204 := input 11493 (by decide +kernel)
  have t205 := input 11495 (by decide +kernel)
  have t206 := input 12471 (by decide +kernel)
  have t207 := input 12483 (by decide +kernel)
  have t208 := input 12487 (by decide +kernel)
  have t209 := input 12507 (by decide +kernel)
  have t210 := input 12541 (by decide +kernel)
  have t211 := input 13485 (by decide +kernel)
  have t212 := input 13523 (by decide +kernel)
  have t213 := input 13529 (by decide +kernel)
  have t214 := input 14473 (by decide +kernel)
  have t215 := input 14501 (by decide +kernel)
  have t216 := input 14503 (by decide +kernel)
  have t217 := input 14507 (by decide +kernel)
  have t218 := input 14519 (by decide +kernel)
  have t219 := input 14527 (by decide +kernel)
  have t220 := input 14533 (by decide +kernel)
  have t221 := input 14539 (by decide +kernel)
  have t222 := input 14543 (by decide +kernel)
  have t223 := input 14555 (by decide +kernel)
  have t224 := input 14565 (by decide +kernel)
  have t225 := input 14567 (by decide +kernel)
  have t226 := input 14571 (by decide +kernel)
  have t227 := input 14581 (by decide +kernel)
  have t228 := input 15481 (by decide +kernel)
  have t229 := input 15525 (by decide +kernel)
  have t230 := input 15537 (by decide +kernel)
  have t231 := input 15553 (by decide +kernel)
  have t232 := input 15557 (by decide +kernel)
  have t233 := input 15559 (by decide +kernel)
  have t234 := input 15567 (by decide +kernel)
  have t235 := input 15583 (by decide +kernel)
  have t236 := input 15587 (by decide +kernel)
  have t237 := input 15589 (by decide +kernel)
  have t238 := input 15599 (by decide +kernel)
  have t239 := input 15601 (by decide +kernel)
  have t240 := input 15605 (by decide +kernel)
  have t241 := input 16393 (by decide +kernel)
  have t242 := input 16501 (by decide +kernel)
  have t243 := input 16505 (by decide +kernel)
  have t244 := input 16519 (by decide +kernel)
  have t245 := input 16551 (by decide +kernel)
  have t246 := input 16577 (by decide +kernel)
  have t247 := input 16579 (by decide +kernel)
  have t248 := input 16587 (by decide +kernel)
  have t249 := input 16603 (by decide +kernel)
  have t250 := input 16605 (by decide +kernel)
  have t251 := input 16609 (by decide +kernel)
  have t252 := input 16611 (by decide +kernel)
  have t253 := input 16619 (by decide +kernel)
  have t254 := input 16621 (by decide +kernel)
  have t255 := input 16627 (by decide +kernel)
  have t256 := input 17517 (by decide +kernel)
  have t257 := input 17523 (by decide +kernel)
  have t258 := input 17567 (by decide +kernel)
  have t259 := input 17593 (by decide +kernel)
  have t260 := input 17599 (by decide +kernel)
  have t261 := input 17603 (by decide +kernel)
  have t262 := input 17605 (by decide +kernel)
  have t263 := input 17625 (by decide +kernel)
  have t264 := input 17627 (by decide +kernel)
  have t265 := input 17631 (by decide +kernel)
  have t266 := input 17641 (by decide +kernel)
  have t267 := input 17645 (by decide +kernel)
  have t268 := input 17647 (by decide +kernel)
  have t269 := input 18591 (by decide +kernel)
  have t270 := input 18613 (by decide +kernel)
  have t271 := input 18617 (by decide +kernel)
  have t272 := input 18619 (by decide +kernel)
  have t273 := input 18623 (by decide +kernel)
  have t274 := input 18627 (by decide +kernel)
  have t275 := input 18649 (by decide +kernel)
  have t276 := input 18653 (by decide +kernel)
  have t277 := input 18655 (by decide +kernel)
  have t278 := input 18659 (by decide +kernel)
  have t279 := input 18665 (by decide +kernel)
  have t280 := input 19617 (by decide +kernel)
  have t281 := input 19633 (by decide +kernel)
  have t282 := input 19637 (by decide +kernel)
  have t283 := input 19649 (by decide +kernel)
  have t284 := input 19655 (by decide +kernel)
  have t285 := input 19671 (by decide +kernel)
  have t286 := input 19675 (by decide +kernel)
  have t287 := input 19681 (by decide +kernel)
  have t288 := input 19685 (by decide +kernel)
  have t289 := input 19687 (by decide +kernel)
  have t290 := input 19691 (by decide +kernel)
  have t291 := input 20625 (by decide +kernel)
  have t292 := input 20647 (by decide +kernel)
  have t293 := input 20657 (by decide +kernel)
  have t294 := input 20665 (by decide +kernel)
  have t295 := input 20671 (by decide +kernel)
  have t296 := input 20675 (by decide +kernel)
  have t297 := input 20687 (by decide +kernel)
  have t298 := input 20705 (by decide +kernel)
  have t299 := input 20711 (by decide +kernel)
  have t300 := input 21639 (by decide +kernel)
  have t301 := input 21677 (by decide +kernel)
  have t302 := input 21687 (by decide +kernel)
  have t303 := input 21689 (by decide +kernel)
  have t304 := input 21715 (by decide +kernel)
  have t305 := input 21719 (by decide +kernel)
  have t306 := input 21721 (by decide +kernel)
  have t307 := input 21725 (by decide +kernel)
  have t308 := input 21733 (by decide +kernel)
  have t309 := input 21735 (by decide +kernel)
  have t310 := input 23687 (by decide +kernel)
  have t311 := input 23713 (by decide +kernel)
  have t312 := input 23725 (by decide +kernel)
  have t313 := input 23729 (by decide +kernel)
  have t314 := input 23733 (by decide +kernel)
  have t315 := input 23743 (by decide +kernel)
  have t316 := input 23745 (by decide +kernel)
  have t317 := input 23749 (by decide +kernel)
  have t318 := input 23751 (by decide +kernel)
  have t319 := input 23759 (by decide +kernel)
  have t320 := input 23771 (by decide +kernel)
  have t321 := input 23775 (by decide +kernel)
  have t322 := input 23779 (by decide +kernel)
  have t323 := input 23781 (by decide +kernel)
  have t324 := input 24663 (by decide +kernel)
  have t325 := input 24705 (by decide +kernel)
  have t326 := input 24743 (by decide +kernel)
  have t327 := input 24747 (by decide +kernel)
  have t328 := input 24779 (by decide +kernel)
  have t329 := input 24781 (by decide +kernel)
  have t330 := input 24785 (by decide +kernel)
  have t331 := input 24787 (by decide +kernel)
  have t332 := input 24801 (by decide +kernel)
  have t333 := input 25685 (by decide +kernel)
  have t334 := input 25693 (by decide +kernel)
  have t335 := input 25753 (by decide +kernel)
  have t336 := input 25793 (by decide +kernel)
  have t337 := input 25807 (by decide +kernel)
  have t338 := input 27771 (by decide +kernel)
  have t339 := input 27777 (by decide +kernel)
  have t340 := input 27793 (by decide +kernel)
  have t341 := input 27797 (by decide +kernel)
  have t342 := input 27813 (by decide +kernel)
  have t343 := input 27815 (by decide +kernel)
  have t344 := input 27825 (by decide +kernel)
  have t345 := input 27831 (by decide +kernel)
  have t346 := input 27841 (by decide +kernel)
  have t347 := input 27845 (by decide +kernel)
  have t348 := input 27847 (by decide +kernel)
  have t349 := input 27851 (by decide +kernel)
  have t350 := input 27859 (by decide +kernel)
  have t351 := input 27867 (by decide +kernel)
  have t352 := input 28797 (by decide +kernel)
  have t353 := input 28823 (by decide +kernel)
  have t354 := input 28833 (by decide +kernel)
  have t355 := input 28847 (by decide +kernel)
  have t356 := input 28849 (by decide +kernel)
  have t357 := input 28855 (by decide +kernel)
  have t358 := input 28875 (by decide +kernel)
  have t359 := input 28879 (by decide +kernel)
  have t360 := input 28887 (by decide +kernel)
  have t361 := input 29805 (by decide +kernel)
  have t362 := input 29811 (by decide +kernel)
  have t363 := input 29817 (by decide +kernel)
  have t364 := input 29831 (by decide +kernel)
  have t365 := input 29833 (by decide +kernel)
  have t366 := input 29837 (by decide +kernel)
  have t367 := input 29849 (by decide +kernel)
  have t368 := input 29865 (by decide +kernel)
  have t369 := input 29873 (by decide +kernel)
  have t370 := input 29875 (by decide +kernel)
  have t371 := input 29881 (by decide +kernel)
  have t372 := input 29891 (by decide +kernel)
  have t373 := input 29895 (by decide +kernel)
  have t374 := input 29903 (by decide +kernel)
  have t375 := input 29907 (by decide +kernel)
  have t376 := input 29911 (by decide +kernel)
  have t377 := input 30827 (by decide +kernel)
  have t378 := input 30831 (by decide +kernel)
  have t379 := input 30857 (by decide +kernel)
  have t380 := input 30863 (by decide +kernel)
  have t381 := input 30885 (by decide +kernel)
  have t382 := input 30891 (by decide +kernel)
  have t383 := input 30893 (by decide +kernel)
  have t384 := input 30901 (by decide +kernel)
  have t385 := input 30913 (by decide +kernel)
  have t386 := input 30917 (by decide +kernel)
  have t387 := input 30919 (by decide +kernel)
  have t388 := input 30927 (by decide +kernel)
  have t389 := input 31889 (by decide +kernel)
  have t390 := input 31893 (by decide +kernel)
  have t391 := input 31905 (by decide +kernel)
  have t392 := input 31907 (by decide +kernel)
  have t393 := input 31913 (by decide +kernel)
  have t394 := input 31919 (by decide +kernel)
  have t395 := input 31921 (by decide +kernel)
  have t396 := input 31925 (by decide +kernel)
  have t397 := input 31935 (by decide +kernel)
  have t398 := input 31939 (by decide +kernel)
  have t399 := input 31941 (by decide +kernel)
  have t400 := input 31947 (by decide +kernel)
  have t401 := input 31955 (by decide +kernel)
  have t402 := input 32777 (by decide +kernel)
  have t403 := input 32869 (by decide +kernel)
  have t404 := input 32897 (by decide +kernel)
  have t405 := input 32903 (by decide +kernel)
  have t406 := input 32911 (by decide +kernel)
  have t407 := input 32935 (by decide +kernel)
  have t408 := input 32941 (by decide +kernel)
  have t409 := input 32945 (by decide +kernel)
  have t410 := input 32961 (by decide +kernel)
  have t411 := input 32963 (by decide +kernel)
  have t412 := input 32975 (by decide +kernel)
  have t413 := input 33897 (by decide +kernel)
  have t414 := input 33907 (by decide +kernel)
  have t415 := input 33919 (by decide +kernel)
  have t416 := input 33945 (by decide +kernel)
  have t417 := input 33951 (by decide +kernel)
  have t418 := input 33985 (by decide +kernel)
  have t419 := input 33991 (by decide +kernel)
  have t420 := input 33999 (by decide +kernel)
  have t421 := input 34857 (by decide +kernel)
  have t422 := input 34933 (by decide +kernel)
  have t423 := input 34965 (by decide +kernel)
  have t424 := input 34979 (by decide +kernel)
  have t425 := input 34981 (by decide +kernel)
  have t426 := input 34985 (by decide +kernel)
  have t427 := input 35001 (by decide +kernel)
  have t428 := input 35007 (by decide +kernel)
  have t429 := input 35011 (by decide +kernel)
  have t430 := input 35015 (by decide +kernel)
  have t431 := input 35023 (by decide +kernel)
  have t432 := input 36001 (by decide +kernel)
  have t433 := input 36021 (by decide +kernel)
  have t434 := input 36023 (by decide +kernel)
  have t435 := input 36027 (by decide +kernel)
  have t436 := input 36037 (by decide +kernel)
  have t437 := input 36873 (by decide +kernel)
  have t438 := input 36973 (by decide +kernel)
  have t439 := input 36977 (by decide +kernel)
  have t440 := input 36991 (by decide +kernel)
  have t441 := input 37025 (by decide +kernel)
  have t442 := input 37045 (by decide +kernel)
  have t443 := input 37049 (by decide +kernel)
  have t444 := input 37063 (by decide +kernel)
  have t445 := input 37991 (by decide +kernel)
  have t446 := input 37997 (by decide +kernel)
  have t447 := input 38013 (by decide +kernel)
  have t448 := input 38041 (by decide +kernel)
  have t449 := input 38065 (by decide +kernel)
  have t450 := input 38067 (by decide +kernel)
  have t451 := input 38071 (by decide +kernel)
  have t452 := input 38073 (by decide +kernel)
  have t453 := input 38079 (by decide +kernel)
  have t454 := input 38087 (by decide +kernel)
  have t455 := input 39013 (by decide +kernel)
  have t456 := input 39017 (by decide +kernel)
  have t457 := input 39061 (by decide +kernel)
  have t458 := input 39065 (by decide +kernel)
  have t459 := input 39089 (by decide +kernel)
  have t460 := input 39093 (by decide +kernel)
  have t461 := input 39095 (by decide +kernel)
  have t462 := input 39107 (by decide +kernel)
  have t463 := input 39111 (by decide +kernel)
  have t464 := input 39945 (by decide +kernel)
  have t465 := input 40053 (by decide +kernel)
  have t466 := input 40081 (by decide +kernel)
  have t467 := input 40085 (by decide +kernel)
  have t468 := input 40095 (by decide +kernel)
  have t469 := input 40111 (by decide +kernel)
  have t470 := input 40969 (by decide +kernel)
  have t471 := input 41057 (by decide +kernel)
  have t472 := input 41065 (by decide +kernel)
  have t473 := input 41073 (by decide +kernel)
  have t474 := input 41087 (by decide +kernel)
  have t475 := input 41105 (by decide +kernel)
  have t476 := input 41111 (by decide +kernel)
  have t477 := input 41127 (by decide +kernel)
  have t478 := input 41131 (by decide +kernel)
  have t479 := input 41133 (by decide +kernel)
  have t480 := input 41137 (by decide +kernel)
  have t481 := input 41151 (by decide +kernel)
  have t482 := input 42051 (by decide +kernel)
  have t483 := input 42073 (by decide +kernel)
  have t484 := input 42121 (by decide +kernel)
  have t485 := input 42125 (by decide +kernel)
  have t486 := input 42127 (by decide +kernel)
  have t487 := input 42153 (by decide +kernel)
  have t488 := input 42155 (by decide +kernel)
  have t489 := input 42159 (by decide +kernel)
  have t490 := input 42167 (by decide +kernel)
  have t491 := input 43017 (by decide +kernel)
  have t492 := input 43087 (by decide +kernel)
  have t493 := input 43131 (by decide +kernel)
  have t494 := input 43181 (by decide +kernel)
  have t495 := input 43191 (by decide +kernel)
  have t496 := input 44041 (by decide +kernel)
  have t497 := input 44117 (by decide +kernel)
  have t498 := input 44145 (by decide +kernel)
  have t499 := input 44181 (by decide +kernel)
  have t500 := input 44193 (by decide +kernel)
  have t501 := input 44199 (by decide +kernel)
  have t502 := input 44203 (by decide +kernel)
  have t503 := input 44219 (by decide +kernel)
  have t504 := input 45133 (by decide +kernel)
  have t505 := input 45145 (by decide +kernel)
  have t506 := input 45163 (by decide +kernel)
  have t507 := input 45165 (by decide +kernel)
  have t508 := input 45167 (by decide +kernel)
  have t509 := input 45175 (by decide +kernel)
  have t510 := input 45185 (by decide +kernel)
  have t511 := input 45191 (by decide +kernel)
  have t512 := input 45215 (by decide +kernel)
  have t513 := input 45221 (by decide +kernel)
  have t514 := input 45227 (by decide +kernel)
  have t515 := input 45239 (by decide +kernel)
  have t516 := input 46167 (by decide +kernel)
  have t517 := input 46205 (by decide +kernel)
  have t518 := input 46247 (by decide +kernel)
  have t519 := input 46261 (by decide +kernel)
  have t520 := input 46263 (by decide +kernel)
  have t521 := input 47113 (by decide +kernel)
  have t522 := input 47177 (by decide +kernel)
  have t523 := input 47183 (by decide +kernel)
  have t524 := input 47189 (by decide +kernel)
  have t525 := input 47193 (by decide +kernel)
  have t526 := input 47211 (by decide +kernel)
  have t527 := input 47255 (by decide +kernel)
  have t528 := input 47275 (by decide +kernel)
  have t529 := input 47279 (by decide +kernel)
  have t530 := input 47281 (by decide +kernel)
  have t531 := input 48241 (by decide +kernel)
  have t532 := input 48245 (by decide +kernel)
  have t533 := input 48271 (by decide +kernel)
  have t534 := input 48291 (by decide +kernel)
  have t535 := input 48299 (by decide +kernel)
  have t536 := input 48305 (by decide +kernel)
  have t537 := input 49281 (by decide +kernel)
  have t538 := input 49319 (by decide +kernel)
  have t539 := input 50285 (by decide +kernel)
  have t540 := input 50335 (by decide +kernel)
  have t541 := input 50345 (by decide +kernel)
  have t542 := input 51217 (by decide +kernel)
  have t543 := input 51299 (by decide +kernel)
  have t544 := input 51315 (by decide +kernel)
  have t545 := input 51343 (by decide +kernel)
  have t546 := input 51359 (by decide +kernel)
  have t547 := input 52293 (by decide +kernel)
  have t548 := input 52307 (by decide +kernel)
  have t549 := input 52321 (by decide +kernel)
  have t550 := input 52341 (by decide +kernel)
  have t551 := input 52353 (by decide +kernel)
  have t552 := input 52359 (by decide +kernel)
  have t553 := input 52395 (by decide +kernel)
  have t554 := input 53293 (by decide +kernel)
  have t555 := input 53325 (by decide +kernel)
  have t556 := input 53339 (by decide +kernel)
  have t557 := input 53373 (by decide +kernel)
  have t558 := input 53375 (by decide +kernel)
  have t559 := input 53401 (by decide +kernel)
  have t560 := input 54365 (by decide +kernel)
  have t561 := input 54381 (by decide +kernel)
  have t562 := input 54419 (by decide +kernel)
  have t563 := input 54423 (by decide +kernel)
  have t564 := input 54425 (by decide +kernel)
  have t565 := input 55305 (by decide +kernel)
  have t566 := input 55333 (by decide +kernel)
  have t567 := input 55445 (by decide +kernel)
  have t568 := input 56387 (by decide +kernel)
  have t569 := input 56463 (by decide +kernel)
  have t570 := input 57419 (by decide +kernel)
  have t571 := input 57453 (by decide +kernel)
  have t572 := input 58377 (by decide +kernel)
  have t573 := input 58439 (by decide +kernel)
  have t574 := input 58505 (by decide +kernel)
  have t575 := input 58513 (by decide +kernel)
  have t576 := input 58517 (by decide +kernel)
  have t577 := input 58521 (by decide +kernel)
  have t578 := input 59461 (by decide +kernel)
  have t579 := input 59487 (by decide +kernel)
  have t580 := input 59501 (by decide +kernel)
  have t581 := input 59507 (by decide +kernel)
  have t582 := input 59533 (by decide +kernel)
  have t583 := input 59535 (by decide +kernel)
  have t584 := input 59541 (by decide +kernel)
  have t585 := input 60551 (by decide +kernel)
  have t586 := input 60561 (by decide +kernel)
  have t587 := input 61577 (by decide +kernel)
  have t588 := input 62473 (by decide +kernel)
  have t589 := input 62535 (by decide +kernel)
  have t590 := input 62567 (by decide +kernel)
  have t591 := input 62579 (by decide +kernel)
  have t592 := input 62593 (by decide +kernel)
  have t593 := input 62601 (by decide +kernel)
  have t594 := input 63497 (by decide +kernel)
  have t595 := input 63509 (by decide +kernel)
  have t596 := input 63545 (by decide +kernel)
  have t597 := input 63571 (by decide +kernel)
  have t598 := input 63575 (by decide +kernel)
  have t599 := input 63601 (by decide +kernel)
  have t600 := input 63617 (by decide +kernel)
  have t601 := input 63631 (by decide +kernel)
  have t602 := input 64633 (by decide +kernel)
  have t603 := input 65545 (by decide +kernel)
  have t604 := input 65585 (by decide +kernel)
  have t605 := input 65607 (by decide +kernel)
  have t606 := input 65611 (by decide +kernel)
  have t607 := input 65639 (by decide +kernel)
  have t608 := input 65661 (by decide +kernel)
  have t609 := input 66601 (by decide +kernel)
  have t610 := input 66627 (by decide +kernel)
  have t611 := input 66681 (by decide +kernel)
  have t612 := input 67593 (by decide +kernel)
  have t613 := input 67683 (by decide +kernel)
  have t614 := input 67711 (by decide +kernel)
  have t615 := input 68645 (by decide +kernel)
  have t616 := input 68705 (by decide +kernel)
  have t617 := input 69661 (by decide +kernel)
  have t618 := input 69749 (by decide +kernel)
  have t619 := input 69753 (by decide +kernel)
  have t620 := input 70665 (by decide +kernel)
  have t621 := input 70695 (by decide +kernel)
  have t622 := input 70745 (by decide +kernel)
  have t623 := input 70769 (by decide +kernel)
  have t624 := input 70771 (by decide +kernel)
  have t625 := input 72713 (by decide +kernel)
  have t626 := input 72813 (by decide +kernel)
  have t627 := input 73837 (by decide +kernel)
  have t628 := input 74761 (by decide +kernel)
  have t629 := input 74793 (by decide +kernel)
  have t630 := input 74837 (by decide +kernel)
  have t631 := input 75785 (by decide +kernel)
  have t632 := input 75799 (by decide +kernel)
  have t633 := input 75821 (by decide +kernel)
  have t634 := input 75823 (by decide +kernel)
  have t635 := input 75843 (by decide +kernel)
  have t636 := input 75853 (by decide +kernel)
  have t637 := input 75885 (by decide +kernel)
  have t638 := input 75903 (by decide +kernel)
  have t639 := input 76827 (by decide +kernel)
  have t640 := input 76831 (by decide +kernel)
  have t641 := input 77833 (by decide +kernel)
  have t642 := input 77879 (by decide +kernel)
  have t643 := input 77903 (by decide +kernel)
  have t644 := input 77925 (by decide +kernel)
  have t645 := input 78871 (by decide +kernel)
  have t646 := input 79881 (by decide +kernel)
  have t647 := input 79969 (by decide +kernel)
  have t648 := input 80905 (by decide +kernel)
  have t649 := input 81929 (by decide +kernel)
  have t650 := input 81991 (by decide +kernel)
  have t651 := input 82007 (by decide +kernel)
  have t652 := input 82953 (by decide +kernel)
  have t653 := input 83013 (by decide +kernel)
  have t654 := input 83049 (by decide +kernel)
  have t655 := input 84077 (by decide +kernel)
  have t656 := input 85093 (by decide +kernel)
  have t657 := input 86095 (by decide +kernel)
  have t658 := input 86101 (by decide +kernel)
  have t659 := input 87077 (by decide +kernel)
  have t660 := input 87081 (by decide +kernel)
  have t661 := input 87123 (by decide +kernel)
  have t662 := input 88149 (by decide +kernel)
  have t663 := input 90121 (by decide +kernel)
  have t664 := input 91145 (by decide +kernel)
  have t665 := input 91217 (by decide +kernel)
  have t666 := input 93193 (by decide +kernel)
  have t667 := input 94217 (by decide +kernel)
  have t668 := input 94277 (by decide +kernel)
  have t669 := input 94281 (by decide +kernel)
  have t670 := input 94289 (by decide +kernel)
  have t671 := input 95241 (by decide +kernel)
  have t672 := input 95269 (by decide +kernel)
  have t673 := input 97289 (by decide +kernel)
  have t674 := input 100409 (by decide +kernel)
  have t675 := input 101385 (by decide +kernel)
  have t676 := input 103433 (by decide +kernel)
  have t677 := input 104517 (by decide +kernel)
  have t678 := input 107529 (by decide +kernel)
  have t679 := input 109577 (by decide +kernel)
  have t680 := input 113673 (by decide +kernel)
  have t681 := input 116745 (by decide +kernel)
  have t682 := input 117769 (by decide +kernel)
  have t683 := input 118805 (by decide +kernel)
  have t684 := input 121865 (by decide +kernel)
  have t685 := input 123913 (by decide +kernel)
  have t686 := input 124937 (by decide +kernel)
  have t687 := input 126985 (by decide +kernel)
  have t688 := input 130057 (by decide +kernel)
  have t689 := input 131081 (by decide +kernel)
  have t690 := input 134153 (by decide +kernel)
  have t691 := input 4363 (by decide +kernel)
  have t692 := input 12531 (by decide +kernel)
  have t693 := input 14573 (by decide +kernel)
  have t694 := input 16615 (by decide +kernel)
  have t695 := input 20699 (by decide +kernel)
  have t696 := input 22741 (by decide +kernel)
  have t697 := input 26825 (by decide +kernel)
  have t698 := input 28867 (by decide +kernel)
  have t699 := input 32951 (by decide +kernel)
  have t700 := input 34993 (by decide +kernel)
  have t701 := input 37035 (by decide +kernel)
  have t702 := input 43161 (by decide +kernel)
  have t703 := input 47245 (by decide +kernel)
  have t704 := input 49287 (by decide +kernel)
  have t705 := input 51329 (by decide +kernel)
  have t706 := input 57455 (by decide +kernel)
  have t707 := input 65623 (by decide +kernel)
  have t708 := input 73791 (by decide +kernel)
  have t709 := input 81959 (by decide +kernel)
  have t710 := input 86043 (by decide +kernel)
  have t711 := input 92169 (by decide +kernel)
  have t712 := input 138249 (by decide +kernel)
  have t713 := unit_sat ((hs 274 (by decide)).trans he)
  have t714 := unit_sat ((hs 275 (by decide)).trans (ht 275 (by decide) (by decide)))
  have t715 := unit_sat ((hs 276 (by decide)).trans (ht 276 (by decide) (by decide)))
  have t716 := unit_sat ((hs 278 (by decide)).trans (ht 278 (by decide) (by decide)))
  have t717 := unit_sat h128
  have t718 := unit_sat h126
  have t719 : Satisfied c 0x100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t711 .nil)) (by decide +kernel)
  have t720 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t712 .nil)) (by decide +kernel)
  have t721 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t116 .nil))) (by decide +kernel)
  have t722 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t133 .nil))) (by decide +kernel)
  have t723 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t210 .nil))) (by decide +kernel)
  have t724 : Satisfied c 0x1000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t594 .nil))) (by decide +kernel)
  have t725 : Satisfied c 0x400000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t628 .nil))) (by decide +kernel)
  have t726 : Satisfied c 0x10000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t687 .nil))) (by decide +kernel)
  have t727 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t696 .nil)) (by decide +kernel)
  have t728 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t132 .nil))) (by decide +kernel)
  have t729 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t329 .nil))) (by decide +kernel)
  have t730 : Satisfied c 0x10000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t330 .nil))) (by decide +kernel)
  have t731 : Satisfied c 0x400000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t588 .nil))) (by decide +kernel)
  have t732 : Satisfied c 0x1000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t631 .nil))) (by decide +kernel)
  have t733 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t686 .nil))) (by decide +kernel)
  have t734 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t697 .nil)) (by decide +kernel)
  have t735 : Satisfied c 0x500040000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t721 (.cons t162 (.cons t120 (.cons t235 (.cons t205 (.cons t194 (.cons t141 (.cons t305 (.cons t92 .nil)))))))))))) (by decide +kernel)
  have t736 : Satisfied c 0x500000008100000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t728 (.cons t730 (.cons t720 (.cons t722 (.cons t719 (.cons t502 (.cons t431 (.cons t735 (.cons t224 (.cons t188 (.cons t194 (.cons t702 (.cons t284 (.cons t332 (.cons t83 (.cons t98 (.cons t552 .nil))))))))))))))))))) (by decide +kernel)
  have t737 : Satisfied c 0x500000888000204000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t721 (.cons t717 (.cons t722 (.cons t719 (.cons t720 (.cons t730 (.cons t718 (.cons t714 (.cons t162 (.cons t205 (.cons t120 (.cons t194 (.cons t235 (.cons t92 (.cons t736 (.cons t376 (.cons t707 (.cons t502 (.cons t431 (.cons t620 (.cons t691 (.cons t196 (.cons t282 (.cons t416 (.cons t501 (.cons t98 (.cons t95 (.cons t638 (.cons t585 (.cons t506 (.cons t635 (.cons t710 (.cons t634 (.cons t56 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t738 : Satisfied c 0x500000888000200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t719 (.cons t730 (.cons t728 (.cons t720 (.cons t721 (.cons t162 (.cons t205 (.cons t120 (.cons t194 (.cons t235 (.cons t92 (.cons t736 (.cons t376 (.cons t431 (.cons t735 (.cons t250 (.cons t224 (.cons t202 (.cons t188 (.cons t186 (.cons t691 (.cons t240 (.cons t737 (.cons t83 (.cons t12 (.cons t179 (.cons t296 (.cons t94 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t739 : Satisfied c 0x500000888000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t721 (.cons t720 (.cons t718 (.cons t717 (.cons t713 (.cons t727 (.cons t729 (.cons t719 (.cons t732 (.cons t724 (.cons t162 (.cons t205 (.cons t120 (.cons t194 (.cons t235 (.cons t92 (.cons t517 (.cons t301 (.cons t612 (.cons t250 (.cons t224 (.cons t240 (.cons t736 (.cons t738 (.cons t220 (.cons t381 (.cons t457 (.cons t460 (.cons t565 (.cons t27 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t740 : Satisfied c 0x500000880000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t719 (.cons t717 (.cons t718 (.cons t721 (.cons t720 (.cons t730 (.cons t162 (.cons t205 (.cons t120 (.cons t194 (.cons t235 (.cons t92 (.cons t431 (.cons t735 (.cons t224 (.cons t188 (.cons t196 (.cons t739 (.cons t373 (.cons t396 (.cons t397 (.cons t545 (.cons t83 (.cons t489 (.cons t501 (.cons t207 (.cons t96 (.cons t95 (.cons t468 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t741 : Satisfied c 0x500000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t735 (.cons t224 (.cons t188 (.cons t194 (.cons t249 (.cons t348 (.cons t83 .nil))))))))))))) (by decide +kernel)
  have t742 : Satisfied c 0x500000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t728 (.cons t719 (.cons t730 (.cons t717 (.cons t720 (.cons t721 (.cons t691 (.cons t205 (.cons t194 (.cons t188 (.cons t224 (.cons t735 (.cons t741 (.cons t740 (.cons t223 (.cons t372 (.cons t699 (.cons t83 (.cons t373 (.cons t463 (.cons t94 .nil)))))))))))))))))))))) (by decide +kernel)
  have t743 : Satisfied c 0x400000040000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t722 (.cons t721 (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t742 (.cons t691 (.cons t240 (.cons t235 (.cons t205 (.cons t196 (.cons t194 (.cons t139 (.cons t159 (.cons t223 (.cons t346 (.cons t372 (.cons t141 (.cons t90 (.cons t158 (.cons t174 (.cons t371 (.cons t373 (.cons t396 (.cons t255 (.cons t83 (.cons t95 (.cons t203 (.cons t213 (.cons t317 (.cons t343 (.cons t22 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t744 : Satisfied c 0x410000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t720 (.cons t721 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t718 (.cons t743 (.cons t742 (.cons t235 (.cons t205 (.cons t194 (.cons t144 (.cons t185 (.cons t195 (.cons t251 (.cons t92 (.cons t93 (.cons t281 .nil))))))))))))))))))))) (by decide +kernel)
  have t745 : Satisfied c 0x400000000000000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t722 (.cons t721 (.cons t728 (.cons t742 (.cons t691 (.cons t205 (.cons t373 (.cons t284 (.cons t90 .nil)))))))))))) (by decide +kernel)
  have t746 : Satisfied c 0x400000000002008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t719 (.cons t722 (.cons t728 (.cons t720 (.cons t718 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t717 (.cons t721 (.cons t745 (.cons t744 (.cons t743 (.cons t742 (.cons t691 (.cons t235 (.cons t205 (.cons t194 (.cons t83 (.cons t187 (.cons t305 (.cons t306 (.cons t319 (.cons t171 (.cons t90 (.cons t92 (.cons t182 (.cons t315 (.cons t212 (.cons t394 (.cons t287 (.cons t278 (.cons t6 (.cons t380 (.cons t540 (.cons t96 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t747 : Satisfied c 0x400000000102000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t721 (.cons t718 (.cons t713 (.cons t728 (.cons t717 (.cons t727 (.cons t730 (.cons t729 (.cons t720 (.cons t722 (.cons t719 (.cons t734 (.cons t732 (.cons t746 (.cons t743 (.cons t205 (.cons t264 (.cons t194 (.cons t235 (.cons t286 (.cons t92 (.cons t111 (.cons t502 (.cons t431 (.cons t301 (.cons t281 (.cons t678 (.cons t484 (.cons t282 (.cons t259 (.cons t744 (.cons t691 (.cons t240 (.cons t182 (.cons t410 (.cons t426 (.cons t646 (.cons t681 (.cons t702 (.cons t561 (.cons t550 (.cons t552 (.cons t99 (.cons t341 (.cons t457 (.cons t20 (.cons t86 (.cons t189 (.cons t599 (.cons t544 (.cons t468 (.cons t64 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t748 : Satisfied c 0x400000800002000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t722 (.cons t721 (.cons t728 (.cons t720 (.cons t730 (.cons t742 (.cons t691 (.cons t235 (.cons t205 (.cons t196 (.cons t746 (.cons t282 (.cons t501 (.cons t747 (.cons t90 (.cons t95 (.cons t207 .nil))))))))))))))))))) (by decide +kernel)
  have t749 : Satisfied c 0x400000000001000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t722 (.cons t721 (.cons t728 (.cons t742 (.cons t691 (.cons t205 (.cons t174 (.cons t323 (.cons t90 .nil)))))))))))) (by decide +kernel)
  have t750 : Satisfied c 0x400000000002000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t746 (.cons t748 (.cons t249 .nil))) (by decide +kernel)
  have t751 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t749 (.cons t750 .nil)) (by decide +kernel)
  have t752 : Satisfied c 0x208000408202004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t721 (.cons t722 (.cons t727 (.cons t734 (.cons t720 (.cons t723 (.cons t751 (.cons t717 (.cons t718 (.cons t728 (.cons t719 (.cons t730 (.cons t725 (.cons t731 (.cons t264 (.cons t678 (.cons t501 (.cons t484 (.cons t259 (.cons t142 (.cons t347 (.cons t90 (.cons t137 (.cons t432 (.cons t450 (.cons t289 (.cons t93 (.cons t88 (.cons t608 (.cons t480 (.cons t281 (.cons t453 (.cons t584 (.cons t312 (.cons t393 (.cons t400 (.cons t99 (.cons t24 (.cons t256 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t753 : Satisfied c 0x100000400202004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t723 (.cons t722 (.cons t724 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t717 (.cons t484 (.cons t282 (.cons t259 (.cons t347 (.cons t140 (.cons t156 (.cons t186 (.cons t202 (.cons t250 (.cons t263 (.cons t342 (.cons t416 (.cons t53 (.cons t618 (.cons t487 (.cons t50 (.cons t22 (.cons t567 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t754 : Satisfied c 0x408202004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t721 (.cons t728 (.cons t727 (.cons t734 (.cons t720 (.cons t722 (.cons t719 (.cons t753 (.cons t264 (.cons t142 (.cons t337 (.cons t752 (.cons t161 (.cons t176 (.cons t265 (.cons t285 (.cons t327 (.cons t92 (.cons t137 (.cons t704 (.cons t93 (.cons t98 (.cons t577 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t755 : Satisfied c 0x400202204000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t722 (.cons t717 (.cons t718 (.cons t714 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t754 (.cons t167 (.cons t158 (.cons t753 (.cons t501 (.cons t259 (.cons t142 (.cons t348 (.cons t347 (.cons t140 (.cons t93 (.cons t300 (.cons t445 (.cons t621 (.cons t293 (.cons t480 (.cons t409 (.cons t103 (.cons t22 (.cons t589 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t756 : Satisfied c 0x400202004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t723 (.cons t751 (.cons t264 (.cons t142 (.cons t753 (.cons t754 (.cons t209 (.cons t755 (.cons t251 (.cons t298 (.cons t88 .nil)))))))))))))) (by decide +kernel)
  have t757 : Satisfied c 0x400002004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t723 (.cons t722 (.cons t728 (.cons t718 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t732 (.cons t347 (.cons t140 (.cons t259 (.cons t282 (.cons t484 (.cons t756 (.cons t182 (.cons t201 (.cons t408 (.cons t410 (.cons t426 (.cons t646 (.cons t693 (.cons t702 (.cons t53 (.cons t441 (.cons t449 (.cons t19 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t758 : Satisfied c 0x102000000020002200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t727 (.cons t729 (.cons t734 (.cons t732 (.cons t717 (.cons t718 (.cons t728 (.cons t730 (.cons t719 (.cons t254 (.cons t646 (.cons t427 (.cons t426 (.cons t410 (.cons t408 (.cons t201 (.cons t182 (.cons t20 (.cons t19 (.cons t457 (.cons t537 (.cons t627 (.cons t99 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t759 : Satisfied c 0x400102000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t717 (.cons t720 (.cons t719 (.cons t730 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t757 (.cons t348 (.cons t347 (.cons t140 (.cons t201 (.cons t426 (.cons t427 (.cons t433 (.cons t646 (.cons t693 (.cons t702 (.cons t254 (.cons t758 (.cons t395 (.cons t449 (.cons t83 (.cons t53 (.cons t593 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t760 : Satisfied c 0x400002000000000022100000010000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t449 (.cons t409 (.cons t480 (.cons t293 (.cons t759 (.cons t347 (.cons t140 (.cons t457 (.cons t567 (.cons t21 .nil))))))))))))))))) (by decide +kernel)
  have t761 : Satisfied c 0x1000400002000000000022100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t720 (.cons t722 (.cons t721 (.cons t728 (.cons t449 (.cons t409 (.cons t480 (.cons t395 (.cons t293 (.cons t759 (.cons t757 (.cons t348 (.cons t347 (.cons t140 (.cons t143 (.cons t156 (.cons t298 (.cons t83 (.cons t21 (.cons t118 (.cons t289 (.cons t336 (.cons t90 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t762 : Satisfied c 0x400002000000000022102000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t723 (.cons t722 (.cons t728 (.cons t732 (.cons t724 (.cons t733 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t718 (.cons t449 (.cons t409 (.cons t480 (.cons t293 (.cons t611 (.cons t604 (.cons t471 (.cons t759 (.cons t347 (.cons t140 (.cons t760 (.cons t761 (.cons t52 (.cons t163 (.cons t522 (.cons t626 (.cons t51 (.cons t658 (.cons t574 (.cons t34 (.cons t21 (.cons t475 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t763 : Satisfied c 0x400002000000000021100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t717 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t449 (.cons t409 (.cons t480 (.cons t293 (.cons t759 (.cons t347 (.cons t140 (.cons t667 (.cons t460 (.cons t22 .nil))))))))))))))))))) (by decide +kernel)
  have t764 : Satisfied c 0x400002000000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t723 (.cons t722 (.cons t728 (.cons t724 (.cons t727 (.cons t729 (.cons t734 (.cons t719 (.cons t718 (.cons t730 (.cons t726 (.cons t449 (.cons t409 (.cons t480 (.cons t293 (.cons t608 (.cons t455 (.cons t759 (.cons t685 (.cons t347 (.cons t140 (.cons t763 (.cons t760 (.cons t761 (.cons t762 (.cons t470 (.cons t618 (.cons t623 (.cons t487 (.cons t146 (.cons t121 (.cons t48 (.cons t21 (.cons t504 (.cons t214 (.cons t35 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t765 : Satisfied c 0x400002200000000000100100000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t729 (.cons t732 (.cons t724 (.cons t733 (.cons t720 (.cons t722 (.cons t719 (.cons t764 (.cons t371 (.cons t422 (.cons t148 (.cons t147 (.cons t122 (.cons t409 (.cons t293 (.cons t611 (.cons t604 (.cons t471 (.cons t337 (.cons t163 (.cons t197 (.cons t522 (.cons t626 (.cons t135 (.cons t34 (.cons t86 (.cons t333 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t766 : Satisfied c 0x200008000010000000200000000000000001000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t722 (.cons t719 (.cons t371 (.cons t422 (.cons t497 (.cons t333 (.cons t86 .nil)))))))))) (by decide +kernel)
  have t767 : Satisfied c 0x202000000000010100000202000202002000002000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t729 (.cons t732 (.cons t733 (.cons t713 (.cons t730 (.cons t724 (.cons t582 (.cons t578 (.cons t439 (.cons t422 (.cons t148 (.cons t147 (.cons t122 (.cons t409 (.cons t293 (.cons t608 (.cons t604 (.cons t491 (.cons t471 (.cons t455 (.cons t34 (.cons t241 (.cons t402 (.cons t101 (.cons t472 (.cons t584 (.cons t505 (.cons t15 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t768 : Satisfied c 0x400002000000000000100200001000000000000002000000000000000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t729 (.cons t734 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t717 (.cons t722 (.cons t727 (.cons t724 (.cons t726 (.cons t715 (.cons t764 (.cons t666 (.cons t578 (.cons t422 (.cons t148 (.cons t122 (.cons t281 (.cons t480 (.cons t395 (.cons t293 (.cons t455 (.cons t757 (.cons t698 (.cons t348 (.cons t347 (.cons t337 (.cons t140 (.cons t566 (.cons t676 (.cons t575 (.cons t2 (.cons t83 (.cons t341 (.cons t595 (.cons t46 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t769 : Satisfied c 0x400002200000000000100000200000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t730 (.cons t713 (.cons t722 (.cons t727 (.cons t724 (.cons t726 (.cons t715 (.cons t718 (.cons t765 (.cons t764 (.cons t592 (.cons t578 (.cons t439 (.cons t422 (.cons t147 (.cons t122 (.cons t611 (.cons t608 (.cons t604 (.cons t471 (.cons t455 (.cons t759 (.cons t685 (.cons t347 (.cons t337 (.cons t140 (.cons t766 (.cons t768 (.cons t767 (.cons t421 (.cons t674 (.cons t627 (.cons t101 (.cons t472 (.cons t584 (.cons t603 (.cons t689 (.cons t505 (.cons t670 (.cons t46 (.cons t26 (.cons t683 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t770 : Satisfied c 0x400002000000000000100000100000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t718 (.cons t727 (.cons t729 (.cons t734 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t764 (.cons t666 (.cons t148 (.cons t281 (.cons t480 (.cons t395 (.cons t293 (.cons t757 (.cons t698 (.cons t348 (.cons t347 (.cons t337 (.cons t335 (.cons t2 (.cons t367 (.cons t331 (.cons t83 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t771 : Satisfied c 0x400002000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t347 (.cons t140 (.cons t455 (.cons t471 (.cons t608 (.cons t611 (.cons t293 (.cons t480 (.cons t409 (.cons t764 (.cons t147 (.cons t148 (.cons t770 (.cons t769 (.cons t291 (.cons t294 (.cons t457 (.cons t479 (.cons t251 (.cons t636 (.cons t66 .nil))))))))))))))))))))))) (by decide +kernel)
  have t772 : Satisfied c 0x400002100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t728 (.cons t717 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t720 (.cons t714 (.cons t771 (.cons t757 (.cons t698 (.cons t348 (.cons t347 (.cons t337 (.cons t140 (.cons t246 (.cons t486 (.cons t251 (.cons t173 (.cons t83 (.cons t305 (.cons t306 (.cons t328 (.cons t331 (.cons t452 (.cons t260 (.cons t1 (.cons t2 (.cons t570 (.cons t629 (.cons t571 (.cons t105 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t773 : Satisfied c 0x400002000000002000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t722 (.cons t720 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t713 (.cons t771 (.cons t759 (.cons t772 (.cons t93 (.cons t268 (.cons t757 (.cons t348 (.cons t188 (.cons t83 (.cons t331 (.cons t328 (.cons t305 (.cons t263 (.cons t250 (.cons t202 (.cons t186 (.cons t698 (.cons t347 (.cons t337 (.cons t140 (.cons t22 (.cons t2 (.cons t666 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t774 : Satisfied c 0x400002000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t717 (.cons t718 (.cons t720 (.cons t722 (.cons t719 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t337 (.cons t347 (.cons t348 (.cons t698 (.cons t757 (.cons t759 (.cons t771 (.cons t772 (.cons t93 (.cons t188 (.cons t250 (.cons t268 (.cons t263 (.cons t83 (.cons t305 (.cons t328 (.cons t331 (.cons t154 (.cons t773 (.cons t364 (.cons t564 (.cons t231 (.cons t98 (.cons t4 (.cons t478 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t775 : Satisfied c 0x2608808089000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t727 (.cons t734 (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t730 (.cons t719 (.cons t751 (.cons t722 (.cons t721 (.cons t729 (.cons t236 (.cons t622 (.cons t469 (.cons t258 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t567 (.cons t404 (.cons t774 (.cons t93 (.cons t156 (.cons t162 (.cons t186 (.cons t188 (.cons t202 (.cons t316 (.cons t368 (.cons t95 (.cons t82 (.cons t83 (.cons t87 (.cons t377 (.cons t614 (.cons t704 (.cons t424 (.cons t428 (.cons t655 (.cons t85 (.cons t38 (.cons t334 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t776 : Satisfied c 0x20000000002408008088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t728 (.cons t719 (.cons t730 (.cons t718 (.cons t721 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t395 (.cons t236 (.cons t451 (.cons t83 (.cons t143 (.cons t252 (.cons t184 (.cons t278 (.cons t94 (.cons t80 (.cons t344 .nil))))))))))))))))))))) (by decide +kernel)
  have t777 : Satisfied c 0x2608808089000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t721 (.cons t231 (.cons t346 (.cons t236 (.cons t775 (.cons t395 (.cons t776 (.cons t144 (.cons t283 (.cons t82 .nil))))))))))))) (by decide +kernel)
  have t778 : Satisfied c 0x222a8088a9000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t727 (.cons t729 (.cons t734 (.cons t717 (.cons t718 (.cons t713 (.cons t728 (.cons t719 (.cons t730 (.cons t720 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t774 (.cons t777 (.cons t5 (.cons t518 (.cons t304 (.cons t95 (.cons t143 (.cons t350 (.cons t625 (.cons t490 (.cons t83 (.cons t97 (.cons t375 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t779 : Satisfied c 0x222a8088a1000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t717 (.cons t721 (.cons t720 (.cons t719 (.cons t730 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t724 (.cons t718 (.cons t734 (.cons t732 (.cons t385 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t567 (.cons t521 (.cons t778 (.cons t365 (.cons t671 (.cons t398 (.cons t108 (.cons t93 (.cons t156 (.cons t162 (.cons t178 (.cons t188 (.cons t202 (.cons t473 (.cons t465 (.cons t520 (.cons t76 (.cons t83 (.cons t48 (.cons t269 (.cons t274 (.cons t450 (.cons t704 (.cons t556 (.cons t653 (.cons t62 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t780 : Satisfied c 0x2208808485000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t722 (.cons t727 (.cons t734 (.cons t717 (.cons t718 (.cons t721 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t157 (.cons t231 (.cons t410 (.cons t346 (.cons t671 (.cons t398 (.cons t108 (.cons t93 (.cons t162 (.cons t178 (.cons t188 (.cons t76 (.cons t83 (.cons t221 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t781 : Satisfied c 0x2000000080222a808481000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t728 (.cons t719 (.cons t718 (.cons t720 (.cons t721 (.cons t717 (.cons t727 (.cons t730 (.cons t780 (.cons t777 (.cons t157 (.cons t231 (.cons t410 (.cons t667 (.cons t774 (.cons t83 (.cons t143 (.cons t358 (.cons t418 (.cons t221 (.cons t95 (.cons t94 (.cons t518 (.cons t248 (.cons t9 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t782 : Satisfied c 0x400200000001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t410 (.cons t316 (.cons t395 (.cons t93 .nil)))))))))) (by decide +kernel)
  have t783 : Satisfied c 0x10000000800000800001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t721 (.cons t231 (.cons t346 (.cons t144 (.cons t195 (.cons t283 (.cons t92 .nil)))))))))) (by decide +kernel)
  have t784 : Satisfied c 0x222a808081000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t719 (.cons t713 (.cons t730 (.cons t734 (.cons t717 (.cons t731 (.cons t714 (.cons t718 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t732 (.cons t782 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t664 (.cons t567 (.cons t521 (.cons t774 (.cons t783 (.cons t781 (.cons t83 (.cons t779 (.cons t143 (.cons t418 (.cons t415 (.cons t109 (.cons t663 (.cons t232 (.cons t386 (.cons t95 (.cons t518 (.cons t6 (.cons t407 (.cons t432 (.cons t610 (.cons t225 (.cons t424 (.cons t428 (.cons t616 (.cons t650 (.cons t44 (.cons t72 (.cons t344 (.cons t615 (.cons t88 (.cons t43 (.cons t601 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t785 : Satisfied c 0x222a008081000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t722 (.cons t727 (.cons t734 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t718 (.cons t782 (.cons t410 (.cons t784 (.cons t281 (.cons t305 (.cons t93 (.cons t83 (.cons t188 .nil))))))))))))))))) (by decide +kernel)
  have t786 : Satisfied c 0x800000200400041000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t720 (.cons t751 (.cons t721 (.cons t718 (.cons t410 (.cons t346 (.cons t281 (.cons t444 (.cons t305 (.cons t285 (.cons t93 (.cons t89 (.cons t162 .nil))))))))))))))))))) (by decide +kernel)
  have t787 : Satisfied c 0x100000000002202008041000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t721 (.cons t713 (.cons t730 (.cons t720 (.cons t719 (.cons t718 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t673 (.cons t404 (.cons t567 (.cons t782 (.cons t774 (.cons t786 (.cons t783 (.cons t99 (.cons t637 (.cons t373 (.cons t385 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t156 (.cons t162 (.cons t178 (.cons t202 (.cons t507 (.cons t655 (.cons t82 (.cons t245 (.cons t680 (.cons t704 (.cons t95 (.cons t98 (.cons t365 (.cons t172 (.cons t49 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t788 : Satisfied c 0x800004200008049000000000200000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t718 (.cons t717 (.cons t730 (.cons t720 (.cons t722 (.cons t719 (.cons t373 (.cons t231 (.cons t410 (.cons t667 (.cons t245 (.cons t704 (.cons t95 (.cons t98 (.cons t535 .nil)))))))))))))))) (by decide +kernel)
  have t789 : Satisfied c 0x222a008001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t713 (.cons t721 (.cons t720 (.cons t730 (.cons t782 (.cons t231 (.cons t410 (.cons t346 (.cons t667 (.cons t567 (.cons t404 (.cons t774 (.cons t785 (.cons t673 (.cons t373 (.cons t786 (.cons t783 (.cons t99 (.cons t446 (.cons t637 (.cons t787 (.cons t93 (.cons t671 (.cons t536 (.cons t788 (.cons t94 (.cons t92 (.cons t117 (.cons t538 (.cons t95 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t790 : Satisfied c 0x2222008001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t751 (.cons t718 (.cons t721 (.cons t728 (.cons t730 (.cons t717 (.cons t720 (.cons t722 (.cons t719 (.cons t782 (.cons t231 (.cons t346 (.cons t567 (.cons t404 (.cons t774 (.cons t789 (.cons t695 (.cons t286 (.cons t264 (.cons t89 (.cons t209 (.cons t285 (.cons t327 (.cons t541 (.cons t783 (.cons t82 (.cons t99 (.cons t704 (.cons t637 (.cons t98 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t791 : Satisfied c 0x880800084004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t751 (.cons t720 (.cons t721 (.cons t718 (.cons t319 (.cons t286 (.cons t264 (.cons t166 (.cons t89 (.cons t92 (.cons t285 .nil)))))))))))) (by decide +kernel)
  have t792 : Satisfied c 0x2200404001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t722 (.cons t727 (.cons t734 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t718 (.cons t774 (.cons t346 (.cons t231 (.cons t782 (.cons t791 (.cons t319 (.cons t410 (.cons t281 (.cons t150 (.cons t93 (.cons t83 (.cons t188 .nil))))))))))))))))))))) (by decide +kernel)
  have t793 : Satisfied c 0x2200004001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t730 (.cons t719 (.cons t713 (.cons t782 (.cons t231 (.cons t346 (.cons t567 (.cons t404 (.cons t774 (.cons t539 (.cons t319 (.cons t791 (.cons t792 (.cons t783 (.cons t83 (.cons t99 (.cons t673 .nil))))))))))))))))))))) (by decide +kernel)
  have t794 : Satisfied c 0x2202000001000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t719 (.cons t410 (.cons t793 (.cons t790 (.cons t215 (.cons t480 (.cons t250 (.cons t84 .nil)))))))))))))) (by decide +kernel)
  have t795 : Satisfied c 0x210000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t480 (.cons t182 (.cons t250 (.cons t93 .nil))))))))))) (by decide +kernel)
  have t796 : Satisfied c 0x100080080a02202808040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t751 (.cons t721 (.cons t720 (.cons t722 (.cons t713 (.cons t718 (.cons t717 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t724 (.cons t498 (.cons t447 (.cons t373 (.cons t673 (.cons t560 (.cons t549 (.cons t340 (.cons t612 (.cons t227 (.cons t202 (.cons t188 (.cons t186 (.cons t178 (.cons t162 (.cons t156 (.cons t794 (.cons t795 (.cons t774 (.cons t89 (.cons t265 (.cons t82 (.cons t245 (.cons t680 (.cons t704 (.cons t274 (.cons t382 (.cons t95 (.cons t98 (.cons t438 (.cons t587 (.cons t600 (.cons t525 (.cons t630 (.cons t437 (.cons t644 (.cons t559 (.cons t99 (.cons t22 (.cons t242 (.cons t243 (.cons t14 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t797 : Satisfied c 0x100080000a0220a808000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t719 (.cons t718 (.cons t717 (.cons t751 (.cons t721 (.cons t720 (.cons t730 (.cons t188 (.cons t156 (.cons t774 (.cons t83 (.cons t373 (.cons t454 (.cons t796 (.cons t208 (.cons t290 (.cons t349 (.cons t372 (.cons t699 (.cons t161 (.cons t81 (.cons t94 (.cons t314 (.cons t245 (.cons t95 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t798 : Satisfied c 0x10000000800620800800000100200800000002002000a200000000000008000000000 :=
    rup_sound (.cons t713 (.cons t717 (.cons t730 (.cons t728 (.cons t720 (.cons t722 (.cons t719 (.cons t724 (.cons t718 (.cons t704 (.cons t680 (.cons t612 (.cons t188 (.cons t438 (.cons t587 (.cons t600 (.cons t525 (.cons t555 (.cons t630 (.cons t99 (.cons t102 (.cons t242 (.cons t668 (.cons t547 (.cons t677 (.cons t86 (.cons t13 (.cons t644 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t799 : Satisfied c 0x100040000a02288808042000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t720 (.cons t718 (.cons t721 (.cons t722 (.cons t730 (.cons t732 (.cons t731 (.cons t726 (.cons t716 (.cons t546 (.cons t543 (.cons t498 (.cons t447 (.cons t373 (.cons t709 (.cons t673 (.cons t560 (.cons t549 (.cons t141 (.cons t612 (.cons t227 (.cons t178 (.cons t162 (.cons t156 (.cons t774 (.cons t82 (.cons t245 (.cons t680 (.cons t428 (.cons t798 (.cons t95 (.cons t569 (.cons t710 (.cons t520 (.cons t411 (.cons t96 (.cons t67 (.cons t643 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t800 : Satisfied c 0x2004080202424a008040080200020000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t720 (.cons t719 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t718 (.cons t723 (.cons t732 (.cons t731 (.cons t714 (.cons t679 (.cons t488 (.cons t373 (.cons t549 (.cons t141 (.cons t795 (.cons t704 (.cons t605 (.cons t424 (.cons t428 (.cons t558 (.cons t129 (.cons t98 (.cons t40 (.cons t644 (.cons t482 (.cons t672 (.cons t72 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t801 : Satisfied c 0xa0220a808040000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t734 (.cons t727 (.cons t719 (.cons t728 (.cons t722 (.cons t718 (.cons t720 (.cons t721 (.cons t717 (.cons t731 (.cons t93 (.cons t797 (.cons t141 (.cons t620 (.cons t202 (.cons t188 (.cons t186 (.cons t178 (.cons t794 (.cons t774 (.cons t503 (.cons t373 (.cons t454 (.cons t799 (.cons t391 (.cons t430 (.cons t461 (.cons t488 (.cons t706 (.cons t800 (.cons t94 (.cons t563 (.cons t123 (.cons t556 (.cons t247 (.cons t216 (.cons t57 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t802 : Satisfied c 0x800080008040800084008000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t720 (.cons t563 (.cons t216 (.cons t97 .nil))))) (by decide +kernel)
  have t803 : Satisfied c 0x20040006020008000080000208000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t732 (.cons t141 (.cons t184 (.cons t371 (.cons t397 (.cons t45 .nil))))))))))))) (by decide +kernel)
  have t804 : Satisfied c 0x800088008048808080008000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t720 (.cons t721 (.cons t265 (.cons t802 (.cons t94 .nil)))))) (by decide +kernel)
  have t805 : Satisfied c 0x100040800000248808080000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t720 (.cons t719 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t718 (.cons t723 (.cons t732 (.cons t731 (.cons t714 (.cons t306 (.cons t141 (.cons t202 (.cons t188 (.cons t186 (.cons t162 (.cons t795 (.cons t272 (.cons t391 (.cons t461 (.cons t488 (.cons t803 (.cons t804 (.cons t704 (.cons t424 (.cons t428 (.cons t558 (.cons t129 (.cons t98 (.cons t42 (.cons t45 (.cons t644 (.cons t647 (.cons t482 (.cons t672 (.cons t573 (.cons t72 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t806 : Satisfied c 0x10000008000228a808880800200080100008000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t202 (.cons t188 (.cons t186 (.cons t795 (.cons t448 (.cons t559 (.cons t42 (.cons t5 (.cons t390 .nil)))))))))))))))))) (by decide +kernel)
  have t807 : Satisfied c 0xa200008a024828000080808200080000000000008000020000000000000000000000 :=
    rup_sound (.cons t717 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t718 (.cons t728 (.cons t729 (.cons t725 (.cons t724 (.cons t704 (.cons t432 (.cons t42 (.cons t554 (.cons t482 (.cons t61 .nil)))))))))))))))) (by decide +kernel)
  have t808 : Satisfied c 0x40000000688888882000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t306 (.cons t795 (.cons t232 (.cons t247 (.cons t3 .nil)))))))))) (by decide +kernel)
  have t809 : Satisfied c 0x40000a02208808000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t734 (.cons t727 (.cons t728 (.cons t717 (.cons t721 (.cons t720 (.cons t722 (.cons t719 (.cons t718 (.cons t93 (.cons t202 (.cons t188 (.cons t186 (.cons t178 (.cons t162 (.cons t156 (.cons t795 (.cons t774 (.cons t141 (.cons t306 (.cons t794 (.cons t801 (.cons t805 (.cons t82 (.cons t704 (.cons t309 (.cons t221 (.cons t424 (.cons t428 (.cons t806 (.cons t98 (.cons t378 (.cons t483 (.cons t514 (.cons t808 (.cons t553 (.cons t807 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t810 : Satisfied c 0xa02208808000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t713 (.cons t728 (.cons t724 (.cons t717 (.cons t718 (.cons t722 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t732 (.cons t93 (.cons t612 (.cons t227 (.cons t202 (.cons t188 (.cons t186 (.cons t795 (.cons t809 (.cons t83 (.cons t797 (.cons t560 (.cons t673 (.cons t447 (.cons t190 (.cons t354 (.cons t423 (.cons t494 (.cons t510 (.cons t513 (.cons t99 (.cons t637 (.cons t507 (.cons t655 (.cons t27 (.cons t145 (.cons t542 (.cons t669 (.cons t422 (.cons t71 (.cons t18 (.cons t633 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t811 : Satisfied c 0x40400008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t721 (.cons t176 (.cons t398 (.cons t131 (.cons t152 (.cons t699 (.cons t94 .nil)))))))))) (by decide +kernel)
  have t812 : Satisfied c 0x62aa8a808000004000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t727 (.cons t729 (.cons t730 (.cons t795 (.cons t434 (.cons t218 (.cons t8 .nil)))))))) (by decide +kernel)
  have t813 : Satisfied c 0x20040006020008000080000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t701 (.cons t803 .nil)) (by decide +kernel)
  have t814 : Satisfied c 0x100040000408008008000004000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t727 (.cons t729 (.cons t718 (.cons t717 (.cons t728 (.cons t730 (.cons t719 (.cons t218 (.cons t461 (.cons t434 (.cons t451 (.cons t446 (.cons t306 (.cons t305 (.cons t238 (.cons t192 (.cons t173 (.cons t202 (.cons t224 (.cons t812 (.cons t7 (.cons t426 (.cons t339 (.cons t341 (.cons t99 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t815 : Satisfied c 0x40000408008008000004200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t718 (.cons t238 (.cons t143 (.cons t176 (.cons t173 (.cons t357 (.cons t814 (.cons t93 (.cons t80 (.cons t267 .nil)))))))))))))))))) (by decide +kernel)
  have t816 : Satisfied c 0x40004400008000000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t387 (.cons t238 (.cons t158 (.cons t115 (.cons t813 .nil)))))) (by decide +kernel)
  have t817 : Satisfied c 0x40000408008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t721 (.cons t395 (.cons t816 (.cons t176 (.cons t398 (.cons t815 (.cons t94 .nil)))))))))) (by decide +kernel)
  have t818 : Satisfied c 0x40000400008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t723 (.cons t717 (.cons t751 (.cons t721 (.cons t727 (.cons t720 (.cons t722 (.cons t719 (.cons t718 (.cons t728 (.cons t729 (.cons t725 (.cons t724 (.cons t716 (.cons t811 (.cons t176 (.cons t682 (.cons t395 (.cons t192 (.cons t173 (.cons t143 (.cons t238 (.cons t305 (.cons t306 (.cons t387 (.cons t816 (.cons t817 (.cons t694 (.cons t704 (.cons t225 (.cons t221 (.cons t424 (.cons t428 (.cons t151 (.cons t88 (.cons t186 (.cons t202 (.cons t224 (.cons t322 (.cons t806 (.cons t42 (.cons t98 (.cons t554 (.cons t482 (.cons t378 (.cons t632 (.cons t60 .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t819 : Satisfied c 0x100880080400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t751 (.cons t721 (.cons t176 (.cons t178 (.cons t268 (.cons t89 .nil))))))))) (by decide +kernel)
  have t820 : Satisfied c 0x880080400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t718 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t717 (.cons t176 (.cons t395 (.cons t173 (.cons t819 (.cons t93 (.cons t693 (.cons t267 (.cons t78 (.cons t254 .nil))))))))))))))))))) (by decide +kernel)
  have t821 : Satisfied c 0x400008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t721 (.cons t398 (.cons t176 (.cons t811 (.cons t818 (.cons t820 (.cons t160 (.cons t694 (.cons t357 (.cons t94 .nil))))))))))))) (by decide +kernel)
  have t822 : Satisfied c 0x8480000900008000004000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t719 (.cons t751 (.cons t730 (.cons t725 (.cons t427 (.cons t426 (.cons t408 (.cons t370 (.cons t307 (.cons t304 (.cons t160 (.cons t144 (.cons t142 (.cons t569 (.cons t261 (.cons t429 (.cons t77 (.cons t91 (.cons t538 (.cons t280 (.cons t110 (.cons t123 (.cons t124 (.cons t114 (.cons t499 (.cons t199 (.cons t25 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t823 : Satisfied c 0x8480000008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t722 (.cons t728 (.cons t720 (.cons t721 (.cons t717 (.cons t718 (.cons t751 (.cons t821 (.cons t142 (.cons t160 (.cons t162 (.cons t304 (.cons t90 (.cons t822 (.cons t94 (.cons t451 (.cons t434 (.cons t91 .nil)))))))))))))))))) (by decide +kernel)
  have t824 : Satisfied c 0x208800008008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t721 (.cons t728 (.cons t717 (.cons t718 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t90 (.cons t693 (.cons t254 (.cons t267 (.cons t80 .nil))))))))))))) (by decide +kernel)
  have t825 : Satisfied c 0x8080008008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t751 (.cons t718 (.cons t720 (.cons t721 (.cons t823 (.cons t824 (.cons t178 (.cons t224 (.cons t774 (.cons t89 (.cons t372 (.cons t699 (.cons t94 .nil)))))))))))))) (by decide +kernel)
  have t826 : Satisfied c 0x8080000008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t751 (.cons t721 (.cons t718 (.cons t717 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t821 (.cons t823 (.cons t825 (.cons t158 (.cons t174 (.cons t371 (.cons t373 (.cons t177 (.cons t774 (.cons t83 (.cons t89 (.cons t170 (.cons t185 (.cons t203 (.cons t275 (.cons t317 (.cons t139 (.cons t346 (.cons t795 (.cons t22 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t827 : Satisfied c 0x800208180008040008000108000000000008000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t713 (.cons t721 (.cons t720 (.cons t730 (.cons t298 (.cons t460 (.cons t464 (.cons t229 (.cons t100 (.cons t95 (.cons t244 .nil))))))))))))) (by decide +kernel)
  have t828 : Satisfied c 0x20000000002101000000000002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t728 (.cons t730 (.cons t719 (.cons t457 (.cons t510 (.cons t580 (.cons t99 .nil))))))))) (by decide +kernel)
  have t829 : Satisfied c 0x24000002288828008040008000000000000000008000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t718 (.cons t729 (.cons t719 (.cons t732 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t724 (.cons t318 (.cons t673 (.cons t366 (.cons t288 (.cons t774 (.cons t692 (.cons t266 (.cons t265 (.cons t161 (.cons t821 (.cons t12 (.cons t211 (.cons t220 (.cons t457 (.cons t460 (.cons t565 (.cons t298 (.cons t417 (.cons t827 (.cons t27 (.cons t828 (.cons t48 (.cons t656 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t830 : Satisfied c 0x40080000008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t720 (.cons t719 (.cons t730 (.cons t713 (.cons t717 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t724 (.cons t826 (.cons t288 (.cons t774 (.cons t266 (.cons t265 (.cons t821 (.cons t119 (.cons t193 (.cons t236 (.cons t239 (.cons t267 (.cons t83 (.cons t673 (.cons t515 (.cons t318 (.cons t508 (.cons t829 (.cons t271 (.cons t276 (.cons t795 (.cons t436 (.cons t457 (.cons t460 (.cons t417 (.cons t828 (.cons t827 (.cons t52 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t831 : Satisfied c 0x204000000288228008040000000000000008000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t727 (.cons t734 (.cons t717 (.cons t718 (.cons t720 (.cons t722 (.cons t719 (.cons t318 (.cons t692 (.cons t288 (.cons t285 (.cons t266 (.cons t265 (.cons t161 (.cons t821 (.cons t93 (.cons t293 (.cons t409 (.cons t577 (.cons t11 (.cons t98 (.cons t217 .nil))))))))))))))))))))))) (by decide +kernel)
  have t832 : Satisfied c 0x80000008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t721 (.cons t728 (.cons t717 (.cons t720 (.cons t719 (.cons t718 (.cons t722 (.cons t730 (.cons t732 (.cons t731 (.cons t726 (.cons t821 (.cons t826 (.cons t161 (.cons t265 (.cons t285 (.cons t288 (.cons t692 (.cons t830 (.cons t82 (.cons t144 (.cons t162 (.cons t226 (.cons t287 (.cons t307 (.cons t83 (.cons t366 (.cons t405 (.cons t538 (.cons t318 (.cons t831 (.cons t410 (.cons t702 (.cons t591 (.cons t345 (.cons t98 (.cons t413 (.cons t483 (.cons t523 (.cons t70 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t833 : Satisfied c 0x4000000104000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t722 (.cons t719 (.cons t382 (.cons t692 (.cons t704 (.cons t702 (.cons t138 (.cons t98 .nil))))))))) (by decide +kernel)
  have t834 : Satisfied c 0x4000000200208008000000008000000008000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t720 (.cons t722 (.cons t719 (.cons t692 (.cons t288 (.cons t285 (.cons t821 (.cons t98 (.cons t810 (.cons t577 .nil))))))))))) (by decide +kernel)
  have t835 : Satisfied c 0x4080000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t832 (.cons t704 (.cons t821 (.cons t265 (.cons t288 (.cons t274 (.cons t382 (.cons t774 (.cons t833 (.cons t834 (.cons t460 (.cons t251 (.cons t298 (.cons t95 (.cons t83 (.cons t245 .nil)))))))))))))))))))))) (by decide +kernel)
  have t836 : Satisfied c 0x4108000004000002000200200000000000000000000000008000000000 :=
    rup_sound (.cons t718 (.cons t713 (.cons t732 (.cons t724 (.cons t720 (.cons t728 (.cons t719 (.cons t717 (.cons t551 (.cons t479 (.cons t475 (.cons t460 (.cons t457 (.cons t246 (.cons t432 (.cons t229 (.cons t365 (.cons t671 (.cons t269 (.cons t613 (.cons t16 (.cons t102 (.cons t578 .nil))))))))))))))))))))))) (by decide +kernel)
  have t837 : Satisfied c 0x8080000a06108000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t728 (.cons t719 (.cons t717 (.cons t730 (.cons t720 (.cons t721 (.cons t751 (.cons t718 (.cons t551 (.cons t298 (.cons t251 (.cons t460 (.cons t457 (.cons t694 (.cons t774 (.cons t83 (.cons t366 (.cons t673 (.cons t709 (.cons t373 (.cons t245 (.cons t99 (.cons t637 (.cons t836 (.cons t95 (.cons t165 (.cons t208 (.cons t113 (.cons t89 (.cons t91 (.cons t193 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t838 : Satisfied c 0x8080000a04108000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t732 (.cons t720 (.cons t723 (.cons t751 (.cons t717 (.cons t718 (.cons t726 (.cons t715 (.cons t694 (.cons t432 (.cons t220 (.cons t246 (.cons t457 (.cons t460 (.cons t475 (.cons t479 (.cons t183 (.cons t251 (.cons t298 (.cons t837 (.cons t443 (.cons t458 (.cons t459 (.cons t649 (.cons t224 (.cons t128 (.cons t557 (.cons t17 (.cons t88 (.cons t403 (.cons t504 (.cons t617 (.cons t513 (.cons t308 (.cons t65 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t839 : Satisfied c 0x201200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t459 (.cons t224 (.cons t93 .nil)))))))))) (by decide +kernel)
  have t840 : Satisfied c 0x204208008000000200000200000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t727 (.cons t734 (.cons t717 (.cons t720 (.cons t722 (.cons t719 (.cons t839 (.cons t704 (.cons t821 (.cons t810 (.cons t93 (.cons t502 (.cons t309 (.cons t98 .nil))))))))))))))) (by decide +kernel)
  have t841 : Satisfied c 0x2000022200202000008002006000200000020000202000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t718 (.cons t713 (.cons t730 (.cons t729 (.cons t719 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t717 (.cons t839 (.cons t794 (.cons t774 (.cons t795 (.cons t483 (.cons t609 (.cons t488 (.cons t101 (.cons t95 (.cons t578 (.cons t668 (.cons t648 (.cons t21 (.cons t47 (.cons t379 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t842 : Satisfied c 0x80004a00208000000002100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t727 (.cons t729 (.cons t734 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t839 (.cons t293 (.cons t794 (.cons t409 (.cons t700 (.cons t795 (.cons t158 (.cons t371 (.cons t373 (.cons t21 (.cons t83 (.cons t530 .nil))))))))))))))))))))) (by decide +kernel)
  have t843 : Satisfied c 0x2080000200008008000002000000200000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t717 (.cons t722 (.cons t719 (.cons t718 (.cons t720 (.cons t730 (.cons t821 (.cons t832 (.cons t835 (.cons t838 (.cons t839 (.cons t774 (.cons t704 (.cons t680 (.cons t840 (.cons t471 (.cons t608 (.cons t671 (.cons t700 (.cons t293 (.cons t409 (.cons t842 (.cons t98 (.cons t488 (.cons t841 (.cons t95 (.cons t107 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t844 : Satisfied c 0x2000000204a88008820002100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t718 (.cons t720 (.cons t717 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t281 (.cons t293 (.cons t671 (.cons t839 (.cons t774 (.cons t795 (.cons t95 (.cons t518 (.cons t245 (.cons t5 .nil)))))))))))))))))) (by decide +kernel)
  have t845 : Satisfied c 0x2080000200008008000002100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t728 (.cons t719 (.cons t730 (.cons t720 (.cons t723 (.cons t718 (.cons t751 (.cons t843 (.cons t335 (.cons t559 (.cons t448 (.cons t821 (.cons t832 (.cons t835 (.cons t838 (.cons t839 (.cons t774 (.cons t694 (.cons t344 (.cons t842 (.cons t844 (.cons t313 (.cons t83 (.cons t88 (.cons t165 (.cons t193 (.cons t91 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t846 : Satisfied c 0x8080800004000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t751 (.cons t721 (.cons t694 (.cons t181 (.cons t360 (.cons t89 .nil))))))) (by decide +kernel)
  have t847 : Satisfied c 0x2080000200008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t821 (.cons t832 (.cons t835 (.cons t838 (.cons t839 (.cons t774 (.cons t846 (.cons t810 (.cons t293 (.cons t794 (.cons t344 (.cons t409 (.cons t700 (.cons t795 (.cons t694 (.cons t845 (.cons t122 (.cons t442 (.cons t22 (.cons t519 (.cons t530 (.cons t80 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t848 : Satisfied c 0x200200000020001100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t839 (.cons t293 (.cons t794 (.cons t409 (.cons t700 (.cons t795 (.cons t122 (.cons t442 (.cons t22 .nil))))))))))))))))) (by decide +kernel)
  have t849 : Satisfied c 0x89080048a12028000822082900800000000000000200000000000000000008000000 :=
    rup_sound (.cons t713 (.cons t717 (.cons t720 (.cons t728 (.cons t722 (.cons t730 (.cons t731 (.cons t726 (.cons t716 (.cons t727 (.cons t729 (.cons t719 (.cons t732 (.cons t724 (.cons t718 (.cons t751 (.cons t725 (.cons t699 (.cons t584 (.cons t369 (.cons t700 (.cons t671 (.cons t608 (.cons t774 (.cons t356 (.cons t383 (.cons t425 (.cons t703 (.cons t83 (.cons t67 (.cons t27 (.cons t562 (.cons t419 (.cons t535 (.cons t492 (.cons t532 (.cons t28 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t850 : Satisfied c 0x48084000800848000080080000800008000000000000000000000000000000 :=
    rup_sound (.cons t751 (.cons t721 (.cons t725 (.cons t699 (.cons t704 (.cons t694 (.cons t607 (.cons t208 (.cons t59 .nil))))))))) (by decide +kernel)
  have t851 : Satisfied c 0x80080000200008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t751 (.cons t721 (.cons t717 (.cons t713 (.cons t722 (.cons t732 (.cons t731 (.cons t726 (.cons t716 (.cons t720 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t821 (.cons t832 (.cons t835 (.cons t838 (.cons t839 (.cons t774 (.cons t846 (.cons t810 (.cons t847 (.cons t262 (.cons t848 (.cons t842 (.cons t400 (.cons t369 (.cons t293 (.cons t794 (.cons t338 (.cons t639 (.cons t409 (.cons t700 (.cons t671 (.cons t795 (.cons t694 (.cons t680 (.cons t450 (.cons t435 (.cons t89 (.cons t699 (.cons t477 (.cons t849 (.cons t21 (.cons t582 (.cons t666 (.cons t67 (.cons t492 (.cons t657 (.cons t643 (.cons t850 (.cons t83 (.cons t2 (.cons t375 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t852 : Satisfied c 0x80000200008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t718 (.cons t717 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t751 (.cons t723 (.cons t732 (.cons t731 (.cons t835 (.cons t832 (.cons t435 (.cons t432 (.cons t821 (.cons t838 (.cons t795 (.cons t839 (.cons t774 (.cons t846 (.cons t810 (.cons t455 (.cons t471 (.cons t671 (.cons t293 (.cons t847 (.cons t369 (.cons t689 (.cons t400 (.cons t262 (.cons t848 (.cons t842 (.cons t851 (.cons t195 (.cons t236 (.cons t295 (.cons t299 (.cons t568 (.cons t83 (.cons t79 (.cons t605 (.cons t440 (.cons t660 (.cons t74 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t853 : Satisfied c 0x100000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t204 (.cons t774 .nil)) (by decide +kernel)
  have t854 : Satisfied c 0x80000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t722 (.cons t751 (.cons t723 (.cons t720 (.cons t721 (.cons t718 (.cons t717 (.cons t832 (.cons t694 (.cons t835 (.cons t852 (.cons t693 (.cons t159 (.cons t254 (.cons t267 (.cons t89 (.cons t80 (.cons t853 .nil)))))))))))))))))) (by decide +kernel)
  have t855 : Satisfied c 0x40400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t723 (.cons t751 (.cons t143 (.cons t853 (.cons t142 (.cons t774 (.cons t154 (.cons t155 (.cons t237 (.cons t824 (.cons t88 (.cons t225 .nil))))))))))))))) (by decide +kernel)
  have t856 : Satisfied c 0x208000000004008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t723 (.cons t751 (.cons t722 (.cons t717 (.cons t718 (.cons t728 (.cons t727 (.cons t730 (.cons t729 (.cons t734 (.cons t719 (.cons t854 (.cons t306 (.cons t305 (.cons t143 (.cons t821 (.cons t694 (.cons t225 (.cons t221 (.cons t175 (.cons t80 (.cons t185 (.cons t237 (.cons t251 (.cons t279 (.cons t283 (.cons t810 (.cons t795 (.cons t409 (.cons t530 (.cons t313 (.cons t22 (.cons t848 (.cons t844 (.cons t303 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t857 : Satisfied c 0x90000000008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t721 (.cons t854 (.cons t305 (.cons t141 (.cons t821 (.cons t144 (.cons t185 (.cons t237 (.cons t251 (.cons t92 (.cons t810 (.cons t313 .nil))))))))))))))) (by decide +kernel)
  have t858 : Satisfied c 0x288000000002008008000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t723 (.cons t713 (.cons t720 (.cons t717 (.cons t718 (.cons t729 (.cons t725 (.cons t728 (.cons t730 (.cons t719 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t732 (.cons t854 (.cons t856 (.cons t143 (.cons t857 (.cons t88 (.cons t160 (.cons t90 (.cons t394 (.cons t153 (.cons t646 (.cons t427 (.cons t426 (.cons t278 (.cons t287 (.cons t305 (.cons t141 (.cons t455 (.cons t608 (.cons t671 (.cons t409 (.cons t586 (.cons t94 (.cons t446 (.cons t583 (.cons t434 (.cons t136 (.cons t339 (.cons t31 (.cons t99 (.cons t324 (.cons t405 (.cons t257 (.cons t37 .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t859 : Satisfied c 0x288000000002008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t751 (.cons t723 (.cons t721 (.cons t722 (.cons t720 (.cons t727 (.cons t729 (.cons t734 (.cons t718 (.cons t728 (.cons t730 (.cons t719 (.cons t854 (.cons t856 (.cons t143 (.cons t857 (.cons t88 (.cons t160 (.cons t90 (.cons t399 (.cons t646 (.cons t427 (.cons t426 (.cons t410 (.cons t408 (.cons t307 (.cons t287 (.cons t306 (.cons t858 (.cons t20 (.cons t438 (.cons t576 (.cons t600 (.cons t99 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t860 : Satisfied c 0x288000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t723 (.cons t720 (.cons t728 (.cons t717 (.cons t718 (.cons t730 (.cons t734 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t732 (.cons t856 (.cons t854 (.cons t306 (.cons t305 (.cons t143 (.cons t141 (.cons t857 (.cons t88 (.cons t160 (.cons t287 (.cons t304 (.cons t307 (.cons t278 (.cons t277 (.cons t90 (.cons t410 (.cons t427 (.cons t399 (.cons t859 (.cons t233 (.cons t705 (.cons t169 (.cons t261 (.cons t130 (.cons t3 (.cons t528 (.cons t380 (.cons t41 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t861 : Satisfied c 0x208000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t728 (.cons t721 (.cons t722 (.cons t720 (.cons t718 (.cons t717 (.cons t856 (.cons t860 (.cons t177 (.cons t267 (.cons t90 .nil))))))))))) (by decide +kernel)
  have t862 : Satisfied c 0x20000008aaaaa8a800000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t795 (.cons t93 (.cons t11 (.cons t700 .nil))))))))) (by decide +kernel)
  have t863 : Satisfied c 0x24040000200100000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t713 (.cons t720 (.cons t723 (.cons t722 (.cons t727 (.cons t734 (.cons t724 (.cons t728 (.cons t730 (.cons t719 (.cons t452 (.cons t565 (.cons t460 (.cons t457 (.cons t220 (.cons t288 (.cons t266 (.cons t265 (.cons t855 (.cons t306 (.cons t143 (.cons t671 (.cons t700 (.cons t325 (.cons t95 (.cons t50 (.cons t361 (.cons t106 (.cons t99 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t864 : Satisfied c 0x240000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t713 (.cons t751 (.cons t721 (.cons t729 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t724 (.cons t854 (.cons t861 (.cons t253 (.cons t252 (.cons t692 (.cons t288 (.cons t266 (.cons t265 (.cons t855 (.cons t306 (.cons t305 (.cons t143 (.cons t141 (.cons t821 (.cons t119 (.cons t225 (.cons t239 (.cons t267 (.cons t862 (.cons t220 (.cons t457 (.cons t460 (.cons t565 (.cons t302 (.cons t417 (.cons t452 (.cons t260 (.cons t392 (.cons t863 (.cons t44 (.cons t318 (.cons t508 (.cons t50 (.cons t827 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t865 : Satisfied c 0x200000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t718 (.cons t713 (.cons t723 (.cons t728 (.cons t734 (.cons t724 (.cons t751 (.cons t722 (.cons t721 (.cons t727 (.cons t729 (.cons t717 (.cons t854 (.cons t306 (.cons t305 (.cons t143 (.cons t141 (.cons t821 (.cons t861 (.cons t265 (.cons t266 (.cons t288 (.cons t252 (.cons t134 (.cons t864 (.cons t82 (.cons t704 (.cons t424 (.cons t428 (.cons t175 (.cons t382 (.cons t833 (.cons t834 (.cons t220 (.cons t457 (.cons t460 (.cons t565 (.cons t183 (.cons t251 (.cons t452 (.cons t863 (.cons t50 (.cons t40 (.cons t619 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t866 : Satisfied c 0x100040000000100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t713 (.cons t723 (.cons t722 (.cons t728 (.cons t727 (.cons t734 (.cons t724 (.cons t227 (.cons t224 (.cons t202 (.cons t306 (.cons t143 (.cons t220 (.cons t457 (.cons t460 (.cons t565 (.cons t452 (.cons t381 (.cons t50 .nil))))))))))))))))))))) (by decide +kernel)
  have t867 : Satisfied c 0x4000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t721 (.cons t854 (.cons t865 (.cons t866 (.cons t178 (.cons t162 (.cons t305 (.cons t141 (.cons t821 (.cons t265 (.cons t82 (.cons t704 (.cons t382 (.cons t833 (.cons t834 .nil)))))))))))))))))) (by decide +kernel)
  have t868 : Satisfied c 0x8008000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t713 (.cons t720 (.cons t721 (.cons t718 (.cons t722 (.cons t734 (.cons t731 (.cons t867 (.cons t865 (.cons t612 (.cons t250 (.cons t186 (.cons t178 (.cons t162 (.cons t854 (.cons t855 (.cons t305 (.cons t141 (.cons t821 (.cons t455 (.cons t671 (.cons t344 (.cons t92 (.cons t391 (.cons t401 (.cons t461 (.cons t488 (.cons t679 (.cons t706 (.cons t94 (.cons t396 (.cons t397 (.cons t527 (.cons t30 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t869 : Satisfied c 0x8008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t726 (.cons t728 (.cons t723 (.cons t721 (.cons t720 (.cons t713 (.cons t719 (.cons t730 (.cons t734 (.cons t727 (.cons t722 (.cons t718 (.cons t717 (.cons t729 (.cons t821 (.cons t854 (.cons t141 (.cons t143 (.cons t305 (.cons t306 (.cons t865 (.cons t162 (.cons t178 (.cons t188 (.cons t202 (.cons t224 (.cons t227 (.cons t250 (.cons t866 (.cons t794 (.cons t868 (.cons t810 (.cons t408 (.cons t426 (.cons t427 (.cons t572 (.cons t646 (.cons t702 (.cons t399 (.cons t20 (.cons t438 (.cons t456 (.cons t496 (.cons t587 (.cons t600 (.cons t49 (.cons t99 (.cons t665 (.cons t679 (.cons t363 (.cons t228 (.cons t499 (.cons t82 (.cons t36 (.cons t482 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t870 : Satisfied c 0x104000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t723 (.cons t751 (.cons t254 (.cons t693 (.cons t869 (.cons t264 (.cons t286 (.cons t351 (.cons t833 (.cons t88 .nil))))))))))))) (by decide +kernel)
  have t871 : Satisfied c 0x8000000100004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t723 (.cons t722 (.cons t720 (.cons t751 (.cons t721 (.cons t254 (.cons t159 (.cons t693 (.cons t264 (.cons t286 (.cons t695 (.cons t80 (.cons t89 (.cons t853 .nil)))))))))))))))) (by decide +kernel)
  have t872 : Satisfied c 0x100000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t720 (.cons t721 (.cons t869 (.cons t264 (.cons t286 (.cons t695 (.cons t159 (.cons t820 (.cons t870 (.cons t871 (.cons t265 (.cons t285 (.cons t82 .nil))))))))))))))) (by decide +kernel)
  have t873 : Satisfied c 0x4000000000000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t721 (.cons t720 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t872 (.cons t869 (.cons t264 (.cons t286 (.cons t161 (.cons t176 (.cons t209 (.cons t265 (.cons t285 (.cons t327 (.cons t92 (.cons t137 (.cons t351 (.cons t704 (.cons t98 (.cons t93 (.cons t577 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t874 : Satisfied c 0x400000000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t873 (.cons t872 (.cons t869 (.cons t286 (.cons t853 (.cons t774 (.cons t174 (.cons t839 (.cons t824 (.cons t137 .nil))))))))))) (by decide +kernel)
  have t875 : Satisfied c 0x4000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t730 (.cons t721 (.cons t717 (.cons t718 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t720 (.cons t723 (.cons t751 (.cons t872 (.cons t874 (.cons t873 (.cons t869 (.cons t264 (.cons t286 (.cons t695 (.cons t89 (.cons t372 (.cons t501 (.cons t282 (.cons t320 (.cons t95 (.cons t137 (.cons t351 (.cons t93 (.cons t88 (.cons t313 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t876 : Satisfied c 0x8000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t730 (.cons t717 (.cons t718 (.cons t720 (.cons t723 (.cons t722 (.cons t734 (.cons t731 (.cons t713 (.cons t751 (.cons t721 (.cons t729 (.cons t725 (.cons t869 (.cons t259 (.cons t282 (.cons t489 (.cons t501 (.cons t695 (.cons t286 (.cons t264 (.cons t872 (.cons t873 (.cons t874 (.cons t89 (.cons t139 (.cons t372 (.cons t699 (.cons t320 (.cons t219 (.cons t95 (.cons t112 (.cons t127 (.cons t466 (.cons t485 (.cons t488 (.cons t511 (.cons t706 (.cons t512 (.cons t168 (.cons t875 (.cons t100 (.cons t464 (.cons t651 (.cons t598 (.cons t32 (.cons t641 (.cons t500 (.cons t391 (.cons t33 .nil)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t877 : Satisfied c 0x10000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t718 (.cons t311 .nil))) (by decide +kernel)
  have t878 : Satisfied c 0x10000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t717 (.cons t531 .nil))) (by decide +kernel)
  have t879 : Satisfied c 0x40000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t717 (.cons t534 .nil))) (by decide +kernel)
  have t880 : Satisfied c 0x1000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t718 (.cons t539 .nil))) (by decide +kernel)
  have t881 : Satisfied c 0x100000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t713 (.cons t675 .nil))) (by decide +kernel)
  have t882 : Satisfied c 0x4000000000000000 :=
    rup_sound (.cons t876 (.cons t708 .nil)) (by decide +kernel)
  have t883 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t717 (.cons t337 .nil))) (by decide +kernel)
  have t884 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t718 (.cons t319 .nil))) (by decide +kernel)
  have t885 : Satisfied c 0x8000000200004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t718 (.cons t876 (.cons t884 (.cons t722 (.cons t721 (.cons t728 (.cons t883 (.cons t730 (.cons t720 (.cons t723 (.cons t751 (.cons t166 (.cons t164 (.cons t420 (.cons t264 (.cons t286 (.cons t501 (.cons t282 (.cons t89 (.cons t90 (.cons t320 (.cons t95 (.cons t88 (.cons t321 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t886 : Satisfied c 0x4000000000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t883 (.cons t876 (.cons t161 (.cons t176 (.cons t265 (.cons t791 .nil)))))))) (by decide +kernel)
  have t887 : Satisfied c 0x8000000000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t871 (.cons t885 .nil)) (by decide +kernel)
  have t888 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t887 .nil)) (by decide +kernel)
  have t889 : Satisfied c 0x208000000a08000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t721 (.cons t718 (.cons t876 (.cons t722 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t888 (.cons t884 (.cons t90 (.cons t396 (.cons t191 (.cons t93 (.cons t842 .nil)))))))))))))))) (by decide +kernel)
  have t890 : Satisfied c 0x8000040a08080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t883 (.cons t720 (.cons t728 (.cons t884 (.cons t719 (.cons t730 (.cons t717 (.cons t718 (.cons t876 (.cons t888 (.cons t727 (.cons t200 (.cons t292 (.cons t372 (.cons t139 (.cons t889 (.cons t156 (.cons t188 (.cons t202 (.cons t224 (.cons t250 (.cons t290 (.cons t95 (.cons t83 (.cons t460 (.cons t270 (.cons t396 (.cons t150 (.cons t454 (.cons t10 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t891 : Satisfied c 0x108000040806000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t717 (.cons t718 (.cons t720 (.cons t728 (.cons t719 (.cons t730 (.cons t751 (.cons t884 (.cons t883 (.cons t888 (.cons t450 (.cons t435 (.cons t200 (.cons t372 (.cons t349 (.cons t188 (.cons t290 (.cons t309 (.cons t83 (.cons t75 (.cons t454 .nil)))))))))))))))))))))) (by decide +kernel)
  have t892 : Satisfied c 0x28800040806080000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t751 (.cons t720 (.cons t728 (.cons t719 (.cons t713 (.cons t717 (.cons t876 (.cons t723 (.cons t884 (.cons t729 (.cons t725 (.cons t724 (.cons t722 (.cons t888 (.cons t730 (.cons t882 (.cons t732 (.cons t731 (.cons t700 (.cons t891 (.cons t476 (.cons t680 (.cons t435 (.cons t297 (.cons t200 (.cons t292 (.cons t699 (.cons t346 (.cons t139 (.cons t80 (.cons t83 (.cons t603 (.cons t689 (.cons t393 (.cons t374 (.cons t505 (.cons t366 (.cons t149 (.cons t55 (.cons t69 (.cons t362 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t893 : Satisfied c 0x10000040200200000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t713 (.cons t717 (.cons t718 (.cons t876 (.cons t728 (.cons t727 (.cons t730 (.cons t734 (.cons t719 (.cons t729 (.cons t732 (.cons t880 (.cons t724 (.cons t733 (.cons t293 (.cons t700 (.cons t604 (.cons t471 (.cons t839 (.cons t795 (.cons t684 (.cons t346 (.cons t139 (.cons t279 (.cons t389 (.cons t530 (.cons t524 (.cons t22 (.cons t848 (.cons t147 (.cons t602 (.cons t34 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t894 : Satisfied c 0x8000040a00080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t734 (.cons t727 (.cons t719 (.cons t728 (.cons t722 (.cons t884 (.cons t888 (.cons t890 (.cons t838 (.cons t839 (.cons t891 (.cons t93 (.cons t893 (.cons t694 (.cons t892 .nil))))))))))))))) (by decide +kernel)
  have t895 : Satisfied c 0x8000040200080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t728 (.cons t719 (.cons t727 (.cons t734 (.cons t713 (.cons t720 (.cons t883 (.cons t717 (.cons t876 (.cons t722 (.cons t888 (.cons t730 (.cons t882 (.cons t732 (.cons t731 (.cons t346 (.cons t372 (.cons t699 (.cons t292 (.cons t297 (.cons t894 (.cons t173 (.cons t395 (.cons t682 (.cons t93 (.cons t156 (.cons t227 (.cons t612 (.cons t290 (.cons t95 (.cons t456 (.cons t659 (.cons t414 (.cons t69 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t896 : Satisfied c 0x80400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t884 (.cons t359 (.cons t820 .nil)))) (by decide +kernel)
  have t897 : Satisfied c 0x8800000200080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t717 (.cons t720 (.cons t722 (.cons t728 (.cons t888 (.cons t884 (.cons t883 (.cons t876 (.cons t751 (.cons t721 (.cons t879 (.cons t725 (.cons t895 (.cons t89 (.cons t177 (.cons t178 (.cons t193 (.cons t236 (.cons t406 (.cons t90 (.cons t91 (.cons t206 (.cons t704 (.cons t846 (.cons t355 (.cons t126 (.cons t462 (.cons t579 (.cons t581 (.cons t58 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t898 : Satisfied c 0x8400000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t718 (.cons t720 (.cons t722 (.cons t721 (.cons t728 (.cons t160 (.cons t162 (.cons t694 (.cons t90 .nil))))))))) (by decide +kernel)
  have t899 : Satisfied c 0x208000000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t721 (.cons t883 (.cons t751 (.cons t722 (.cons t727 (.cons t734 (.cons t720 (.cons t888 (.cons t728 (.cons t884 (.cons t719 (.cons t730 (.cons t898 (.cons t897 (.cons t412 (.cons t89 (.cons t208 (.cons t180 (.cons t889 (.cons t838 (.cons t839 (.cons t93 (.cons t83 (.cons t313 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t900 : Satisfied c 0x8800000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t730 (.cons t719 (.cons t884 (.cons t728 (.cons t888 (.cons t720 (.cons t717 (.cons t718 (.cons t721 (.cons t883 (.cons t751 (.cons t876 (.cons t897 (.cons t180 (.cons t412 (.cons t89 (.cons t208 (.cons t899 (.cons t188 (.cons t224 (.cons t83 .nil))))))))))))))))))))) (by decide +kernel)
  have t901 : Satisfied c 0x8000000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t898 (.cons t900 .nil)) (by decide +kernel)
  have t902 : Satisfied c 0x40000000200200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t876 (.cons t717 (.cons t730 (.cons t719 (.cons t884 (.cons t718 (.cons t720 (.cons t883 (.cons t728 (.cons t888 (.cons t901 (.cons t288 (.cons t176 (.cons t119 (.cons t83 (.cons t318 (.cons t239 (.cons t236 (.cons t193 (.cons t692 (.cons t388 (.cons t266 (.cons t265 (.cons t161 (.cons t795 (.cons t12 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t903 : Satisfied c 0x46000000000002000020002200000020000000000000000400000000000000000000 :=
    rup_sound (.cons t876 (.cons t713 (.cons t730 (.cons t719 (.cons t884 (.cons t720 (.cons t718 (.cons t751 (.cons t721 (.cons t879 (.cons t888 (.cons t729 (.cons t723 (.cons t722 (.cons t728 (.cons t881 (.cons t727 (.cons t734 (.cons t717 (.cons t288 (.cons t176 (.cons t119 (.cons t83 (.cons t526 (.cons t318 (.cons t673 (.cons t481 (.cons t239 (.cons t236 (.cons t266 (.cons t161 (.cons t661 (.cons t548 (.cons t39 (.cons t54 (.cons t619 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t904 : Satisfied c 0x800000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t720 (.cons t888 (.cons t876 (.cons t713 (.cons t728 (.cons t730 (.cons t880 (.cons t717 (.cons t727 (.cons t879 (.cons t881 (.cons t724 (.cons t729 (.cons t878 (.cons t726 (.cons t718 (.cons t723 (.cons t884 (.cons t721 (.cons t719 (.cons t901 (.cons t692 (.cons t495 (.cons t493 (.cons t388 (.cons t288 (.cons t285 (.cons t266 (.cons t265 (.cons t176 (.cons t161 (.cons t92 (.cons t119 (.cons t193 (.cons t406 (.cons t474 (.cons t690 (.cons t83 (.cons t340 (.cons t560 (.cons t673 (.cons t125 (.cons t642 (.cons t529 (.cons t902 (.cons t220 (.cons t246 (.cons t457 (.cons t460 (.cons t479 (.cons t652 (.cons t298 (.cons t828 (.cons t99 (.cons t654 (.cons t662 (.cons t325 (.cons t903 (.cons t29 (.cons t73 (.cons t590 (.cons t624 (.cons t63 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t905 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t717 (.cons t884 (.cons t730 (.cons t722 (.cons t719 (.cons t727 (.cons t734 (.cons t876 (.cons t718 (.cons t720 (.cons t883 (.cons t728 (.cons t888 (.cons t901 (.cons t161 (.cons t176 (.cons t265 (.cons t266 (.cons t285 (.cons t288 (.cons t388 (.cons t495 (.cons t692 (.cons t904 (.cons t144 (.cons t162 (.cons t226 (.cons t287 (.cons t307 (.cons t353 (.cons t509 (.cons t83 (.cons t93 (.cons t642 (.cons t318 (.cons t409 (.cons t516 (.cons t104 (.cons t12 (.cons t645 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t906 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t718 (.cons t182 .nil))) (by decide +kernel)
  have t907 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t717 (.cons t201 .nil))) (by decide +kernel)
  have t908 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t717 (.cons t408 .nil))) (by decide +kernel)
  have t909 : Satisfied c 0x1000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t717 (.cons t410 .nil))) (by decide +kernel)
  have t910 : Satisfied c 0x1000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t718 (.cons t426 .nil))) (by decide +kernel)
  have t911 : Satisfied c 0x10000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t718 (.cons t427 .nil))) (by decide +kernel)
  have t912 : Satisfied c 0x100000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t713 (.cons t646 .nil))) (by decide +kernel)
  have t913 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t693 .nil)) (by decide +kernel)
  have t914 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t717 (.cons t159 .nil))) (by decide +kernel)
  have t915 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t718 (.cons t153 .nil))) (by decide +kernel)
  have t916 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t718 (.cons t267 .nil))) (by decide +kernel)
  have t917 : Satisfied c 0x100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t876 (.cons t230 .nil))) (by decide +kernel)
  have t918 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t905 (.cons t876 (.cons t234 .nil))) (by decide +kernel)
  have t919 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t914 (.cons t896 .nil)) (by decide +kernel)
  have t920 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t916 (.cons t721 (.cons t884 (.cons t918 (.cons t914 (.cons t883 (.cons t751 (.cons t720 (.cons t89 .nil))))))))) (by decide +kernel)
  have t921 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t920 (.cons t718 (.cons t160 .nil))) (by decide +kernel)
  have t922 : Satisfied c 0x40000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t920 (.cons t718 (.cons t304 .nil))) (by decide +kernel)
  have t923 : Satisfied c 0x10000000000 :=
    rup_sound (.cons t920 (.cons t713 (.cons t688 .nil))) (by decide +kernel)
  have t924 : Satisfied c 0x400000000000000000000000000000 :=
    rup_sound (.cons t920 (.cons t876 (.cons t509 .nil))) (by decide +kernel)
  have t925 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t920 (.cons t876 (.cons t222 .nil))) (by decide +kernel)
  have t926 : Satisfied c 0x400000000000000000000000000000000000000000000 :=
    rup_sound (.cons t920 (.cons t905 (.cons t370 .nil))) (by decide +kernel)
  have t927 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t925 (.cons t888 (.cons t884 (.cons t921 (.cons t922 (.cons t883 (.cons t918 (.cons t751 (.cons t91 .nil))))))))) (by decide +kernel)
  have t928 : Satisfied c 0x10000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t927 (.cons t717 (.cons t232 .nil))) (by decide +kernel)
  have t929 : Satisfied c 0x10000000000000000000000000000000000000 :=
    rup_sound (.cons t927 (.cons t718 (.cons t467 .nil))) (by decide +kernel)
  have t930 : Satisfied c 0x400000000000000000000000000000000000 :=
    rup_sound (.cons t927 (.cons t905 (.cons t533 .nil))) (by decide +kernel)
  have t931 : Satisfied c 0x400000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t927 (.cons t920 (.cons t273 .nil))) (by decide +kernel)
  have t932 : Satisfied c 0x400000000000000000000 :=
    rup_sound (.cons t927 (.cons t876 (.cons t597 .nil))) (by decide +kernel)
  have t933 : Satisfied c 0x40000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t927 (.cons t876 (.cons t198 .nil))) (by decide +kernel)
  have t934 : Satisfied c 0x2000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t928 (.cons t732 (.cons t912 (.cons t907 (.cons t917 (.cons t906 (.cons t911 (.cons t719 (.cons t909 (.cons t908 (.cons t734 (.cons t729 (.cons t730 (.cons t727 (.cons t910 (.cons t877 (.cons t19 .nil))))))))))))))))) (by decide +kernel)
  have t935 : Satisfied c 0x8000000000000000000 :=
    rup_sound (.cons t930 (.cons t714 (.cons t915 (.cons t923 (.cons t917 (.cons t922 (.cons t880 (.cons t720 (.cons t105 .nil))))))))) (by decide +kernel)
  have t936 : Satisfied c 0x10000000000000000000000000000000 :=
    rup_sound (.cons t934 (.cons t905 (.cons t352 .nil))) (by decide +kernel)
  have t937 : Satisfied c 0x10000000000000000000000000000000000 :=
    rup_sound (.cons t934 (.cons t717 (.cons t587 .nil))) (by decide +kernel)
  have t938 : Satisfied c 0x100000000000000 :=
    rup_sound (.cons t934 (.cons t718 (.cons t596 .nil))) (by decide +kernel)
  have t939 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t934 (.cons t717 (.cons t384 .nil))) (by decide +kernel)
  have t940 : Satisfied c 0x4000000000000000000000000000000000 :=
    rup_sound (.cons t934 (.cons t927 (.cons t310 .nil))) (by decide +kernel)
  have t941 : Satisfied c 0x40000000 :=
    rup_sound (.cons t934 (.cons t927 (.cons t640 .nil))) (by decide +kernel)
  have t942 : Satisfied c 0x400000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t935 (.cons t927 (.cons t606 .nil))) (by decide +kernel)
  have t943 : Satisfied c 0x800000000000000000000000000000000000000000 :=
    rup_sound (.cons t937 (.cons t878 (.cons t731 (.cons t942 (.cons t877 (.cons t931 (.cons t725 (.cons t930 (.cons t926 (.cons t936 (.cons t929 (.cons t908 (.cons t928 (.cons t911 (.cons t924 (.cons t730 (.cons t23 .nil))))))))))))))))) (by decide +kernel)
  have t944 : Satisfied c 0x800000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t941 (.cons t715 (.cons t939 (.cons t918 (.cons t940 (.cons t938 (.cons t937 (.cons t879 (.cons t932 (.cons t719 (.cons t727 (.cons t877 (.cons t880 (.cons t919 (.cons t913 (.cons t933 (.cons t68 .nil))))))))))))))))) (by decide +kernel)
  have t945 : Satisfied c 0x0 :=
    rup_sound (.cons t943 (.cons t944 (.cons t920 (.cons t326 .nil)))) (by decide +kernel)
  exact empty_unsat t945

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem edge275 {c : Nat → Bool} (hav : Avoid c) (hs : Symmetric c)
    (he : c 275 = true) (ht : ∀ j : Nat, 275 < j → j < 279 → c j = false)
    (h126 : c 126 = true) (h128 : c 128 = true) : False := by
  have input (code) (hc) := folded_sat hav hs (code := code) hc
  have t1 := input 1168 (by decide +kernel)
  have t2 := input 1178 (by decide +kernel)
  have t3 := input 1212 (by decide +kernel)
  have t4 := input 1214 (by decide +kernel)
  have t5 := input 1216 (by decide +kernel)
  have t6 := input 1218 (by decide +kernel)
  have t7 := input 1220 (by decide +kernel)
  have t8 := input 1222 (by decide +kernel)
  have t9 := input 1224 (by decide +kernel)
  have t10 := input 1226 (by decide +kernel)
  have t11 := input 1228 (by decide +kernel)
  have t12 := input 1234 (by decide +kernel)
  have t13 := input 1240 (by decide +kernel)
  have t14 := input 1242 (by decide +kernel)
  have t15 := input 2132 (by decide +kernel)
  have t16 := input 2178 (by decide +kernel)
  have t17 := input 2196 (by decide +kernel)
  have t18 := input 2206 (by decide +kernel)
  have t19 := input 2210 (by decide +kernel)
  have t20 := input 2216 (by decide +kernel)
  have t21 := input 2228 (by decide +kernel)
  have t22 := input 2232 (by decide +kernel)
  have t23 := input 2238 (by decide +kernel)
  have t24 := input 3168 (by decide +kernel)
  have t25 := input 3196 (by decide +kernel)
  have t26 := input 3220 (by decide +kernel)
  have t27 := input 3226 (by decide +kernel)
  have t28 := input 4136 (by decide +kernel)
  have t29 := input 4216 (by decide +kernel)
  have t30 := input 4218 (by decide +kernel)
  have t31 := input 5182 (by decide +kernel)
  have t32 := input 5186 (by decide +kernel)
  have t33 := input 5196 (by decide +kernel)
  have t34 := input 5204 (by decide +kernel)
  have t35 := input 5234 (by decide +kernel)
  have t36 := input 5240 (by decide +kernel)
  have t37 := input 5244 (by decide +kernel)
  have t38 := input 5250 (by decide +kernel)
  have t39 := input 5254 (by decide +kernel)
  have t40 := input 6184 (by decide +kernel)
  have t41 := input 6192 (by decide +kernel)
  have t42 := input 6226 (by decide +kernel)
  have t43 := input 6238 (by decide +kernel)
  have t44 := input 6298 (by decide +kernel)
  have t45 := input 6322 (by decide +kernel)
  have t46 := input 7218 (by decide +kernel)
  have t47 := input 7226 (by decide +kernel)
  have t48 := input 7260 (by decide +kernel)
  have t49 := input 7288 (by decide +kernel)
  have t50 := input 7296 (by decide +kernel)
  have t51 := input 7302 (by decide +kernel)
  have t52 := input 7316 (by decide +kernel)
  have t53 := input 7324 (by decide +kernel)
  have t54 := input 7330 (by decide +kernel)
  have t55 := input 8244 (by decide +kernel)
  have t56 := input 8248 (by decide +kernel)
  have t57 := input 8260 (by decide +kernel)
  have t58 := input 8264 (by decide +kernel)
  have t59 := input 8280 (by decide +kernel)
  have t60 := input 8292 (by decide +kernel)
  have t61 := input 8296 (by decide +kernel)
  have t62 := input 8308 (by decide +kernel)
  have t63 := input 8312 (by decide +kernel)
  have t64 := input 8328 (by decide +kernel)
  have t65 := input 8340 (by decide +kernel)
  have t66 := input 9294 (by decide +kernel)
  have t67 := input 9312 (by decide +kernel)
  have t68 := input 9334 (by decide +kernel)
  have t69 := input 10302 (by decide +kernel)
  have t70 := input 10310 (by decide +kernel)
  have t71 := input 10330 (by decide +kernel)
  have t72 := input 10342 (by decide +kernel)
  have t73 := input 10350 (by decide +kernel)
  have t74 := input 11266 (by decide +kernel)
  have t75 := input 11298 (by decide +kernel)
  have t76 := input 11332 (by decide +kernel)
  have t77 := input 11350 (by decide +kernel)
  have t78 := input 11356 (by decide +kernel)
  have t79 := input 11360 (by decide +kernel)
  have t80 := input 12292 (by decide +kernel)
  have t81 := input 12346 (by decide +kernel)
  have t82 := input 12360 (by decide +kernel)
  have t83 := input 13344 (by decide +kernel)
  have t84 := input 13368 (by decide +kernel)
  have t85 := input 13370 (by decide +kernel)
  have t86 := input 17412 (by decide +kernel)
  have t87 := input 4274 (by decide +kernel)
  have t88 := input 4286 (by decide +kernel)
  have t89 := input 1282 (by decide +kernel)
  have t90 := input 2286 (by decide +kernel)
  have t91 := input 4290 (by decide +kernel)
  have t92 := input 4294 (by decide +kernel)
  have t93 := input 5298 (by decide +kernel)
  have t94 := input 6302 (by decide +kernel)
  have t95 := input 8302 (by decide +kernel)
  have t96 := input 9314 (by decide +kernel)
  have t97 := input 12314 (by decide +kernel)
  have t98 := input 12326 (by decide +kernel)
  have t99 := input 1284 (by decide +kernel)
  have t100 := input 4302 (by decide +kernel)
  have t101 := input 5308 (by decide +kernel)
  have t102 := input 6308 (by decide +kernel)
  have t103 := input 6314 (by decide +kernel)
  have t104 := input 7320 (by decide +kernel)
  have t105 := input 8318 (by decide +kernel)
  have t106 := input 9332 (by decide +kernel)
  have t107 := input 10328 (by decide +kernel)
  have t108 := input 12338 (by decide +kernel)
  have t109 := input 12350 (by decide +kernel)
  have t110 := input 1286 (by decide +kernel)
  have t111 := input 2294 (by decide +kernel)
  have t112 := input 3302 (by decide +kernel)
  have t113 := input 4306 (by decide +kernel)
  have t114 := input 4310 (by decide +kernel)
  have t115 := input 5318 (by decide +kernel)
  have t116 := input 6320 (by decide +kernel)
  have t117 := input 6326 (by decide +kernel)
  have t118 := input 7334 (by decide +kernel)
  have t119 := input 8334 (by decide +kernel)
  have t120 := input 8342 (by decide +kernel)
  have t121 := input 9350 (by decide +kernel)
  have t122 := input 10348 (by decide +kernel)
  have t123 := input 10358 (by decide +kernel)
  have t124 := input 12374 (by decide +kernel)
  have t125 := input 14376 (by decide +kernel)
  have t126 := input 14390 (by decide +kernel)
  have t127 := input 16406 (by decide +kernel)
  have t128 := input 1175 (by decide +kernel)
  have t129 := input 1189 (by decide +kernel)
  have t130 := input 1201 (by decide +kernel)
  have t131 := input 1213 (by decide +kernel)
  have t132 := input 1219 (by decide +kernel)
  have t133 := input 1251 (by decide +kernel)
  have t134 := input 1255 (by decide +kernel)
  have t135 := input 1257 (by decide +kernel)
  have t136 := input 1277 (by decide +kernel)
  have t137 := input 1287 (by decide +kernel)
  have t138 := input 1289 (by decide +kernel)
  have t139 := input 1295 (by decide +kernel)
  have t140 := input 2117 (by decide +kernel)
  have t141 := input 2217 (by decide +kernel)
  have t142 := input 2221 (by decide +kernel)
  have t143 := input 2225 (by decide +kernel)
  have t144 := input 2229 (by decide +kernel)
  have t145 := input 2239 (by decide +kernel)
  have t146 := input 2243 (by decide +kernel)
  have t147 := input 2247 (by decide +kernel)
  have t148 := input 2271 (by decide +kernel)
  have t149 := input 2275 (by decide +kernel)
  have t150 := input 2277 (by decide +kernel)
  have t151 := input 2287 (by decide +kernel)
  have t152 := input 2291 (by decide +kernel)
  have t153 := input 2297 (by decide +kernel)
  have t154 := input 2301 (by decide +kernel)
  have t155 := input 2307 (by decide +kernel)
  have t156 := input 3241 (by decide +kernel)
  have t157 := input 3249 (by decide +kernel)
  have t158 := input 3255 (by decide +kernel)
  have t159 := input 3291 (by decide +kernel)
  have t160 := input 3297 (by decide +kernel)
  have t161 := input 3313 (by decide +kernel)
  have t162 := input 3319 (by decide +kernel)
  have t163 := input 3323 (by decide +kernel)
  have t164 := input 3325 (by decide +kernel)
  have t165 := input 3329 (by decide +kernel)
  have t166 := input 4269 (by decide +kernel)
  have t167 := input 4273 (by decide +kernel)
  have t168 := input 4277 (by decide +kernel)
  have t169 := input 4287 (by decide +kernel)
  have t170 := input 4295 (by decide +kernel)
  have t171 := input 4303 (by decide +kernel)
  have t172 := input 4327 (by decide +kernel)
  have t173 := input 4333 (by decide +kernel)
  have t174 := input 4339 (by decide +kernel)
  have t175 := input 4347 (by decide +kernel)
  have t176 := input 4353 (by decide +kernel)
  have t177 := input 5299 (by decide +kernel)
  have t178 := input 5331 (by decide +kernel)
  have t179 := input 5351 (by decide +kernel)
  have t180 := input 5353 (by decide +kernel)
  have t181 := input 5357 (by decide +kernel)
  have t182 := input 5363 (by decide +kernel)
  have t183 := input 5367 (by decide +kernel)
  have t184 := input 5373 (by decide +kernel)
  have t185 := input 6309 (by decide +kernel)
  have t186 := input 6343 (by decide +kernel)
  have t187 := input 6347 (by decide +kernel)
  have t188 := input 6351 (by decide +kernel)
  have t189 := input 6363 (by decide +kernel)
  have t190 := input 6371 (by decide +kernel)
  have t191 := input 6373 (by decide +kernel)
  have t192 := input 6385 (by decide +kernel)
  have t193 := input 6403 (by decide +kernel)
  have t194 := input 7393 (by decide +kernel)
  have t195 := input 7397 (by decide +kernel)
  have t196 := input 7399 (by decide +kernel)
  have t197 := input 7405 (by decide +kernel)
  have t198 := input 7407 (by decide +kernel)
  have t199 := input 7411 (by decide +kernel)
  have t200 := input 7413 (by decide +kernel)
  have t201 := input 7425 (by decide +kernel)
  have t202 := input 8375 (by decide +kernel)
  have t203 := input 8407 (by decide +kernel)
  have t204 := input 8411 (by decide +kernel)
  have t205 := input 8413 (by decide +kernel)
  have t206 := input 8419 (by decide +kernel)
  have t207 := input 8427 (by decide +kernel)
  have t208 := input 8429 (by decide +kernel)
  have t209 := input 8433 (by decide +kernel)
  have t210 := input 8435 (by decide +kernel)
  have t211 := input 8445 (by decide +kernel)
  have t212 := input 9365 (by decide +kernel)
  have t213 := input 9375 (by decide +kernel)
  have t214 := input 9379 (by decide +kernel)
  have t215 := input 9405 (by decide +kernel)
  have t216 := input 9437 (by decide +kernel)
  have t217 := input 9451 (by decide +kernel)
  have t218 := input 9455 (by decide +kernel)
  have t219 := input 9469 (by decide +kernel)
  have t220 := input 9473 (by decide +kernel)
  have t221 := input 10389 (by decide +kernel)
  have t222 := input 10427 (by decide +kernel)
  have t223 := input 10431 (by decide +kernel)
  have t224 := input 10435 (by decide +kernel)
  have t225 := input 10447 (by decide +kernel)
  have t226 := input 10457 (by decide +kernel)
  have t227 := input 10471 (by decide +kernel)
  have t228 := input 10473 (by decide +kernel)
  have t229 := input 10491 (by decide +kernel)
  have t230 := input 11489 (by decide +kernel)
  have t231 := input 11495 (by decide +kernel)
  have t232 := input 12439 (by decide +kernel)
  have t233 := input 12483 (by decide +kernel)
  have t234 := input 12487 (by decide +kernel)
  have t235 := input 12503 (by decide +kernel)
  have t236 := input 12541 (by decide +kernel)
  have t237 := input 13523 (by decide +kernel)
  have t238 := input 13529 (by decide +kernel)
  have t239 := input 14457 (by decide +kernel)
  have t240 := input 14479 (by decide +kernel)
  have t241 := input 14495 (by decide +kernel)
  have t242 := input 14503 (by decide +kernel)
  have t243 := input 14507 (by decide +kernel)
  have t244 := input 14519 (by decide +kernel)
  have t245 := input 14527 (by decide +kernel)
  have t246 := input 14533 (by decide +kernel)
  have t247 := input 14539 (by decide +kernel)
  have t248 := input 14543 (by decide +kernel)
  have t249 := input 14555 (by decide +kernel)
  have t250 := input 14565 (by decide +kernel)
  have t251 := input 14567 (by decide +kernel)
  have t252 := input 14571 (by decide +kernel)
  have t253 := input 14581 (by decide +kernel)
  have t254 := input 15519 (by decide +kernel)
  have t255 := input 15525 (by decide +kernel)
  have t256 := input 15537 (by decide +kernel)
  have t257 := input 15557 (by decide +kernel)
  have t258 := input 15563 (by decide +kernel)
  have t259 := input 15567 (by decide +kernel)
  have t260 := input 15583 (by decide +kernel)
  have t261 := input 15587 (by decide +kernel)
  have t262 := input 15599 (by decide +kernel)
  have t263 := input 15601 (by decide +kernel)
  have t264 := input 15605 (by decide +kernel)
  have t265 := input 16573 (by decide +kernel)
  have t266 := input 16577 (by decide +kernel)
  have t267 := input 16579 (by decide +kernel)
  have t268 := input 16603 (by decide +kernel)
  have t269 := input 16605 (by decide +kernel)
  have t270 := input 16609 (by decide +kernel)
  have t271 := input 16611 (by decide +kernel)
  have t272 := input 16619 (by decide +kernel)
  have t273 := input 16621 (by decide +kernel)
  have t274 := input 16627 (by decide +kernel)
  have t275 := input 17517 (by decide +kernel)
  have t276 := input 17539 (by decide +kernel)
  have t277 := input 17567 (by decide +kernel)
  have t278 := input 17593 (by decide +kernel)
  have t279 := input 17597 (by decide +kernel)
  have t280 := input 17599 (by decide +kernel)
  have t281 := input 17603 (by decide +kernel)
  have t282 := input 17605 (by decide +kernel)
  have t283 := input 17625 (by decide +kernel)
  have t284 := input 17627 (by decide +kernel)
  have t285 := input 17631 (by decide +kernel)
  have t286 := input 17641 (by decide +kernel)
  have t287 := input 17645 (by decide +kernel)
  have t288 := input 17647 (by decide +kernel)
  have t289 := input 18439 (by decide +kernel)
  have t290 := input 18549 (by decide +kernel)
  have t291 := input 18559 (by decide +kernel)
  have t292 := input 18587 (by decide +kernel)
  have t293 := input 18591 (by decide +kernel)
  have t294 := input 18595 (by decide +kernel)
  have t295 := input 18611 (by decide +kernel)
  have t296 := input 18613 (by decide +kernel)
  have t297 := input 18619 (by decide +kernel)
  have t298 := input 18627 (by decide +kernel)
  have t299 := input 18653 (by decide +kernel)
  have t300 := input 18655 (by decide +kernel)
  have t301 := input 18659 (by decide +kernel)
  have t302 := input 18661 (by decide +kernel)
  have t303 := input 18665 (by decide +kernel)
  have t304 := input 19611 (by decide +kernel)
  have t305 := input 19613 (by decide +kernel)
  have t306 := input 19617 (by decide +kernel)
  have t307 := input 19633 (by decide +kernel)
  have t308 := input 19637 (by decide +kernel)
  have t309 := input 19645 (by decide +kernel)
  have t310 := input 19649 (by decide +kernel)
  have t311 := input 19651 (by decide +kernel)
  have t312 := input 19653 (by decide +kernel)
  have t313 := input 19655 (by decide +kernel)
  have t314 := input 19671 (by decide +kernel)
  have t315 := input 19675 (by decide +kernel)
  have t316 := input 19681 (by decide +kernel)
  have t317 := input 19685 (by decide +kernel)
  have t318 := input 19687 (by decide +kernel)
  have t319 := input 19691 (by decide +kernel)
  have t320 := input 20657 (by decide +kernel)
  have t321 := input 20663 (by decide +kernel)
  have t322 := input 20671 (by decide +kernel)
  have t323 := input 20705 (by decide +kernel)
  have t324 := input 20707 (by decide +kernel)
  have t325 := input 20711 (by decide +kernel)
  have t326 := input 21639 (by decide +kernel)
  have t327 := input 21647 (by decide +kernel)
  have t328 := input 21651 (by decide +kernel)
  have t329 := input 21673 (by decide +kernel)
  have t330 := input 21687 (by decide +kernel)
  have t331 := input 21689 (by decide +kernel)
  have t332 := input 21693 (by decide +kernel)
  have t333 := input 21715 (by decide +kernel)
  have t334 := input 21719 (by decide +kernel)
  have t335 := input 21721 (by decide +kernel)
  have t336 := input 21725 (by decide +kernel)
  have t337 := input 23649 (by decide +kernel)
  have t338 := input 23683 (by decide +kernel)
  have t339 := input 23687 (by decide +kernel)
  have t340 := input 23703 (by decide +kernel)
  have t341 := input 23713 (by decide +kernel)
  have t342 := input 23725 (by decide +kernel)
  have t343 := input 23729 (by decide +kernel)
  have t344 := input 23731 (by decide +kernel)
  have t345 := input 23733 (by decide +kernel)
  have t346 := input 23743 (by decide +kernel)
  have t347 := input 23749 (by decide +kernel)
  have t348 := input 23751 (by decide +kernel)
  have t349 := input 23759 (by decide +kernel)
  have t350 := input 23771 (by decide +kernel)
  have t351 := input 23775 (by decide +kernel)
  have t352 := input 23781 (by decide +kernel)
  have t353 := input 24753 (by decide +kernel)
  have t354 := input 24765 (by decide +kernel)
  have t355 := input 24775 (by decide +kernel)
  have t356 := input 24779 (by decide +kernel)
  have t357 := input 24781 (by decide +kernel)
  have t358 := input 24785 (by decide +kernel)
  have t359 := input 24787 (by decide +kernel)
  have t360 := input 24801 (by decide +kernel)
  have t361 := input 25731 (by decide +kernel)
  have t362 := input 25757 (by decide +kernel)
  have t363 := input 25789 (by decide +kernel)
  have t364 := input 25793 (by decide +kernel)
  have t365 := input 25807 (by decide +kernel)
  have t366 := input 25815 (by decide +kernel)
  have t367 := input 27759 (by decide +kernel)
  have t368 := input 27771 (by decide +kernel)
  have t369 := input 27783 (by decide +kernel)
  have t370 := input 27793 (by decide +kernel)
  have t371 := input 27813 (by decide +kernel)
  have t372 := input 27815 (by decide +kernel)
  have t373 := input 27825 (by decide +kernel)
  have t374 := input 27829 (by decide +kernel)
  have t375 := input 27833 (by decide +kernel)
  have t376 := input 27841 (by decide +kernel)
  have t377 := input 27845 (by decide +kernel)
  have t378 := input 27847 (by decide +kernel)
  have t379 := input 27851 (by decide +kernel)
  have t380 := input 27867 (by decide +kernel)
  have t381 := input 28793 (by decide +kernel)
  have t382 := input 28813 (by decide +kernel)
  have t383 := input 28847 (by decide +kernel)
  have t384 := input 28849 (by decide +kernel)
  have t385 := input 28855 (by decide +kernel)
  have t386 := input 28861 (by decide +kernel)
  have t387 := input 28879 (by decide +kernel)
  have t388 := input 28887 (by decide +kernel)
  have t389 := input 28891 (by decide +kernel)
  have t390 := input 29811 (by decide +kernel)
  have t391 := input 29833 (by decide +kernel)
  have t392 := input 29837 (by decide +kernel)
  have t393 := input 29863 (by decide +kernel)
  have t394 := input 29869 (by decide +kernel)
  have t395 := input 29873 (by decide +kernel)
  have t396 := input 29875 (by decide +kernel)
  have t397 := input 29879 (by decide +kernel)
  have t398 := input 29881 (by decide +kernel)
  have t399 := input 29885 (by decide +kernel)
  have t400 := input 29891 (by decide +kernel)
  have t401 := input 29895 (by decide +kernel)
  have t402 := input 29907 (by decide +kernel)
  have t403 := input 29911 (by decide +kernel)
  have t404 := input 29913 (by decide +kernel)
  have t405 := input 30831 (by decide +kernel)
  have t406 := input 30837 (by decide +kernel)
  have t407 := input 30857 (by decide +kernel)
  have t408 := input 30859 (by decide +kernel)
  have t409 := input 30863 (by decide +kernel)
  have t410 := input 30871 (by decide +kernel)
  have t411 := input 30885 (by decide +kernel)
  have t412 := input 30891 (by decide +kernel)
  have t413 := input 30901 (by decide +kernel)
  have t414 := input 30917 (by decide +kernel)
  have t415 := input 30919 (by decide +kernel)
  have t416 := input 30927 (by decide +kernel)
  have t417 := input 31873 (by decide +kernel)
  have t418 := input 31877 (by decide +kernel)
  have t419 := input 31893 (by decide +kernel)
  have t420 := input 31905 (by decide +kernel)
  have t421 := input 31907 (by decide +kernel)
  have t422 := input 31913 (by decide +kernel)
  have t423 := input 31919 (by decide +kernel)
  have t424 := input 31921 (by decide +kernel)
  have t425 := input 31925 (by decide +kernel)
  have t426 := input 31935 (by decide +kernel)
  have t427 := input 31939 (by decide +kernel)
  have t428 := input 31941 (by decide +kernel)
  have t429 := input 31947 (by decide +kernel)
  have t430 := input 31955 (by decide +kernel)
  have t431 := input 32893 (by decide +kernel)
  have t432 := input 32899 (by decide +kernel)
  have t433 := input 32931 (by decide +kernel)
  have t434 := input 32941 (by decide +kernel)
  have t435 := input 32945 (by decide +kernel)
  have t436 := input 32947 (by decide +kernel)
  have t437 := input 32957 (by decide +kernel)
  have t438 := input 32961 (by decide +kernel)
  have t439 := input 32979 (by decide +kernel)
  have t440 := input 33799 (by decide +kernel)
  have t441 := input 33925 (by decide +kernel)
  have t442 := input 33945 (by decide +kernel)
  have t443 := input 33951 (by decide +kernel)
  have t444 := input 33983 (by decide +kernel)
  have t445 := input 33991 (by decide +kernel)
  have t446 := input 33999 (by decide +kernel)
  have t447 := input 34823 (by decide +kernel)
  have t448 := input 34857 (by decide +kernel)
  have t449 := input 34899 (by decide +kernel)
  have t450 := input 34931 (by decide +kernel)
  have t451 := input 34933 (by decide +kernel)
  have t452 := input 34937 (by decide +kernel)
  have t453 := input 34939 (by decide +kernel)
  have t454 := input 34947 (by decide +kernel)
  have t455 := input 34951 (by decide +kernel)
  have t456 := input 34963 (by decide +kernel)
  have t457 := input 34975 (by decide +kernel)
  have t458 := input 34979 (by decide +kernel)
  have t459 := input 34981 (by decide +kernel)
  have t460 := input 34985 (by decide +kernel)
  have t461 := input 34987 (by decide +kernel)
  have t462 := input 34991 (by decide +kernel)
  have t463 := input 34999 (by decide +kernel)
  have t464 := input 35001 (by decide +kernel)
  have t465 := input 35005 (by decide +kernel)
  have t466 := input 35007 (by decide +kernel)
  have t467 := input 35011 (by decide +kernel)
  have t468 := input 35023 (by decide +kernel)
  have t469 := input 36001 (by decide +kernel)
  have t470 := input 36023 (by decide +kernel)
  have t471 := input 36027 (by decide +kernel)
  have t472 := input 36043 (by decide +kernel)
  have t473 := input 36935 (by decide +kernel)
  have t474 := input 36973 (by decide +kernel)
  have t475 := input 36977 (by decide +kernel)
  have t476 := input 36987 (by decide +kernel)
  have t477 := input 37007 (by decide +kernel)
  have t478 := input 37019 (by decide +kernel)
  have t479 := input 37045 (by decide +kernel)
  have t480 := input 37049 (by decide +kernel)
  have t481 := input 37051 (by decide +kernel)
  have t482 := input 37055 (by decide +kernel)
  have t483 := input 38033 (by decide +kernel)
  have t484 := input 38039 (by decide +kernel)
  have t485 := input 38041 (by decide +kernel)
  have t486 := input 38045 (by decide +kernel)
  have t487 := input 38065 (by decide +kernel)
  have t488 := input 38067 (by decide +kernel)
  have t489 := input 38071 (by decide +kernel)
  have t490 := input 38073 (by decide +kernel)
  have t491 := input 38079 (by decide +kernel)
  have t492 := input 38083 (by decide +kernel)
  have t493 := input 38087 (by decide +kernel)
  have t494 := input 38991 (by decide +kernel)
  have t495 := input 39013 (by decide +kernel)
  have t496 := input 39017 (by decide +kernel)
  have t497 := input 39025 (by decide +kernel)
  have t498 := input 39031 (by decide +kernel)
  have t499 := input 39033 (by decide +kernel)
  have t500 := input 39047 (by decide +kernel)
  have t501 := input 39059 (by decide +kernel)
  have t502 := input 39061 (by decide +kernel)
  have t503 := input 39067 (by decide +kernel)
  have t504 := input 39075 (by decide +kernel)
  have t505 := input 39089 (by decide +kernel)
  have t506 := input 39093 (by decide +kernel)
  have t507 := input 39095 (by decide +kernel)
  have t508 := input 39101 (by decide +kernel)
  have t509 := input 39107 (by decide +kernel)
  have t510 := input 39111 (by decide +kernel)
  have t511 := input 40047 (by decide +kernel)
  have t512 := input 40065 (by decide +kernel)
  have t513 := input 40079 (by decide +kernel)
  have t514 := input 40081 (by decide +kernel)
  have t515 := input 40085 (by decide +kernel)
  have t516 := input 40095 (by decide +kernel)
  have t517 := input 40101 (by decide +kernel)
  have t518 := input 40111 (by decide +kernel)
  have t519 := input 40117 (by decide +kernel)
  have t520 := input 41057 (by decide +kernel)
  have t521 := input 41105 (by decide +kernel)
  have t522 := input 41131 (by decide +kernel)
  have t523 := input 41137 (by decide +kernel)
  have t524 := input 41143 (by decide +kernel)
  have t525 := input 42079 (by decide +kernel)
  have t526 := input 42091 (by decide +kernel)
  have t527 := input 42121 (by decide +kernel)
  have t528 := input 42125 (by decide +kernel)
  have t529 := input 42147 (by decide +kernel)
  have t530 := input 42153 (by decide +kernel)
  have t531 := input 42155 (by decide +kernel)
  have t532 := input 42159 (by decide +kernel)
  have t533 := input 43015 (by decide +kernel)
  have t534 := input 43093 (by decide +kernel)
  have t535 := input 43127 (by decide +kernel)
  have t536 := input 43151 (by decide +kernel)
  have t537 := input 43171 (by decide +kernel)
  have t538 := input 44117 (by decide +kernel)
  have t539 := input 44165 (by decide +kernel)
  have t540 := input 44199 (by decide +kernel)
  have t541 := input 44203 (by decide +kernel)
  have t542 := input 45139 (by decide +kernel)
  have t543 := input 45145 (by decide +kernel)
  have t544 := input 45167 (by decide +kernel)
  have t545 := input 45175 (by decide +kernel)
  have t546 := input 45191 (by decide +kernel)
  have t547 := input 45199 (by decide +kernel)
  have t548 := input 45201 (by decide +kernel)
  have t549 := input 45205 (by decide +kernel)
  have t550 := input 45219 (by decide +kernel)
  have t551 := input 45231 (by decide +kernel)
  have t552 := input 46167 (by decide +kernel)
  have t553 := input 46201 (by decide +kernel)
  have t554 := input 46243 (by decide +kernel)
  have t555 := input 47177 (by decide +kernel)
  have t556 := input 47189 (by decide +kernel)
  have t557 := input 47193 (by decide +kernel)
  have t558 := input 47211 (by decide +kernel)
  have t559 := input 47235 (by decide +kernel)
  have t560 := input 47241 (by decide +kernel)
  have t561 := input 47247 (by decide +kernel)
  have t562 := input 47249 (by decide +kernel)
  have t563 := input 47255 (by decide +kernel)
  have t564 := input 47263 (by decide +kernel)
  have t565 := input 47275 (by decide +kernel)
  have t566 := input 47279 (by decide +kernel)
  have t567 := input 47281 (by decide +kernel)
  have t568 := input 47283 (by decide +kernel)
  have t569 := input 47285 (by decide +kernel)
  have t570 := input 48135 (by decide +kernel)
  have t571 := input 48197 (by decide +kernel)
  have t572 := input 48211 (by decide +kernel)
  have t573 := input 48233 (by decide +kernel)
  have t574 := input 48241 (by decide +kernel)
  have t575 := input 48261 (by decide +kernel)
  have t576 := input 48267 (by decide +kernel)
  have t577 := input 48271 (by decide +kernel)
  have t578 := input 48287 (by decide +kernel)
  have t579 := input 48291 (by decide +kernel)
  have t580 := input 48305 (by decide +kernel)
  have t581 := input 49275 (by decide +kernel)
  have t582 := input 49299 (by decide +kernel)
  have t583 := input 49323 (by decide +kernel)
  have t584 := input 49329 (by decide +kernel)
  have t585 := input 50285 (by decide +kernel)
  have t586 := input 50301 (by decide +kernel)
  have t587 := input 50315 (by decide +kernel)
  have t588 := input 50331 (by decide +kernel)
  have t589 := input 50335 (by decide +kernel)
  have t590 := input 50341 (by decide +kernel)
  have t591 := input 50345 (by decide +kernel)
  have t592 := input 50349 (by decide +kernel)
  have t593 := input 51289 (by decide +kernel)
  have t594 := input 51299 (by decide +kernel)
  have t595 := input 51327 (by decide +kernel)
  have t596 := input 51333 (by decide +kernel)
  have t597 := input 51343 (by decide +kernel)
  have t598 := input 51359 (by decide +kernel)
  have t599 := input 51369 (by decide +kernel)
  have t600 := input 52231 (by decide +kernel)
  have t601 := input 52293 (by decide +kernel)
  have t602 := input 52307 (by decide +kernel)
  have t603 := input 52311 (by decide +kernel)
  have t604 := input 52313 (by decide +kernel)
  have t605 := input 52321 (by decide +kernel)
  have t606 := input 52379 (by decide +kernel)
  have t607 := input 52381 (by decide +kernel)
  have t608 := input 52389 (by decide +kernel)
  have t609 := input 52395 (by decide +kernel)
  have t610 := input 53255 (by decide +kernel)
  have t611 := input 53333 (by decide +kernel)
  have t612 := input 53339 (by decide +kernel)
  have t613 := input 53375 (by decide +kernel)
  have t614 := input 53401 (by decide +kernel)
  have t615 := input 53403 (by decide +kernel)
  have t616 := input 53413 (by decide +kernel)
  have t617 := input 53417 (by decide +kernel)
  have t618 := input 54279 (by decide +kernel)
  have t619 := input 54403 (by decide +kernel)
  have t620 := input 54419 (by decide +kernel)
  have t621 := input 54423 (by decide +kernel)
  have t622 := input 55303 (by decide +kernel)
  have t623 := input 55337 (by decide +kernel)
  have t624 := input 55351 (by decide +kernel)
  have t625 := input 55365 (by decide +kernel)
  have t626 := input 55369 (by decide +kernel)
  have t627 := input 55385 (by decide +kernel)
  have t628 := input 55419 (by decide +kernel)
  have t629 := input 55441 (by decide +kernel)
  have t630 := input 55445 (by decide +kernel)
  have t631 := input 55461 (by decide +kernel)
  have t632 := input 56327 (by decide +kernel)
  have t633 := input 56353 (by decide +kernel)
  have t634 := input 56463 (by decide +kernel)
  have t635 := input 56467 (by decide +kernel)
  have t636 := input 56469 (by decide +kernel)
  have t637 := input 57351 (by decide +kernel)
  have t638 := input 57421 (by decide +kernel)
  have t639 := input 57489 (by decide +kernel)
  have t640 := input 58407 (by decide +kernel)
  have t641 := input 58425 (by decide +kernel)
  have t642 := input 58461 (by decide +kernel)
  have t643 := input 58465 (by decide +kernel)
  have t644 := input 58511 (by decide +kernel)
  have t645 := input 58521 (by decide +kernel)
  have t646 := input 59433 (by decide +kernel)
  have t647 := input 59453 (by decide +kernel)
  have t648 := input 59461 (by decide +kernel)
  have t649 := input 59465 (by decide +kernel)
  have t650 := input 59507 (by decide +kernel)
  have t651 := input 59529 (by decide +kernel)
  have t652 := input 59533 (by decide +kernel)
  have t653 := input 59535 (by decide +kernel)
  have t654 := input 59541 (by decide +kernel)
  have t655 := input 59543 (by decide +kernel)
  have t656 := input 59547 (by decide +kernel)
  have t657 := input 59549 (by decide +kernel)
  have t658 := input 59551 (by decide +kernel)
  have t659 := input 60423 (by decide +kernel)
  have t660 := input 60557 (by decide +kernel)
  have t661 := input 61447 (by decide +kernel)
  have t662 := input 61577 (by decide +kernel)
  have t663 := input 62471 (by decide +kernel)
  have t664 := input 62519 (by decide +kernel)
  have t665 := input 62549 (by decide +kernel)
  have t666 := input 62601 (by decide +kernel)
  have t667 := input 62609 (by decide +kernel)
  have t668 := input 63513 (by decide +kernel)
  have t669 := input 63541 (by decide +kernel)
  have t670 := input 63545 (by decide +kernel)
  have t671 := input 63571 (by decide +kernel)
  have t672 := input 63579 (by decide +kernel)
  have t673 := input 63591 (by decide +kernel)
  have t674 := input 63617 (by decide +kernel)
  have t675 := input 63621 (by decide +kernel)
  have t676 := input 63639 (by decide +kernel)
  have t677 := input 64519 (by decide +kernel)
  have t678 := input 64555 (by decide +kernel)
  have t679 := input 64629 (by decide +kernel)
  have t680 := input 64643 (by decide +kernel)
  have t681 := input 65543 (by decide +kernel)
  have t682 := input 65585 (by decide +kernel)
  have t683 := input 65661 (by decide +kernel)
  have t684 := input 65665 (by decide +kernel)
  have t685 := input 66567 (by decide +kernel)
  have t686 := input 67591 (by decide +kernel)
  have t687 := input 67689 (by decide +kernel)
  have t688 := input 67705 (by decide +kernel)
  have t689 := input 67727 (by decide +kernel)
  have t690 := input 69695 (by decide +kernel)
  have t691 := input 69719 (by decide +kernel)
  have t692 := input 69749 (by decide +kernel)
  have t693 := input 69753 (by decide +kernel)
  have t694 := input 69769 (by decide +kernel)
  have t695 := input 70713 (by decide +kernel)
  have t696 := input 70743 (by decide +kernel)
  have t697 := input 70749 (by decide +kernel)
  have t698 := input 70785 (by decide +kernel)
  have t699 := input 70789 (by decide +kernel)
  have t700 := input 72711 (by decide +kernel)
  have t701 := input 72747 (by decide +kernel)
  have t702 := input 72815 (by decide +kernel)
  have t703 := input 72835 (by decide +kernel)
  have t704 := input 73735 (by decide +kernel)
  have t705 := input 74759 (by decide +kernel)
  have t706 := input 74837 (by decide +kernel)
  have t707 := input 74849 (by decide +kernel)
  have t708 := input 74863 (by decide +kernel)
  have t709 := input 75805 (by decide +kernel)
  have t710 := input 75861 (by decide +kernel)
  have t711 := input 75885 (by decide +kernel)
  have t712 := input 75895 (by decide +kernel)
  have t713 := input 76807 (by decide +kernel)
  have t714 := input 76827 (by decide +kernel)
  have t715 := input 76839 (by decide +kernel)
  have t716 := input 76869 (by decide +kernel)
  have t717 := input 76881 (by decide +kernel)
  have t718 := input 76907 (by decide +kernel)
  have t719 := input 76909 (by decide +kernel)
  have t720 := input 76915 (by decide +kernel)
  have t721 := input 77831 (by decide +kernel)
  have t722 := input 77847 (by decide +kernel)
  have t723 := input 77879 (by decide +kernel)
  have t724 := input 77925 (by decide +kernel)
  have t725 := input 78855 (by decide +kernel)
  have t726 := input 78871 (by decide +kernel)
  have t727 := input 79879 (by decide +kernel)
  have t728 := input 79969 (by decide +kernel)
  have t729 := input 80995 (by decide +kernel)
  have t730 := input 81927 (by decide +kernel)
  have t731 := input 82007 (by decide +kernel)
  have t732 := input 82951 (by decide +kernel)
  have t733 := input 83001 (by decide +kernel)
  have t734 := input 83041 (by decide +kernel)
  have t735 := input 83975 (by decide +kernel)
  have t736 := input 84003 (by decide +kernel)
  have t737 := input 84999 (by decide +kernel)
  have t738 := input 86023 (by decide +kernel)
  have t739 := input 87047 (by decide +kernel)
  have t740 := input 87123 (by decide +kernel)
  have t741 := input 87127 (by decide +kernel)
  have t742 := input 89095 (by decide +kernel)
  have t743 := input 89177 (by decide +kernel)
  have t744 := input 90119 (by decide +kernel)
  have t745 := input 91143 (by decide +kernel)
  have t746 := input 93191 (by decide +kernel)
  have t747 := input 93271 (by decide +kernel)
  have t748 := input 94215 (by decide +kernel)
  have t749 := input 96263 (by decide +kernel)
  have t750 := input 97287 (by decide +kernel)
  have t751 := input 97347 (by decide +kernel)
  have t752 := input 98311 (by decide +kernel)
  have t753 := input 98369 (by decide +kernel)
  have t754 := input 100409 (by decide +kernel)
  have t755 := input 102407 (by decide +kernel)
  have t756 := input 102423 (by decide +kernel)
  have t757 := input 103489 (by decide +kernel)
  have t758 := input 104455 (by decide +kernel)
  have t759 := input 106503 (by decide +kernel)
  have t760 := input 107563 (by decide +kernel)
  have t761 := input 108551 (by decide +kernel)
  have t762 := input 108599 (by decide +kernel)
  have t763 := input 110599 (by decide +kernel)
  have t764 := input 111623 (by decide +kernel)
  have t765 := input 112647 (by decide +kernel)
  have t766 := input 114695 (by decide +kernel)
  have t767 := input 118791 (by decide +kernel)
  have t768 := input 120839 (by decide +kernel)
  have t769 := input 124935 (by decide +kernel)
  have t770 := input 125959 (by decide +kernel)
  have t771 := input 128007 (by decide +kernel)
  have t772 := input 129031 (by decide +kernel)
  have t773 := input 131079 (by decide +kernel)
  have t774 := input 132103 (by decide +kernel)
  have t775 := input 135175 (by decide +kernel)
  have t776 := input 4363 (by decide +kernel)
  have t777 := input 12531 (by decide +kernel)
  have t778 := input 14573 (by decide +kernel)
  have t779 := input 16615 (by decide +kernel)
  have t780 := input 20699 (by decide +kernel)
  have t781 := input 22741 (by decide +kernel)
  have t782 := input 26825 (by decide +kernel)
  have t783 := input 28867 (by decide +kernel)
  have t784 := input 32951 (by decide +kernel)
  have t785 := input 34993 (by decide +kernel)
  have t786 := input 37035 (by decide +kernel)
  have t787 := input 43161 (by decide +kernel)
  have t788 := input 49287 (by decide +kernel)
  have t789 := input 51329 (by decide +kernel)
  have t790 := input 53371 (by decide +kernel)
  have t791 := input 55413 (by decide +kernel)
  have t792 := input 57455 (by decide +kernel)
  have t793 := input 65623 (by decide +kernel)
  have t794 := input 73791 (by decide +kernel)
  have t795 := input 81959 (by decide +kernel)
  have t796 := input 92169 (by decide +kernel)
  have t797 := input 139271 (by decide +kernel)
  have t798 := unit_sat ((hs 275 (by decide)).trans he)
  have t799 := unit_sat ((hs 276 (by decide)).trans (ht 276 (by decide) (by decide)))
  have t800 := unit_sat ((hs 277 (by decide)).trans (ht 277 (by decide) (by decide)))
  have t801 := unit_sat h128
  have t802 := unit_sat h126
  have t803 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t797 .nil)) (by decide +kernel)
  have t804 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t136 .nil))) (by decide +kernel)
  have t805 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t154 .nil))) (by decide +kernel)
  have t806 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t236 .nil))) (by decide +kernel)
  have t807 : Satisfied c 0x4000000000000 :=
    rup_sound (.cons t801 (.cons t798 (.cons t771 .nil))) (by decide +kernel)
  have t808 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t781 .nil)) (by decide +kernel)
  have t809 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t153 .nil))) (by decide +kernel)
  have t810 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t357 .nil))) (by decide +kernel)
  have t811 : Satisfied c 0x10000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t358 .nil))) (by decide +kernel)
  have t812 : Satisfied c 0x400000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t770 .nil))) (by decide +kernel)
  have t813 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t782 .nil)) (by decide +kernel)
  have t814 : Satisfied c 0x500040000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t804 (.cons t184 (.cons t139 (.cons t260 (.cons t231 (.cons t218 (.cons t162 (.cons t334 (.cons t114 .nil)))))))))))) (by decide +kernel)
  have t815 : Satisfied c 0x100000008100000008000000008000000008000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t805 (.cons t354 (.cons t360 (.cons t787 (.cons t121 .nil)))))) (by decide +kernel)
  have t816 : Satisfied c 0x500000888000208000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t811 (.cons t809 (.cons t803 (.cons t804 (.cons t139 (.cons t184 (.cons t260 (.cons t218 (.cons t231 (.cons t114 (.cons t468 (.cons t541 (.cons t759 (.cons t815 (.cons t403 (.cons t814 (.cons t269 (.cons t250 (.cons t228 (.cons t211 (.cons t209 (.cons t776 (.cons t264 (.cons t115 (.cons t14 (.cons t202 (.cons t224 (.cons t117 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t817 : Satisfied c 0x500000888000200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t805 (.cons t811 (.cons t803 (.cons t804 (.cons t139 (.cons t184 (.cons t260 (.cons t218 (.cons t231 (.cons t114 (.cons t468 (.cons t541 (.cons t759 (.cons t815 (.cons t793 (.cons t610 (.cons t220 (.cons t816 (.cons t308 (.cons t442 (.cons t540 (.cons t121 (.cons t104 (.cons t158 (.cons t254 (.cons t124 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t818 : Satisfied c 0x500000888000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t804 (.cons t802 (.cons t803 (.cons t811 (.cons t801 (.cons t798 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t139 (.cons t184 (.cons t260 (.cons t218 (.cons t231 (.cons t114 (.cons t759 (.cons t541 (.cons t468 (.cons t250 (.cons t228 (.cons t264 (.cons t220 (.cons t815 (.cons t817 (.cons t246 (.cons t393 (.cons t404 (.cons t411 (.cons t502 (.cons t506 (.cons t791 (.cons t118 (.cons t418 (.cons t570 (.cons t60 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t819 : Satisfied c 0x500000880000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t809 (.cons t804 (.cons t802 (.cons t803 (.cons t811 (.cons t139 (.cons t184 (.cons t260 (.cons t218 (.cons t231 (.cons t114 (.cons t738 (.cons t468 (.cons t814 (.cons t250 (.cons t211 (.cons t220 (.cons t818 (.cons t401 (.cons t425 (.cons t426 (.cons t597 (.cons t115 (.cons t119 (.cons t233 (.cons t442 (.cons t540 (.cons t516 (.cons t104 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t820 : Satisfied c 0x500000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t814 (.cons t250 (.cons t211 (.cons t218 (.cons t268 (.cons t378 (.cons t115 .nil)))))))))))) (by decide +kernel)
  have t821 : Satisfied c 0x500000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t809 (.cons t811 (.cons t801 (.cons t803 (.cons t804 (.cons t776 (.cons t231 (.cons t218 (.cons t211 (.cons t250 (.cons t814 (.cons t820 (.cons t819 (.cons t249 (.cons t400 (.cons t784 (.cons t115 (.cons t401 (.cons t510 (.cons t117 .nil))))))))))))))))))))) (by decide +kernel)
  have t822 : Satisfied c 0x400000040000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t804 (.cons t801 (.cons t802 (.cons t809 (.cons t803 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t821 (.cons t776 (.cons t264 (.cons t260 (.cons t231 (.cons t220 (.cons t218 (.cons t161 (.cons t181 (.cons t249 (.cons t376 (.cons t399 (.cons t400 (.cons t162 (.cons t112 (.cons t180 (.cons t195 (.cons t398 (.cons t401 (.cons t425 (.cons t274 (.cons t115 (.cons t118 (.cons t230 (.cons t238 (.cons t347 (.cons t372 (.cons t21 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t823 : Satisfied c 0x410000800000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t805 (.cons t809 (.cons t798 (.cons t802 (.cons t804 (.cons t803 (.cons t811 (.cons t822 (.cons t821 (.cons t776 (.cons t260 (.cons t231 (.cons t220 (.cons t218 (.cons t165 (.cons t208 (.cons t219 (.cons t114 (.cons t112 (.cons t468 (.cons t738 (.cons t597 (.cons t492 (.cons t425 (.cons t426 (.cons t119 (.cons t118 (.cons t658 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t824 : Satisfied c 0x400000000000000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t821 (.cons t776 (.cons t231 (.cons t401 (.cons t313 (.cons t112 .nil)))))))))))) (by decide +kernel)
  have t825 : Satisfied c 0x420000000002008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t809 (.cons t803 (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t801 (.cons t804 (.cons t824 (.cons t822 (.cons t821 (.cons t776 (.cons t260 (.cons t231 (.cons t218 (.cons t115 (.cons t210 (.cons t334 (.cons t335 (.cons t349 (.cons t193 (.cons t112 (.cons t114 (.cons t205 (.cons t237 (.cons t346 (.cons t423 (.cons t316 (.cons t301 (.cons t8 (.cons t409 (.cons t589 (.cons t119 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t826 : Satisfied c 0x400000800100004000000000000000000400000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t804 (.cons t802 (.cons t803 (.cons t801 (.cons t284 (.cons t822 (.cons t260 (.cons t218 (.cons t231 (.cons t315 (.cons t114 (.cons t619 (.cons t346 (.cons t672 (.cons t610 (.cons t541 (.cons t468 (.cons t389 (.cons t540 (.cons t439 (.cons t776 (.cons t473 (.cons t644 (.cons t689 (.cons t70 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t827 : Satisfied c 0x400000800100004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t798 (.cons t804 (.cons t284 (.cons t822 (.cons t260 (.cons t218 (.cons t231 (.cons t315 (.cons t114 (.cons t610 (.cons t541 (.cons t468 (.cons t456 (.cons t389 (.cons t761 (.cons t540 (.cons t532 (.cons t439 (.cons t776 (.cons t346 (.cons t619 (.cons t826 (.cons t119 (.cons t676 (.cons t241 (.cons t73 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t828 : Satisfied c 0x400000800000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t805 (.cons t804 (.cons t809 (.cons t803 (.cons t811 (.cons t821 (.cons t776 (.cons t260 (.cons t231 (.cons t220 (.cons t308 (.cons t540 (.cons t827 (.cons t112 (.cons t118 (.cons t233 .nil)))))))))))))))))) (by decide +kernel)
  have t829 : Satisfied c 0x400000000001000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t821 (.cons t776 (.cons t231 (.cons t195 (.cons t352 (.cons t112 .nil)))))))))))) (by decide +kernel)
  have t830 : Satisfied c 0x400000000000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t268 (.cons t828 .nil)) (by decide +kernel)
  have t831 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t231 (.cons t776 (.cons t821 (.cons t829 (.cons t830 (.cons t825 (.cons t208 (.cons t823 (.cons t112 (.cons t274 .nil))))))))))))))) (by decide +kernel)
  have t832 : Satisfied c 0x10000404800000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t798 (.cons t804 (.cons t152 (.cons t426 (.cons t351 (.cons t318 (.cons t219 (.cons t163 (.cons t378 (.cons t365 (.cons t92 (.cons t738 (.cons t564 (.cons t597 (.cons t119 .nil)))))))))))))))))) (by decide +kernel)
  have t833 : Satisfied c 0x210000000400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t270 (.cons t208 (.cons t363 (.cons t424 (.cons t116 .nil))))))))))) (by decide +kernel)
  have t834 : Satisfied c 0x210000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t809 (.cons t801 (.cons t802 (.cons t803 (.cons t804 (.cons t163 (.cons t208 (.cons t219 (.cons t318 (.cons t833 (.cons t832 (.cons t112 (.cons t183 (.cons t285 (.cons t314 (.cons t114 .nil))))))))))))))))) (by decide +kernel)
  have t835 : Satisfied c 0x24000400800008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t378 (.cons t175 (.cons t317 (.cons t115 .nil)))))))) (by decide +kernel)
  have t836 : Satisfied c 0x21000000800008000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t809 (.cons t811 (.cons t164 (.cons t302 (.cons t115 .nil)))))))) (by decide +kernel)
  have t837 : Satisfied c 0x200000408800008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t806 (.cons t831 (.cons t802 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t834 (.cons t163 (.cons t378 (.cons t835 (.cons t836 (.cons t110 (.cons t227 (.cons t287 (.cons t112 .nil))))))))))))))))) (by decide +kernel)
  have t838 : Satisfied c 0x200000408000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t803 (.cons t806 (.cons t809 (.cons t813 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t801 (.cons t834 (.cons t163 (.cons t783 (.cons t713 (.cons t663 (.cons t378 (.cons t365 (.cons t837 (.cons t190 (.cons t194 (.cons t424 (.cons t461 (.cons t463 (.cons t198 (.cons t117 (.cons t547 (.cons t179 (.cons t227 (.cons t172 (.cons t99 (.cons t197 (.cons t375 (.cons t116 (.cons t50 (.cons t465 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t839 : Satisfied c 0x200000400000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t806 (.cons t803 (.cons t809 (.cons t811 (.cons t802 (.cons t801 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t163 (.cons t713 (.cons t378 (.cons t834 (.cons t838 (.cons t180 (.cons t195 (.cons t398 (.cons t426 (.cons t777 (.cons t786 (.cons t199 (.cons t174 (.cons t152 (.cons t99 (.cons t115 (.cons t192 (.cons t190 (.cons t424 (.cons t53 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t840 : Satisfied c 0x400000808000000020208000000000000000000000000000000000000000000 :=
    rup_sound (.cons t811 (.cons t809 (.cons t802 (.cons t803 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t798 (.cons t801 (.cons t807 (.cons t378 (.cons t839 (.cons t211 (.cons t250 (.cons t288 (.cons t115 (.cons t174 (.cons t162 (.cons t835 (.cons t228 (.cons t209 (.cons t783 (.cons t713 (.cons t663 (.cons t50 (.cons t53 (.cons t447 (.cons t729 (.cons t453 (.cons t635 (.cons t108 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t841 : Satisfied c 0x400000808000000000208000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t809 (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t801 (.cons t805 (.cons t803 (.cons t804 (.cons t378 (.cons t839 (.cons t211 (.cons t250 (.cons t288 (.cons t115 (.cons t174 (.cons t705 (.cons t359 (.cons t356 (.cons t334 (.cons t835 (.cons t283 (.cons t269 (.cons t783 (.cons t377 (.cons t365 (.cons t840 (.cons t490 (.cons t7 (.cons t279 (.cons t507 (.cons t121 (.cons t117 (.cons t788 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t842 : Satisfied c 0x400000808000000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t802 (.cons t798 (.cons t803 (.cons t804 (.cons t801 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t378 (.cons t839 (.cons t211 (.cons t250 (.cons t288 (.cons t115 (.cons t359 (.cons t356 (.cons t334 (.cons t162 (.cons t283 (.cons t269 (.cons t201 (.cons t163 (.cons t783 (.cons t377 (.cons t365 (.cons t841 (.cons t735 (.cons t92 (.cons t7 (.cons t332 (.cons t466 (.cons t266 (.cons t3 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t843 : Satisfied c 0x400000408000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t801 (.cons t803 (.cons t804 (.cons t802 (.cons t798 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t378 (.cons t839 (.cons t211 (.cons t250 (.cons t288 (.cons t115 (.cons t174 (.cons t359 (.cons t356 (.cons t334 (.cons t835 (.cons t283 (.cons t269 (.cons t783 (.cons t377 (.cons t365 (.cons t481 (.cons t489 (.cons t518 (.cons t522 (.cons t117 (.cons t332 (.cons t488 (.cons t730 (.cons t458 (.cons t466 (.cons t148 (.cons t18 (.cons t3 (.cons t277 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t844 : Satisfied c 0x400000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t809 (.cons t801 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t803 (.cons t804 (.cons t365 (.cons t377 (.cons t378 (.cons t783 (.cons t839 (.cons t211 (.cons t250 (.cons t269 (.cons t288 (.cons t283 (.cons t835 (.cons t115 (.cons t334 (.cons t356 (.cons t359 (.cons t174 (.cons t843 (.cons t842 (.cons t353 (.cons t373 (.cons t7 (.cons t117 (.cons t507 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t845 : Satisfied c 0x40000008048000008000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t804 (.cons t802 (.cons t798 (.cons t801 (.cons t806 (.cons t805 (.cons t813 (.cons t349 (.cons t435 (.cons t523 (.cons t739 (.cons t844 (.cons t338 (.cons t507 (.cons t528 (.cons t531 (.cons t285 (.cons t103 (.cons t425 (.cons t426 (.cons t725 (.cons t199 (.cons t563 (.cons t38 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t846 : Satisfied c 0x40004008080000080000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t804 (.cons t349 (.cons t162 (.cons t307 (.cons t424 (.cons t426 (.cons t199 (.cons t182 (.cons t88 .nil)))))))))))) (by decide +kernel)
  have t847 : Satisfied c 0x88040000008080000080800100008000800000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t846 (.cons t349 (.cons t162 (.cons t307 (.cons t424 (.cons t92 (.cons t119 (.cons t184 (.cons t423 (.cons t112 .nil)))))))))))))))) (by decide +kernel)
  have t848 : Satisfied c 0x8040000008808000088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t845 (.cons t846 (.cons t349 (.cons t162 (.cons t307 (.cons t424 (.cons t739 (.cons t844 (.cons t117 (.cons t653 (.cons t748 (.cons t470 (.cons t23 (.cons t589 (.cons t847 (.cons t201 (.cons t287 (.cons t112 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t849 : Satisfied c 0x40000008808000088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t804 (.cons t798 (.cons t809 (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t803 (.cons t664 (.cons t349 (.cons t162 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t739 (.cons t844 (.cons t845 (.cons t846 (.cons t848 (.cons t155 (.cons t272 (.cons t286 (.cons t552 (.cons t114 (.cons t287 (.cons t775 (.cons t580 (.cons t14 (.cons t246 (.cons t280 (.cons t330 (.cons t484 (.cons t4 (.cons t127 (.cons t535 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t850 : Satisfied c 0x4040000000888000088008100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t798 (.cons t803 (.cons t552 (.cons t849 (.cons t412 (.cons t466 (.cons t458 (.cons t247 (.cons t730 (.cons t637 (.cons t488 (.cons t471 (.cons t664 (.cons t349 (.cons t162 (.cons t307 (.cons t739 (.cons t19 (.cons t655 (.cons t722 (.cons t127 .nil))))))))))))))))))))))) (by decide +kernel)
  have t851 : Satisfied c 0x4040008000888000088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t803 (.cons t805 (.cons t849 (.cons t788 (.cons t705 (.cons t349 (.cons t412 (.cons t850 (.cons t157 (.cons t330 (.cons t121 .nil))))))))))))) (by decide +kernel)
  have t852 : Satisfied c 0x10000000000888008880000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t801 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t505 (.cons t307 (.cons t523 (.cons t320 (.cons t739 (.cons t270 (.cons t567 (.cons t7 .nil))))))))))))))) (by decide +kernel)
  have t853 : Satisfied c 0x40000000888000088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t849 (.cons t251 (.cons t247 (.cons t779 (.cons t373 (.cons t349 (.cons t164 (.cons t852 (.cons t110 (.cons t777 (.cons t851 .nil))))))))))))))) (by decide +kernel)
  have t854 : Satisfied c 0x40000000808000088000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t806 (.cons t831 (.cons t164 (.cons t849 (.cons t373 (.cons t779 (.cons t251 (.cons t853 (.cons t343 (.cons t285 (.cons t110 .nil)))))))))))))) (by decide +kernel)
  have t855 : Satisfied c 0x40000004040000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t806 (.cons t831 (.cons t805 (.cons t300 (.cons t285 (.cons t343 (.cons t164 (.cons t373 (.cons t251 (.cons t99 .nil))))))))))))) (by decide +kernel)
  have t856 : Satisfied c 0x40000000048000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t801 (.cons t804 (.cons t803 (.cons t664 (.cons t349 (.cons t162 (.cons t307 (.cons t507 (.cons t763 (.cons t792 (.cons t300 (.cons t855 (.cons t845 (.cons t213 (.cons t621 (.cons t242 (.cons t120 (.cons t690 (.cons t691 (.cons t109 (.cons t127 (.cons t756 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t857 : Satisfied c 0x840000008000000040000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t805 (.cons t804 (.cons t809 (.cons t803 (.cons t802 (.cons t831 (.cons t401 (.cons t752 (.cons t606 (.cons t408 (.cons t780 (.cons t844 (.cons t856 (.cons t664 (.cons t525 (.cons t162 (.cons t307 (.cons t424 (.cons t114 (.cons t201 (.cons t261 (.cons t287 (.cons t544 (.cons t572 (.cons t112 (.cons t126 (.cons t454 (.cons t558 (.cons t634 (.cons t146 (.cons t145 (.cons t498 (.cons t568 (.cons t42 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t858 : Satisfied c 0x80000000800080008004800000008000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t804 (.cons t634 (.cons t749 (.cons t119 .nil)))))) (by decide +kernel)
  have t859 : Satisfied c 0x840000000000000040000100000000800000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t804 (.cons t801 (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t805 (.cons t857 (.cons t251 (.cons t466 (.cons t247 (.cons t637 (.cons t488 (.cons t373 (.cons t752 (.cons t744 (.cons t606 (.cons t598 (.cons t780 (.cons t844 (.cons t856 (.cons t664 (.cons t525 (.cons t349 (.cons t164 (.cons t162 (.cons t307 (.cons t424 (.cons t119 (.cons t232 (.cons t680 (.cons t722 (.cons t518 (.cons t566 (.cons t127 (.cons t43 (.cons t99 (.cons t747 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t860 : Satisfied c 0x840000000000000040000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t798 (.cons t807 (.cons t401 (.cons t620 (.cons t606 (.cons t598 (.cons t594 (.cons t408 (.cons t780 (.cons t844 (.cons t856 (.cons t349 (.cons t424 (.cons t739 (.cons t857 (.cons t471 (.cons t488 (.cons t247 (.cons t458 (.cons t466 (.cons t368 (.cons t714 (.cons t251 (.cons t858 (.cons t859 (.cons t447 (.cons t240 (.cons t561 (.cons t97 (.cons t271 (.cons t454 (.cons t30 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t861 : Satisfied c 0x40000000000000040000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t802 (.cons t780 (.cons t856 (.cons t349 (.cons t424 (.cons t598 (.cons t744 (.cons t401 (.cons t860 (.cons t155 (.cons t184 (.cons t779 (.cons t117 (.cons t112 (.cons t145 (.cons t858 (.cons t287 .nil))))))))))))))))))))))) (by decide +kernel)
  have t862 : Satisfied c 0x40040000008000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t805 (.cons t804 (.cons t801 (.cons t809 (.cons t803 (.cons t861 (.cons t780 (.cons t856 (.cons t846 (.cons t844 (.cons t664 (.cons t162 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t785 (.cons t201 (.cons t217 (.cons t261 (.cons t287 (.cons t775 (.cons t854 (.cons t112 (.cons t621 (.cons t311 (.cons t498 (.cons t552 (.cons t14 (.cons t127 (.cons t330 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t863 : Satisfied c 0x2000020022002000020022002000200020000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t813 (.cons t808 (.cons t809 (.cons t805 (.cons t806 (.cons t64 (.cons t63 (.cons t693 .nil))))))))) (by decide +kernel)
  have t864 : Satisfied c 0x40000008000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t802 (.cons t798 (.cons t861 (.cons t780 (.cons t856 (.cons t666 (.cons t705 (.cons t349 (.cons t164 (.cons t162 (.cons t505 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t739 (.cons t846 (.cons t862 (.cons t92 (.cons t155 (.cons t184 (.cons t316 (.cons t301 (.cons t112 (.cons t8 (.cons t460 (.cons t464 (.cons t428 (.cons t742 (.cons t258 (.cons t863 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t865 : Satisfied c 0x40000020000000020022100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t798 (.cons t811 (.cons t864 (.cons t466 (.cons t247 (.cons t730 (.cons t488 (.cons t469 (.cons t861 (.cons t780 (.cons t844 (.cons t666 (.cons t705 (.cons t164 (.cons t505 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t863 (.cons t732 (.cons t141 (.cons t854 (.cons t27 (.cons t615 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t866 : Satisfied c 0x40000000000000020010100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t798 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t864 (.cons t466 (.cons t247 (.cons t861 (.cons t780 (.cons t856 (.cons t349 (.cons t307 (.cons t523 (.cons t320 (.cons t739 (.cons t167 (.cons t745 (.cons t4 .nil))))))))))))))))))))) (by decide +kernel)
  have t867 : Satisfied c 0x40000020000000020000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t802 (.cons t864 (.cons t458 (.cons t247 (.cons t779 (.cons t637 (.cons t373 (.cons t861 (.cons t780 (.cons t844 (.cons t856 (.cons t705 (.cons t349 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t320 (.cons t739 (.cons t520 (.cons t866 (.cons t865 (.cons t361 (.cons t474 (.cons t660 (.cons t506 (.cons t79 (.cons t7 (.cons t518 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t868 : Satisfied c 0x40000000000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t806 (.cons t831 (.cons t864 (.cons t251 (.cons t779 (.cons t373 (.cons t861 (.cons t780 (.cons t164 (.cons t567 (.cons t257 (.cons t110 (.cons t854 (.cons t298 .nil))))))))))))))))) (by decide +kernel)
  have t869 : Satisfied c 0x40000000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t806 (.cons t831 (.cons t164 (.cons t864 (.cons t373 (.cons t779 (.cons t251 (.cons t868 (.cons t867 (.cons t384 (.cons t286 (.cons t110 .nil))))))))))))))) (by decide +kernel)
  have t870 : Satisfied c 0x40000000090000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t831 (.cons t180 (.cons t286 (.cons t487 (.cons t869 (.cons t739 (.cons t261 (.cons t284 (.cons t113 .nil)))))))))))) (by decide +kernel)
  have t871 : Satisfied c 0x14000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t806 (.cons t805 (.cons t803 (.cons t804 (.cons t831 (.cons t228 (.cons t180 (.cons t286 (.cons t487 (.cons t384 (.cons t869 (.cons t424 (.cons t739 (.cons t779 (.cons t134 (.cons t870 (.cons t89 (.cons t90 (.cons t350 (.cons t836 (.cons t113 (.cons t445 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t872 : Satisfied c 0x10000000020000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t804 (.cons t802 (.cons t803 (.cons t799 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t228 (.cons t180 (.cons t286 (.cons t871 (.cons t112 (.cons t549 (.cons t548 (.cons t406 (.cons t778 (.cons t460 (.cons t438 (.cons t434 (.cons t710 (.cons t709 (.cons t479 (.cons t459 (.cons t384 (.cons t381 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t683 (.cons t675 (.cons t669 (.cons t520 (.cons t495 (.cons t82 (.cons t80 (.cons t55 (.cons t140 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t873 : Satisfied c 0x10000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t804 (.cons t809 (.cons t802 (.cons t803 (.cons t806 (.cons t805 (.cons t801 (.cons t831 (.cons t869 (.cons t739 (.cons t384 (.cons t487 (.cons t286 (.cons t180 (.cons t228 (.cons t871 (.cons t112 (.cons t778 (.cons t287 (.cons t135 (.cons t89 (.cons t872 (.cons t315 (.cons t257 (.cons t113 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t874 : Satisfied c 0x208000008008008000008008108000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t809 (.cons t803 (.cons t804 (.cons t112 (.cons t103 (.cons t256 .nil))))))) (by decide +kernel)
  have t875 : Satisfied c 0x222400000008000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t811 (.cons t798 (.cons t801 (.cons t809 (.cons t831 (.cons t804 (.cons t810 (.cons t802 (.cons t246 (.cons t257 (.cons t750 (.cons t629 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t683 (.cons t182 (.cons t315 (.cons t681 (.cons t590 (.cons t115 (.cons t606 (.cons t744 (.cons t355 (.cons t132 (.cons t874 (.cons t252 (.cons t285 (.cons t566 (.cons t13 (.cons t37 (.cons t464 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t876 : Satisfied c 0x4800000008000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t803 (.cons t804 (.cons t802 (.cons t809 (.cons t246 (.cons t257 (.cons t873 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t183 (.cons t285 (.cons t777 (.cons t114 (.cons t217 (.cons t284 (.cons t287 (.cons t13 .nil))))))))))))))))))))))) (by decide +kernel)
  have t877 : Satisfied c 0x222000000008000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t804 (.cons t805 (.cons t803 (.cons t802 (.cons t801 (.cons t831 (.cons t806 (.cons t875 (.cons t876 (.cons t99 (.cons t199 (.cons t287 (.cons t112 .nil)))))))))))))) (by decide +kernel)
  have t878 : Satisfied c 0x108000008000000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t831 (.cons t803 (.cons t805 (.cons t312 (.cons t584 (.cons t377 (.cons t246 (.cons t257 (.cons t750 (.cons t614 (.cons t869 (.cons t739 (.cons t113 (.cons t446 (.cons t326 (.cons t121 .nil))))))))))))))))))) (by decide +kernel)
  have t879 : Satisfied c 0x22000000008000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t831 (.cons t801 (.cons t802 (.cons t798 (.cons t803 (.cons t809 (.cons t811 (.cons t806 (.cons t805 (.cons t813 (.cons t804 (.cons t377 (.cons t750 (.cons t382 (.cons t869 (.cons t505 (.cons t435 (.cons t523 (.cons t424 (.cons t739 (.cons t877 (.cons t184 (.cons t201 (.cons t499 (.cons t876 (.cons t111 (.cons t661 (.cons t721 (.cons t878 (.cons t401 (.cons t425 (.cons t426 (.cons t725 (.cons t340 (.cons t462 (.cons t115 (.cons t36 (.cons t446 (.cons t703 (.cons t559 (.cons t105 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t880 : Satisfied c 0x2a000000000000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t806 (.cons t805 (.cons t801 (.cons t802 (.cons t831 (.cons t879 (.cons t779 (.cons t373 (.cons t377 (.cons t257 (.cons t869 (.cons t739 (.cons t99 (.cons t199 (.cons t217 (.cons t284 (.cons t113 .nil))))))))))))))))))) (by decide +kernel)
  have t881 : Satisfied c 0x22000000000000000010000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t803 (.cons t811 (.cons t802 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t873 (.cons t505 (.cons t320 (.cons t785 (.cons t407 (.cons t614 (.cons t627 (.cons t750 (.cons t246 (.cons t377 (.cons t879 (.cons t730 (.cons t788 (.cons t880 (.cons t285 (.cons t298 (.cons t416 (.cons t777 (.cons t121 (.cons t168 (.cons t452 (.cons t104 (.cons t460 (.cons t464 (.cons t687 (.cons t59 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t882 : Satisfied c 0x6000800004000000020002100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t798 (.cons t803 (.cons t811 (.cons t802 (.cons t298 (.cons t730 (.cons t645 (.cons t685 (.cons t285 (.cons t873 (.cons t505 (.cons t320 (.cons t785 (.cons t104 (.cons t460 (.cons t464 (.cons t863 .nil)))))))))))))))))) (by decide +kernel)
  have t883 : Satisfied c 0x26000800004000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t801 (.cons t645 (.cons t881 (.cons t869 (.cons t505 (.cons t435 (.cons t424 (.cons t520 (.cons t373 (.cons t637 (.cons t779 (.cons t416 (.cons t882 (.cons t143 (.cons t361 (.cons t474 (.cons t308 (.cons t115 (.cons t392 (.cons t566 (.cons t214 (.cons t79 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t884 : Satisfied c 0x6000000008000008060001100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t811 (.cons t810 (.cons t798 (.cons t803 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t801 (.cons t506 (.cons t308 (.cons t742 (.cons t496 (.cons t143 (.cons t645 (.cons t777 (.cons t685 (.cons t285 (.cons t873 (.cons t505 (.cons t307 (.cons t523 (.cons t320 (.cons t785 (.cons t739 (.cons t9 (.cons t632 (.cons t732 (.cons t243 (.cons t339 (.cons t106 (.cons t61 (.cons t452 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t885 : Satisfied c 0x26000800000000000000001100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t801 (.cons t802 (.cons t798 (.cons t811 (.cons t803 (.cons t883 (.cons t552 (.cons t700 (.cons t685 (.cons t183 (.cons t881 (.cons t873 (.cons t869 (.cons t505 (.cons t307 (.cons t523 (.cons t424 (.cons t785 (.cons t683 (.cons t130 (.cons t142 (.cons t143 (.cons t742 (.cons t308 (.cons t115 (.cons t606 (.cons t744 (.cons t752 (.cons t454 (.cons t884 (.cons t169 (.cons t341 (.cons t755 (.cons t723 (.cons t27 (.cons t25 (.cons t726 (.cons t712 (.cons t127 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t886 : Satisfied c 0x6000800000000000020022100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t798 (.cons t802 (.cons t806 (.cons t805 (.cons t803 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t645 (.cons t700 (.cons t685 (.cons t285 (.cons t873 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t675 (.cons t495 (.cons t863 (.cons t692 (.cons t460 (.cons t591 (.cons t60 (.cons t129 (.cons t608 (.cons t118 (.cons t22 (.cons t255 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t887 : Satisfied c 0x26000800000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t798 (.cons t645 (.cons t285 (.cons t881 (.cons t869 (.cons t505 (.cons t424 (.cons t885 (.cons t886 (.cons t745 (.cons t278 (.cons t464 (.cons t104 (.cons t115 (.cons t752 .nil)))))))))))))))))))) (by decide +kernel)
  have t888 : Satisfied c 0x26000000000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t803 (.cons t802 (.cons t808 (.cons t811 (.cons t813 (.cons t831 (.cons t804 (.cons t810 (.cons t881 (.cons t873 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t785 (.cons t683 (.cons t183 (.cons t285 (.cons t685 (.cons t645 (.cons t887 (.cons t783 (.cons t163 (.cons t844 (.cons t207 (.cons t229 (.cons t278 (.cons t308 (.cons t532 (.cons t326 (.cons t114 (.cons t863 (.cons t373 (.cons t503 (.cons t159 (.cons t460 (.cons t591 (.cons t667 (.cons t21 (.cons t37 (.cons t185 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t889 : Satisfied c 0x22000400000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t831 (.cons t802 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t811 (.cons t801 (.cons t888 (.cons t881 (.cons t873 (.cons t869 (.cons t505 (.cons t320 (.cons t785 (.cons t683 (.cons t675 (.cons t520 (.cons t495 (.cons t163 (.cons t844 (.cons t278 (.cons t308 (.cons t527 (.cons t284 (.cons t89 (.cons t625 (.cons t631 (.cons t442 (.cons t863 (.cons t534 (.cons t692 (.cons t460 (.cons t57 (.cons t125 (.cons t623 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t890 : Satisfied c 0x22000000200004000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t806 (.cons t805 (.cons t803 (.cons t831 (.cons t804 (.cons t801 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t889 (.cons t888 (.cons t881 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t315 (.cons t284 (.cons t89 (.cons t111 (.cons t353 (.cons t584 (.cons t376 (.cons t22 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t891 : Satisfied c 0x108000800200000000020020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t831 (.cons t804 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t801 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t184 (.cons t201 (.cons t353 (.cons t584 (.cons t111 (.cons t22 (.cons t376 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t892 : Satisfied c 0x22000000200000000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t811 (.cons t804 (.cons t809 (.cons t803 (.cons t806 (.cons t805 (.cons t802 (.cons t801 (.cons t831 (.cons t889 (.cons t888 (.cons t881 (.cons t869 (.cons t505 (.cons t424 (.cons t739 (.cons t890 (.cons t115 (.cons t401 (.cons t891 (.cons t112 (.cons t779 (.cons t99 (.cons t217 (.cons t261 (.cons t113 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t893 : Satisfied c 0x28000008008000008000000100000000010000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t809 (.cons t811 (.cons t803 (.cons t804 (.cons t798 (.cons t869 (.cons t505 (.cons t424 (.cons t527 (.cons t391 (.cons t115 (.cons t117 (.cons t744 .nil))))))))))))))) (by decide +kernel)
  have t894 : Satisfied c 0x22000000000000000000022100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t803 (.cons t831 (.cons t804 (.cons t802 (.cons t889 (.cons t888 (.cons t881 (.cons t873 (.cons t869 (.cons t505 (.cons t320 (.cons t785 (.cons t892 (.cons t460 (.cons t181 (.cons t287 (.cons t256 (.cons t111 (.cons t182 (.cons t779 (.cons t893 (.cons t787 (.cons t863 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t895 : Satisfied c 0x8400000000000000000010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t464 (.cons t398 (.cons t184 (.cons t779 (.cons t112 .nil))))))))))) (by decide +kernel)
  have t896 : Satisfied c 0x22000000000000000000002100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t798 (.cons t811 (.cons t803 (.cons t804 (.cons t802 (.cons t801 (.cons t831 (.cons t889 (.cons t888 (.cons t869 (.cons t505 (.cons t424 (.cons t739 (.cons t894 (.cons t745 (.cons t398 (.cons t278 (.cons t464 (.cons t115 (.cons t752 (.cons t118 (.cons t234 (.cons t895 (.cons t111 (.cons t217 (.cons t261 (.cons t113 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t897 : Satisfied c 0x22000000000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t806 (.cons t805 (.cons t808 (.cons t813 (.cons t803 (.cons t831 (.cons t804 (.cons t801 (.cons t809 (.cons t811 (.cons t873 (.cons t869 (.cons t505 (.cons t320 (.cons t785 (.cons t881 (.cons t888 (.cons t889 (.cons t896 (.cons t143 (.cons t474 (.cons t496 (.cons t662 (.cons t674 (.cons t892 (.cons t460 (.cons t787 (.cons t181 (.cons t287 (.cons t61 (.cons t111 (.cons t743 (.cons t452 (.cons t239 (.cons t107 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t898 : Satisfied c 0x2000040000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t810 (.cons t813 (.cons t802 (.cons t801 (.cons t803 (.cons t811 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t897 (.cons t211 (.cons t834 (.cons t343 (.cons t567 (.cons t556 (.cons t270 (.cons t208 (.cons t873 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t675 (.cons t669 (.cons t495 (.cons t376 (.cons t399 (.cons t400 (.cons t22 (.cons t143 (.cons t451 (.cons t648 (.cons t616 (.cons t118 (.cons t55 (.cons t212 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t899 : Satisfied c 0x2000000000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t831 (.cons t804 (.cons t798 (.cons t803 (.cons t801 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t873 (.cons t869 (.cons t505 (.cons t307 (.cons t424 (.cons t320 (.cons t785 (.cons t897 (.cons t165 (.cons t211 (.cons t219 (.cons t270 (.cons t567 (.cons t343 (.cons t834 (.cons t898 (.cons t111 (.cons t114 (.cons t685 (.cons t777 (.cons t645 (.cons t788 (.cons t412 (.cons t416 (.cons t882 (.cons t121 (.cons t143 (.cons t496 (.cons t452 (.cons t599 (.cons t61 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t900 : Satisfied c 0x4000000000000000000021100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t801 (.cons t808 (.cons t798 (.cons t645 (.cons t552 (.cons t777 (.cons t285 (.cons t899 (.cons t138 (.cons t137 (.cons t395 (.cons t778 (.cons t323 (.cons t176 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t739 (.cons t474 (.cons t308 (.cons t844 (.cons t115 (.cons t392 (.cons t445 (.cons t454 (.cons t566 (.cons t214 (.cons t12 (.cons t282 (.cons t637 (.cons t416 (.cons t77 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t901 : Satisfied c 0x4000800004000000001000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t798 (.cons t802 (.cons t805 (.cons t803 (.cons t831 (.cons t899 (.cons t777 (.cons t788 (.cons t323 (.cons t412 (.cons t645 (.cons t416 (.cons t121 (.cons t309 (.cons t429 (.cons t730 (.cons t488 (.cons t285 (.cons t183 (.cons t137 (.cons t395 (.cons t869 (.cons t307 (.cons t424 (.cons t739 (.cons t131 (.cons t304 (.cons t580 (.cons t44 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t902 : Satisfied c 0x4000800004000000020020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t805 (.cons t810 (.cons t802 (.cons t811 (.cons t801 (.cons t831 (.cons t804 (.cons t808 (.cons t812 (.cons t900 (.cons t645 (.cons t552 (.cons t777 (.cons t685 (.cons t899 (.cons t138 (.cons t654 (.cons t647 (.cons t543 (.cons t323 (.cons t873 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t683 (.cons t682 (.cons t675 (.cons t669 (.cons t520 (.cons t495 (.cons t469 (.cons t486 (.cons t788 (.cons t717 (.cons t412 (.cons t416 (.cons t422 (.cons t121 (.cons t452 (.cons t497 (.cons t611 (.cons t638 (.cons t639 (.cons t649 (.cons t309 (.cons t901 (.cons t41 (.cons t448 (.cons t753 (.cons t754 (.cons t275 (.cons t40 (.cons t390 (.cons t684 (.cons t47 (.cons t28 (.cons t573 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t903 : Satisfied c 0x4000000008000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t804 (.cons t801 (.cons t802 (.cons t808 (.cons t777 (.cons t285 (.cons t183 (.cons t899 (.cons t137 (.cons t395 (.cons t778 (.cons t323 (.cons t873 (.cons t505 (.cons t435 (.cons t307 (.cons t523 (.cons t424 (.cons t320 (.cons t739 (.cons t114 (.cons t261 (.cons t284 (.cons t12 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t904 : Satisfied c 0x4000000000000000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t798 (.cons t811 (.cons t899 (.cons t903 (.cons t429 (.cons t730 (.cons t488 (.cons t469 (.cons t282 (.cons t654 (.cons t873 (.cons t307 (.cons t523 (.cons t424 (.cons t785 (.cons t902 (.cons t503 (.cons t844 (.cons t324 (.cons t342 (.cons t491 (.cons t26 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t905 : Satisfied c 0x4000000000000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t801 (.cons t802 (.cons t803 (.cons t809 (.cons t806 (.cons t808 (.cons t811 (.cons t799 (.cons t899 (.cons t323 (.cons t869 (.cons t505 (.cons t424 (.cons t138 (.cons t183 (.cons t777 (.cons t645 (.cons t903 (.cons t488 (.cons t788 (.cons t412 (.cons t416 (.cons t121 (.cons t511 (.cons t638 (.cons t639 (.cons t649 (.cons t796 (.cons t904 (.cons t652 (.cons t278 (.cons t701 (.cons t115 (.cons t795 (.cons t558 (.cons t566 (.cons t86 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t906 : Satisfied c 0x4000000000010100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t802 (.cons t831 (.cons t803 (.cons t809 (.cons t811 (.cons t899 (.cons t429 (.cons t488 (.cons t905 (.cons t395 (.cons t869 (.cons t505 (.cons t424 (.cons t739 (.cons t745 (.cons t398 (.cons t278 (.cons t844 (.cons t91 (.cons t309 (.cons t331 (.cons t445 (.cons t93 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t907 : Satisfied c 0x800004400000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t803 (.cons t831 (.cons t804 (.cons t801 (.cons t906 (.cons t779 (.cons t899 (.cons t282 (.cons t905 (.cons t778 (.cons t323 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t309 (.cons t261 (.cons t22 (.cons t111 (.cons t376 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t908 : Satisfied c 0x4008000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t803 (.cons t831 (.cons t804 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t802 (.cons t906 (.cons t779 (.cons t899 (.cons t282 (.cons t905 (.cons t395 (.cons t778 (.cons t323 (.cons t873 (.cons t869 (.cons t505 (.cons t435 (.cons t523 (.cons t320 (.cons t785 (.cons t739 (.cons t844 (.cons t907 (.cons t113 (.cons t199 (.cons t364 (.cons t111 (.cons t22 (.cons t399 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t909 : Satisfied c 0x4000000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t831 (.cons t804 (.cons t811 (.cons t801 (.cons t798 (.cons t803 (.cons t805 (.cons t905 (.cons t899 (.cons t654 (.cons t323 (.cons t873 (.cons t869 (.cons t307 (.cons t523 (.cons t424 (.cons t785 (.cons t282 (.cons t469 (.cons t488 (.cons t730 (.cons t779 (.cons t788 (.cons t429 (.cons t906 (.cons t908 (.cons t342 (.cons t491 (.cons t284 (.cons t350 (.cons t189 (.cons t188 (.cons t111 (.cons t503 (.cons t26 (.cons t309 (.cons t485 (.cons t522 (.cons t632 (.cons t106 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t910 : Satisfied c 0x4000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t809 (.cons t805 (.cons t802 (.cons t806 (.cons t803 (.cons t804 (.cons t801 (.cons t899 (.cons t778 (.cons t905 (.cons t176 (.cons t909 (.cons t112 (.cons t364 (.cons t182 (.cons t199 (.cons t786 (.cons t768 (.cons t774 (.cons t873 (.cons t869 (.cons t307 (.cons t424 (.cons t739 (.cons t495 (.cons t483 (.cons t540 (.cons t350 (.cons t733 (.cons t581 (.cons t75 (.cons t114 (.cons t279 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t911 : Satisfied c 0x100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t801 (.cons t803 (.cons t831 (.cons t804 (.cons t802 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t785 (.cons t320 (.cons t424 (.cons t523 (.cons t435 (.cons t505 (.cons t869 (.cons t873 (.cons t899 (.cons t176 (.cons t323 (.cons t778 (.cons t905 (.cons t909 (.cons t112 (.cons t398 (.cons t401 (.cons t199 (.cons t182 (.cons t364 (.cons t910 (.cons t844 (.cons t115 (.cons t111 (.cons t567 (.cons t399 (.cons t22 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t912 : Satisfied c 0x1000804000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t813 (.cons t808 (.cons t911 (.cons t809 (.cons t805 (.cons t801 (.cons t802 (.cons t803 (.cons t831 (.cons t804 (.cons t176 (.cons t778 (.cons t323 (.cons t116 (.cons t399 (.cons t164 (.cons t777 (.cons t199 (.cons t182 (.cons t111 .nil)))))))))))))))))))) (by decide +kernel)
  have t913 : Satisfied c 0x1000000008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t911 (.cons t808 (.cons t813 (.cons t801 (.cons t805 (.cons t803 (.cons t804 (.cons t809 (.cons t802 (.cons t844 (.cons t176 (.cons t192 (.cons t299 (.cons t302 (.cons t323 (.cons t778 (.cons t116 (.cons t279 (.cons t386 (.cons t465 (.cons t399 (.cons t309 (.cons t508 (.cons t912 (.cons t112 (.cons t137 (.cons t198 (.cons t314 (.cons t114 (.cons t13 (.cons t217 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t914 : Satisfied c 0x24080000080808080800080800080000080000080800000800000000000000000000 :=
    rup_sound (.cons t802 (.cons t803 (.cons t809 (.cons t811 (.cons t801 (.cons t831 (.cons t812 (.cons t317 (.cons t198 (.cons t844 (.cons t115 (.cons t606 (.cons t454 (.cons t81 .nil)))))))))))))) (by decide +kernel)
  have t915 : Satisfied c 0x40000088008008000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t804 (.cons t802 (.cons t798 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t801 (.cons t201 (.cons t287 (.cons t112 (.cons t700 (.cons t317 (.cons t286 (.cons t285 (.cons t198 (.cons t686 (.cons t263 (.cons t261 (.cons t219 (.cons t217 (.cons t913 (.cons t844 (.cons t746 (.cons t386 (.cons t265 (.cons t526 (.cons t511 (.cons t603 (.cons t608 (.cons t14 (.cons t215 (.cons t246 (.cons t330 (.cons t344 (.cons t421 (.cons t443 (.cons t506 (.cons t764 (.cons t791 (.cons t124 (.cons t740 (.cons t455 (.cons t500 (.cons t914 (.cons t677 (.cons t490 (.cons t62 (.cons t335 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t916 : Satisfied c 0x26040082200908000000000000080000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t831 (.cons t804 (.cons t810 (.cons t911 (.cons t798 (.cons t803 (.cons t811 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t791 (.cons t506 (.cons t246 (.cons t700 (.cons t317 (.cons t286 (.cons t285 (.cons t844 (.cons t335 (.cons t677 (.cons t705 (.cons t280 (.cons t490 (.cons t52 (.cons t752 (.cons t348 (.cons t104 (.cons t62 (.cons t255 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t917 : Satisfied c 0x40000088008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t911 (.cons t808 (.cons t813 (.cons t802 (.cons t809 (.cons t811 (.cons t798 (.cons t801 (.cons t806 (.cons t804 (.cons t803 (.cons t913 (.cons t844 (.cons t201 (.cons t219 (.cons t261 (.cons t263 (.cons t287 (.cons t775 (.cons t112 (.cons t198 (.cons t285 (.cons t286 (.cons t314 (.cons t317 (.cons t915 (.cons t116 (.cons t266 (.cons t330 (.cons t421 (.cons t506 (.cons t521 (.cons t916 (.cons t115 (.cons t752 (.cons t118 (.cons t570 (.cons t621 (.cons t476 (.cons t583 (.cons t736 (.cons t498 (.cons t509 (.cons t695 (.cons t696 (.cons t75 (.cons t127 (.cons t762 .nil))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t918 : Satisfied c 0x84800080008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t804 (.cons t198 (.cons t285 (.cons t314 (.cons t114 .nil)))))))) (by decide +kernel)
  have t919 : Satisfied c 0x800088008088000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t806 (.cons t798 (.cons t801 (.cons t831 (.cons t805 (.cons t804 (.cons t911 (.cons t808 (.cons t810 (.cons t811 (.cons t802 (.cons t844 (.cons t917 (.cons t918 (.cons t111 (.cons t349 (.cons t335 (.cons t334 (.cons t913 (.cons t100 (.cons t194 (.cons t216 (.cons t415 (.cons t427 (.cons t727 (.cons t262 (.cons t117 (.cons t110 (.cons t609 (.cons t748 (.cons t489 (.cons t470 (.cons t397 (.cons t244 (.cons t228 (.cons t250 (.cons t54 (.cons t11 (.cons t464 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t920 : Satisfied c 0x800088008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t831 (.cons t802 (.cons t804 (.cons t801 (.cons t803 (.cons t917 (.cons t844 (.cons t918 (.cons t111 (.cons t334 (.cons t349 (.cons t919 (.cons t297 (.cons t501 (.cons t507 (.cons t531 (.cons t792 (.cons t117 (.cons t432 (.cons t612 (.cons t621 (.cons t267 (.cons t242 (.cons t120 (.cons t186 (.cons t145 (.cons t71 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t921 : Satisfied c 0xa400008100048000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t801 (.cons t803 (.cons t831 (.cons t804 (.cons t810 (.cons t802 (.cons t798 (.cons t396 (.cons t173 (.cons t787 (.cons t895 (.cons t704 (.cons t681 (.cons t333 (.cons t316 (.cons t844 (.cons t279 (.cons t514 (.cons t531 (.cons t622 (.cons t763 (.cons t300 (.cons t321 (.cons t482 (.cons t586 (.cons t587 (.cons t121 (.cons t551 (.cons t579 (.cons t588 (.cons t387 (.cons t248 (.cons t171 (.cons t113 (.cons t222 (.cons t577 (.cons t457 (.cons t467 (.cons t123 (.cons t35 (.cons t620 (.cons t752 (.cons t276 (.cons t16 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t922 : Satisfied c 0x480004042000022008280802000000000200000000000000000000000 :=
    rup_sound (.cons t802 (.cons t798 (.cons t911 (.cons t808 (.cons t801 (.cons t671 (.cons t673 (.cons t794 (.cons t588 (.cons t579 (.cons t574 (.cons t362 (.cons t341 (.cons t790 (.cons t518 (.cons t515 (.cons t489 (.cons t370 (.cons t620 (.cons t752 (.cons t147 (.cons t243 (.cons t1 (.cons t31 (.cons t555 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t923 : Satisfied c 0x8400008008408800000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t798 (.cons t804 (.cons t803 (.cons t802 (.cons t809 (.cons t811 (.cons t813 (.cons t911 (.cons t808 (.cons t812 (.cons t801 (.cons t913 (.cons t184 (.cons t112 (.cons t921 (.cons t787 (.cons t460 (.cons t438 (.cons t434 (.cons t226 (.cons t895 (.cons t704 (.cons t681 (.cons t316 (.cons t165 (.cons t489 (.cons t575 (.cons t765 (.cons t301 (.cons t577 (.cons t457 (.cons t467 (.cons t117 (.cons t341 (.cons t579 (.cons t585 (.cons t642 (.cons t387 (.cons t222 (.cons t671 (.cons t922 (.cons t115 (.cons t562 (.cons t789 (.cons t191 (.cons t150 (.cons t560 (.cons t665 (.cons t29 (.cons t85 (.cons t452 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t924 : Satisfied c 0x8400008000808004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t831 (.cons t333 (.cons t844 (.cons t349 (.cons t248 (.cons t113 .nil))))))) (by decide +kernel)
  have t925 : Satisfied c 0x8000088008008800088000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t805 (.cons t803 (.cons t798 (.cons t802 (.cons t831 (.cons t801 (.cons t804 (.cons t920 (.cons t923 (.cons t924 (.cons t913 (.cons t184 (.cons t112 (.cons t921 (.cons t333 (.cons t917 (.cons t844 (.cons t117 (.cons t748 (.cons t470 (.cons t385 (.cons t113 (.cons t23 (.cons t423 (.cons t653 (.cons t589 (.cons t119 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t926 : Satisfied c 0x8000088008008800080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t804 (.cons t805 (.cons t802 (.cons t801 (.cons t803 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t798 (.cons t920 (.cons t923 (.cons t924 (.cons t913 (.cons t184 (.cons t112 (.cons t921 (.cons t173 (.cons t787 (.cons t460 (.cons t226 (.cons t895 (.cons t336 (.cons t333 (.cons t316 (.cons t165 (.cons t925 (.cons t391 (.cons t427 (.cons t281 (.cons t115 (.cons t8 (.cons t428 (.cons t742 (.cons t258 (.cons t863 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t927 : Satisfied c 0x8000088008008800000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t809 (.cons t805 (.cons t798 (.cons t803 (.cons t804 (.cons t801 (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t911 (.cons t920 (.cons t184 (.cons t112 (.cons t396 (.cons t173 (.cons t787 (.cons t460 (.cons t438 (.cons t434 (.cons t895 (.cons t336 (.cons t844 (.cons t923 (.cons t924 (.cons t926 (.cons t606 (.cons t744 (.cons t752 (.cons t306 (.cons t117 (.cons t427 (.cons t132 (.cons t146 (.cons t145 (.cons t27 (.cons t459 (.cons t465 (.cons t479 (.cons t305 (.cons t549 (.cons t17 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t928 : Satisfied c 0x8400008008808400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t831 (.cons t803 (.cons t804 (.cons t334 (.cons t524 (.cons t333 (.cons t844 (.cons t924 (.cons t113 (.cons t117 (.cons t224 .nil))))))))))))) (by decide +kernel)
  have t929 : Satisfied c 0x8000088008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t809 (.cons t802 (.cons t804 (.cons t801 (.cons t803 (.cons t808 (.cons t798 (.cons t920 (.cons t184 (.cons t913 (.cons t112 (.cons t434 (.cons t438 (.cons t787 (.cons t396 (.cons t921 (.cons t927 (.cons t524 (.cons t541 (.cons t554 (.cons t334 (.cons t235 (.cons t928 (.cons t575 (.cons t790 (.cons t187 (.cons t577 (.cons t457 (.cons t467 (.cons t94 (.cons t574 (.cons t642 (.cons t794 (.cons t545 (.cons t673 (.cons t671 (.cons t170 (.cons t123 (.cons t31 (.cons t440 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t930 : Satisfied c 0x20600080000020000400800008a888a8a000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t801 (.cons t803 (.cons t811 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t911 (.cons t700 (.cons t285 (.cons t341 (.cons t362 (.cons t259 (.cons t118 (.cons t116 (.cons t166 (.cons t608 (.cons t1 .nil)))))))))))))))))))) (by decide +kernel)
  have t931 : Satisfied c 0x88008408000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t811 (.cons t809 (.cons t802 (.cons t801 (.cons t798 (.cons t805 (.cons t803 (.cons t804 (.cons t929 (.cons t198 (.cons t920 (.cons t165 (.cons t155 (.cons t317 (.cons t115 (.cons t566 (.cons t752 (.cons t744 (.cons t620 (.cons t606 (.cons t370 (.cons t704 (.cons t681 (.cons t316 (.cons t184 (.cons t913 (.cons t844 (.cons t433 (.cons t485 (.cons t732 (.cons t765 (.cons t457 (.cons t467 (.cons t243 (.cons t930 (.cons t121 (.cons t124 (.cons t603 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t932 : Satisfied c 0x88008008008000200000000200000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t809 (.cons t911 (.cons t813 (.cons t803 (.cons t805 (.cons t801 (.cons t808 (.cons t811 (.cons t810 (.cons t931 (.cons t920 (.cons t929 (.cons t252 (.cons t317 (.cons t314 (.cons t286 (.cons t285 (.cons t681 (.cons t336 (.cons t333 (.cons t316 (.cons t184 (.cons t116 (.cons t121 (.cons t226 (.cons t565 (.cons t10 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t933 : Satisfied c 0x88008008000008100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t811 (.cons t801 (.cons t803 (.cons t809 (.cons t831 (.cons t804 (.cons t810 (.cons t802 (.cons t931 (.cons t929 (.cons t198 (.cons t920 (.cons t165 (.cons t155 (.cons t317 (.cons t115 (.cons t348 (.cons t566 (.cons t606 (.cons t370 (.cons t252 (.cons t314 (.cons t286 (.cons t285 (.cons t681 (.cons t336 (.cons t316 (.cons t184 (.cons t913 (.cons t844 (.cons t431 (.cons t437 (.cons t608 (.cons t14 (.cons t37 (.cons t464 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t934 : Satisfied c 0x88008008000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t929 (.cons t920 (.cons t316 (.cons t184 (.cons t116 (.cons t787 (.cons t259 (.cons t932 .nil))))))))))))))) (by decide +kernel)
  have t935 : Satisfied c 0x88008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t802 (.cons t806 (.cons t808 (.cons t811 (.cons t799 (.cons t809 (.cons t798 (.cons t801 (.cons t913 (.cons t844 (.cons t920 (.cons t165 (.cons t316 (.cons t336 (.cons t773 (.cons t929 (.cons t155 (.cons t198 (.cons t285 (.cons t286 (.cons t317 (.cons t700 (.cons t252 (.cons t115 (.cons t370 (.cons t392 (.cons t605 (.cons t558 (.cons t566 (.cons t348 (.cons t931 (.cons t934 (.cons t431 (.cons t452 (.cons t638 (.cons t649 (.cons t796 (.cons t437 (.cons t511 (.cons t177 (.cons t933 (.cons t86 (.cons t14 (.cons t570 (.cons t132 (.cons t678 (.cons t226 (.cons t434 (.cons t438 (.cons t82 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t936 : Satisfied c 0x8008008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t805 (.cons t804 (.cons t801 (.cons t831 (.cons t802 (.cons t809 (.cons t811 (.cons t844 (.cons t935 (.cons t181 (.cons t399 (.cons t400 (.cons t784 (.cons t183 (.cons t162 (.cons t117 (.cons t112 (.cons t512 (.cons t585 (.cons t225 (.cons t211 (.cons t250 (.cons t319 (.cons t113 (.cons t329 (.cons t419 (.cons t122 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t937 : Satisfied c 0x44000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t811 (.cons t802 (.cons t801 (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t401 (.cons t195 (.cons t151 (.cons t181 (.cons t399 (.cons t162 (.cons t101 (.cons t211 (.cons t270 (.cons t116 .nil))))))))))))))))))) (by decide +kernel)
  have t938 : Satisfied c 0x10000000200000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t211 (.cons t270 (.cons t116 .nil)))))))))) (by decide +kernel)
  have t939 : Satisfied c 0x8a800080222808000080a22008000000000020000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t806 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t801 (.cons t811 (.cons t844 (.cons t111 (.cons t705 (.cons t335 (.cons t938 (.cons t110 (.cons t200 (.cons t209 (.cons t53 (.cons t54 (.cons t646 (.cons t657 (.cons t607 (.cons t571 (.cons t863 (.cons t125 (.cons t734 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t940 : Satisfied c 0x2000004000008000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t804 (.cons t831 (.cons t803 (.cons t802 (.cons t911 (.cons t811 (.cons t810 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t801 (.cons t777 (.cons t199 (.cons t844 (.cons t182 (.cons t937 (.cons t111 (.cons t206 (.cons t705 (.cons t335 (.cons t786 (.cons t659 (.cons t426 (.cons t425 (.cons t401 (.cons t398 (.cons t195 (.cons t180 (.cons t939 (.cons t205 (.cons t434 (.cons t438 (.cons t460 (.cons t173 (.cons t517 (.cons t428 (.cons t20 (.cons t65 (.cons t502 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t941 : Satisfied c 0x8008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t844 (.cons t913 (.cons t936 (.cons t180 (.cons t401 (.cons t426 (.cons t777 (.cons t199 (.cons t182 (.cons t937 (.cons t111 (.cons t334 (.cons t349 (.cons t206 (.cons t940 (.cons t452 (.cons t636 (.cons t279 (.cons t437 (.cons t369 (.cons t88 (.cons t504 (.cons t262 (.cons t49 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t942 : Satisfied c 0x102000420022004000000000000000020000000200000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t377 (.cons t539 (.cons t308 (.cons t278 (.cons t283 (.cons t371 (.cons t62 .nil)))))))))))))) (by decide +kernel)
  have t943 : Satisfied c 0x20a000400000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t805 (.cons t284 (.cons t315 (.cons t99 (.cons t834 .nil)))))))))) (by decide +kernel)
  have t944 : Satisfied c 0xa000004000004000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t804 (.cons t831 (.cons t803 (.cons t802 (.cons t801 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t679 (.cons t195 (.cons t399 (.cons t284 (.cons t780 (.cons t315 (.cons t111 (.cons t377 (.cons t465 (.cons t386 (.cons t452 (.cons t527 (.cons t308 (.cons t278 (.cons t943 (.cons t283 (.cons t442 (.cons t942 (.cons t63 (.cons t221 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t945 : Satisfied c 0x4008000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t831 (.cons t798 (.cons t803 (.cons t804 (.cons t801 (.cons t911 (.cons t941 (.cons t399 (.cons t284 (.cons t780 (.cons t315 (.cons t918 (.cons t111 (.cons t550 (.cons t769 (.cons t713 (.cons t378 (.cons t377 (.cons t365 (.cons t715 (.cons t254 (.cons t279 (.cons t746 (.cons t638 (.cons t761 (.cons t737 (.cons t540 (.cons t532 (.cons t527 (.cons t308 (.cons t278 (.cons t725 (.cons t786 (.cons t582 (.cons t369 (.cons t679 (.cons t436 (.cons t944 (.cons t508 (.cons t366 (.cons t114 (.cons t463 (.cons t767 (.cons t120 (.cons t98 (.cons t718 (.cons t751 (.cons t708 (.cons t367 (.cons t2 (.cons t707 (.cons t309 (.cons t32 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t946 : Satisfied c 0x1000000008000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t803 (.cons t805 (.cons t804 (.cons t809 (.cons t945 (.cons t941 (.cons t315 (.cons t284 (.cons t399 (.cons t918 (.cons t176 (.cons t778 (.cons t112 .nil))))))))))))))) (by decide +kernel)
  have t947 : Satisfied c 0x8000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t831 (.cons t802 (.cons t801 (.cons t803 (.cons t804 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t798 (.cons t813 (.cons t941 (.cons t284 (.cons t315 (.cons t780 (.cons t618 (.cons t527 (.cons t308 (.cons t278 (.cons t452 (.cons t279 (.cons t386 (.cons t465 (.cons t399 (.cons t254 (.cons t716 (.cons t918 (.cons t111 (.cons t377 (.cons t713 (.cons t946 (.cons t943 (.cons t211 (.cons t250 (.cons t288 (.cons t283 (.cons t442 (.cons t114 (.cons t63 (.cons t759 (.cons t472 (.cons t672 (.cons t295 (.cons t530 (.cons t76 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t948 : Satisfied c 0x102000400008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t801 (.cons t941 (.cons t442 (.cons t269 (.cons t253 (.cons t250 (.cons t228 (.cons t209 (.cons t947 (.cons t527 (.cons t308 (.cons t278 (.cons t377 (.cons t283 (.cons t863 (.cons t692 (.cons t460 (.cons t530 (.cons t942 (.cons t21 (.cons t630 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t949 : Satisfied c 0x10a000000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t831 (.cons t798 (.cons t811 (.cons t802 (.cons t803 (.cons t804 (.cons t801 (.cons t806 (.cons t805 (.cons t813 (.cons t941 (.cons t284 (.cons t315 (.cons t780 (.cons t540 (.cons t308 (.cons t209 (.cons t269 (.cons t446 (.cons t948 (.cons t111 (.cons t181 (.cons t400 (.cons t721 (.cons t784 (.cons t245 (.cons t118 (.cons t528 (.cons t531 (.cons t792 (.cons t546 (.cons t430 (.cons t420 (.cons t124 (.cons t741 (.cons t731 (.cons t38 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t950 : Satisfied c 0x10000000000000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t208 (.cons t938 .nil))) (by decide +kernel)
  have t951 : Satisfied c 0xa000000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t805 (.cons t947 (.cons t950 (.cons t941 (.cons t284 (.cons t315 (.cons t780 (.cons t949 (.cons t89 .nil)))))))))))))) (by decide +kernel)
  have t952 : Satisfied c 0x1000000000000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t802 (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t176 (.cons t323 (.cons t778 (.cons t116 .nil))))))))))) (by decide +kernel)
  have t953 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t941 (.cons t315 (.cons t284 (.cons t947 (.cons t952 (.cons t951 (.cons t183 (.cons t918 .nil)))))))))) (by decide +kernel)
  have t954 : Satisfied c 0x10000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t801 (.cons t469 .nil))) (by decide +kernel)
  have t955 : Satisfied c 0x40000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t801 (.cons t471 .nil))) (by decide +kernel)
  have t956 : Satisfied c 0x1000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t802 (.cons t486 .nil))) (by decide +kernel)
  have t957 : Satisfied c 0x400000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t802 (.cons t488 .nil))) (by decide +kernel)
  have t958 : Satisfied c 0x400000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t637 .nil))) (by decide +kernel)
  have t959 : Satisfied c 0x400000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t730 .nil))) (by decide +kernel)
  have t960 : Satisfied c 0x40000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t766 .nil))) (by decide +kernel)
  have t961 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t779 .nil)) (by decide +kernel)
  have t962 : Satisfied c 0x4000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t788 .nil)) (by decide +kernel)
  have t963 : Satisfied c 0x6000000200100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t801 (.cons t803 (.cons t959 (.cons t811 (.cons t298 (.cons t285 (.cons t159 (.cons t506 (.cons t844 (.cons t118 .nil))))))))))) (by decide +kernel)
  have t964 : Satisfied c 0x226000000200008000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t811 (.cons t959 (.cons t953 (.cons t803 (.cons t813 (.cons t808 (.cons t809 (.cons t831 (.cons t805 (.cons t804 (.cons t810 (.cons t962 (.cons t911 (.cons t801 (.cons t963 (.cons t116 (.cons t298 (.cons t285 (.cons t844 (.cons t118 (.cons t144 (.cons t608 (.cons t437 (.cons t386 (.cons t697 (.cons t639 (.cons t452 (.cons t431 (.cons t700 (.cons t314 (.cons t286 (.cons t183 (.cons t606 (.cons t558 (.cons t566 (.cons t214 (.cons t37 (.cons t48 (.cons t444 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t965 : Satisfied c 0x226000000200008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t959 (.cons t801 (.cons t813 (.cons t803 (.cons t809 (.cons t811 (.cons t953 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t963 (.cons t116 (.cons t298 (.cons t285 (.cons t844 (.cons t118 (.cons t144 (.cons t437 (.cons t412 (.cons t317 (.cons t286 (.cons t198 (.cons t183 (.cons t964 (.cons t115 (.cons t271 (.cons t458 (.cons t466 (.cons t54 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t966 : Satisfied c 0x206000000200008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t911 (.cons t809 (.cons t805 (.cons t803 (.cons t959 (.cons t798 (.cons t802 (.cons t953 (.cons t808 (.cons t811 (.cons t813 (.cons t801 (.cons t831 (.cons t804 (.cons t962 (.cons t810 (.cons t963 (.cons t116 (.cons t608 (.cons t265 (.cons t386 (.cons t639 (.cons t431 (.cons t416 (.cons t298 (.cons t314 (.cons t285 (.cons t844 (.cons t118 (.cons t742 (.cons t296 (.cons t144 (.cons t168 (.cons t965 (.cons t402 (.cons t310 (.cons t374 (.cons t5 (.cons t606 (.cons t566 (.cons t37 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t967 : Satisfied c 0x206000000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t802 (.cons t801 (.cons t803 (.cons t959 (.cons t811 (.cons t953 (.cons t831 (.cons t961 (.cons t804 (.cons t810 (.cons t962 (.cons t298 (.cons t314 (.cons t285 (.cons t963 (.cons t116 (.cons t639 (.cons t386 (.cons t608 (.cons t966 (.cons t278 (.cons t308 (.cons t532 (.cons t118 (.cons t207 (.cons t503 (.cons t39 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t968 : Satisfied c 0x2000020022002000000020002000200020002000200000002000000000000000000 :=
    rup_sound (.cons t802 (.cons t813 (.cons t808 (.cons t809 (.cons t805 (.cons t806 (.cons t58 (.cons t61 (.cons t627 .nil))))))))) (by decide +kernel)
  have t969 : Satisfied c 0x6000000100000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t953 (.cons t803 (.cons t805 (.cons t962 (.cons t801 (.cons t802 (.cons t416 (.cons t412 (.cons t777 (.cons t685 (.cons t317 (.cons t286 (.cons t226 (.cons t460 (.cons t464 (.cons t787 (.cons t173 (.cons t160 (.cons t121 (.cons t452 (.cons t649 (.cons t687 (.cons t968 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t970 : Satisfied c 0x6000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t953 (.cons t805 (.cons t962 (.cons t803 (.cons t959 (.cons t801 (.cons t809 (.cons t811 (.cons t416 (.cons t412 (.cons t298 (.cons t777 (.cons t700 (.cons t317 (.cons t285 (.cons t969 (.cons t963 (.cons t967 (.cons t211 (.cons t380 (.cons t332 (.cons t844 (.cons t121 (.cons t118 (.cons t698 (.cons t711 (.cons t617 (.cons t122 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t971 : Satisfied c 0x4000000000008000000000000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t802 (.cons t801 (.cons t956 (.cons t959 (.cons t955 (.cons t806 (.cons t808 (.cons t811 (.cons t957 (.cons t799 (.cons t798 (.cons t831 (.cons t805 (.cons t810 (.cons t962 (.cons t911 (.cons t807 (.cons t724 (.cons t711 (.cons t698 (.cons t640 (.cons t970 (.cons t952 (.cons t290 (.cons t508 (.cons t309 (.cons t611 (.cons t603 (.cons t511 (.cons t796 (.cons t697 (.cons t649 (.cons t639 (.cons t638 (.cons t497 (.cons t452 (.cons t431 (.cons t328 (.cons t138 (.cons t282 (.cons t778 (.cons t416 (.cons t777 (.cons t700 (.cons t685 (.cons t286 (.cons t198 (.cons t183 (.cons t836 (.cons t392 (.cons t441 (.cons t573 (.cons t605 (.cons t558 (.cons t566 (.cons t15 (.cons t33 (.cons t86 (.cons t757 (.cons t604 (.cons t291 (.cons t289 (.cons t46 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t972 : Satisfied c 0x4000000000000000000000000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t798 (.cons t802 (.cons t804 (.cons t957 (.cons t954 (.cons t959 (.cons t953 (.cons t806 (.cons t811 (.cons t810 (.cons t955 (.cons t961 (.cons t970 (.cons t952 (.cons t309 (.cons t386 (.cons t429 (.cons t422 (.cons t282 (.cons t299 (.cons t192 (.cons t164 (.cons t416 (.cons t700 (.cons t314 (.cons t286 (.cons t285 (.cons t198 (.cons t971 (.cons t278 (.cons t532 (.cons t539 (.cons t737 (.cons t284 (.cons t254 (.cons t491 (.cons t119 (.cons t26 (.cons t720 (.cons t337 (.cons t128 (.cons t494 (.cons t66 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t973 : Satisfied c 0x4000000000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t804 (.cons t811 (.cons t954 (.cons t959 (.cons t798 (.cons t801 (.cons t953 (.cons t831 (.cons t957 (.cons t955 (.cons t961 (.cons t970 (.cons t952 (.cons t309 (.cons t386 (.cons t429 (.cons t282 (.cons t299 (.cons t164 (.cons t416 (.cons t700 (.cons t314 (.cons t286 (.cons t285 (.cons t198 (.cons t183 (.cons t278 (.cons t532 (.cons t737 (.cons t284 (.cons t254 (.cons t491 (.cons t119 (.cons t26 (.cons t758 (.cons t561 (.cons t606 (.cons t503 (.cons t45 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t974 : Satisfied c 0x4000000000000000000800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t799 (.cons t802 (.cons t801 (.cons t806 (.cons t957 (.cons t811 (.cons t954 (.cons t959 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t911 (.cons t953 (.cons t810 (.cons t962 (.cons t183 (.cons t198 (.cons t970 (.cons t138 (.cons t973 (.cons t836 (.cons t566 (.cons t952 (.cons t511 (.cons t639 (.cons t638 (.cons t796 (.cons t649 (.cons t795 (.cons t392 (.cons t777 (.cons t558 (.cons t86 (.cons t701 (.cons t760 (.cons t606 (.cons t573 (.cons t309 (.cons t611 (.cons t608 (.cons t386 (.cons t452 (.cons t431 (.cons t429 (.cons t282 (.cons t323 (.cons t299 (.cons t192 (.cons t298 (.cons t700 (.cons t314 (.cons t286 (.cons t26 (.cons t49 (.cons t390 (.cons t294 (.cons t34 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t975 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t806 (.cons t808 (.cons t957 (.cons t799 (.cons t953 (.cons t802 (.cons t809 (.cons t954 (.cons t811 (.cons t813 (.cons t911 (.cons t183 (.cons t198 (.cons t286 (.cons t685 (.cons t777 (.cons t970 (.cons t192 (.cons t323 (.cons t952 (.cons t422 (.cons t138 (.cons t452 (.cons t638 (.cons t639 (.cons t649 (.cons t796 (.cons t511 (.cons t508 (.cons t972 (.cons t973 (.cons t836 (.cons t392 (.cons t795 (.cons t558 (.cons t566 (.cons t86 (.cons t701 (.cons t974 (.cons t417 (.cons t131 (.cons t29 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t976 : Satisfied c 0x8000000400080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t975 (.cons t953 (.cons t801 (.cons t802 (.cons t831 (.cons t804 (.cons t962 (.cons t961 (.cons t960 (.cons t844 (.cons t748 (.cons t444 (.cons t426 (.cons t223 (.cons t322 (.cons t466 (.cons t113 (.cons t111 (.cons t790 (.cons t148 (.cons t536 (.cons t537 (.cons t292 (.cons t203 (.cons t379 (.cons t400 (.cons t72 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t977 : Satisfied c 0x40000400000000800080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t953 (.cons t798 (.cons t804 (.cons t595 (.cons t148 (.cons t261 (.cons t765 (.cons t172 (.cons t721 (.cons t225 (.cons t536 (.cons t95 .nil))))))))))))) (by decide +kernel)
  have t978 : Satisfied c 0x2000820020402800028000000080000400000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t803 (.cons t959 (.cons t811 (.cons t802 (.cons t953 (.cons t975 (.cons t954 (.cons t955 (.cons t962 (.cons t812 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t801 (.cons t148 (.cons t133 (.cons t765 (.cons t732 (.cons t485 (.cons t633 (.cons t547 (.cons t327 (.cons t577 (.cons t118 (.cons t474 (.cons t496 (.cons t662 (.cons t413 (.cons t706 (.cons t83 (.cons t61 (.cons t452 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t979 : Satisfied c 0x800020400000020800080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t975 (.cons t802 (.cons t953 (.cons t801 (.cons t831 (.cons t804 (.cons t962 (.cons t961 (.cons t960 (.cons t489 (.cons t790 (.cons t261 (.cons t148 (.cons t149 (.cons t977 (.cons t111 (.cons t164 (.cons t196 (.cons t335 (.cons t206 (.cons t458 (.cons t267 (.cons t247 (.cons t478 (.cons t334 (.cons t72 (.cons t978 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t980 : Satisfied c 0x40000020888000008800010080020000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t953 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t962 (.cons t803 (.cons t959 (.cons t811 (.cons t801 (.cons t164 (.cons t162 (.cons t844 (.cons t688 (.cons t434 (.cons t394 (.cons t49 (.cons t118 (.cons t413 .nil)))))))))))))))))))))) (by decide +kernel)
  have t981 : Satisfied c 0x40000020088800820000080080820400000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t957 (.cons t954 (.cons t802 (.cons t808 (.cons t810 (.cons t813 (.cons t959 (.cons t811 (.cons t803 (.cons t805 (.cons t962 (.cons t801 (.cons t547 (.cons t634 (.cons t758 (.cons t729 (.cons t844 (.cons t976 (.cons t979 (.cons t164 (.cons t196 (.cons t335 (.cons t349 (.cons t705 (.cons t513 (.cons t980 (.cons t26 (.cons t451 (.cons t480 (.cons t464 (.cons t490 (.cons t7 (.cons t118 (.cons t240 (.cons t144 (.cons t96 (.cons t398 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t982 : Satisfied c 0x80000000888800800800000000000400000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t953 (.cons t975 (.cons t801 (.cons t831 (.cons t957 (.cons t955 (.cons t961 (.cons t561 (.cons t547 (.cons t634 (.cons t758 (.cons t844 (.cons t91 (.cons t401 (.cons t199 (.cons t937 (.cons t45 .nil))))))))))))))))))) (by decide +kernel)
  have t983 : Satisfied c 0x20088800820000080000820400000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t844 (.cons t976 (.cons t979 (.cons t982 (.cons t458 (.cons t981 .nil))))))) (by decide +kernel)
  have t984 : Satisfied c 0x800000080000408000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t801 (.cons t953 (.cons t959 (.cons t811 (.cons t803 (.cons t831 (.cons t975 (.cons t961 (.cons t804 (.cons t802 (.cons t742 (.cons t379 (.cons t429 (.cons t247 (.cons t118 (.cons t111 (.cons t287 .nil)))))))))))))))))) (by decide +kernel)
  have t985 : Satisfied c 0x20088800020000080000020400000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t801 (.cons t953 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t844 (.cons t634 (.cons t984 (.cons t758 (.cons t976 (.cons t979 (.cons t982 (.cons t983 (.cons t335 (.cons t349 (.cons t513 (.cons t606 (.cons t304 (.cons t4 .nil)))))))))))))))))))))) (by decide +kernel)
  have t986 : Satisfied c 0x20088000020000080000020400000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t953 (.cons t803 (.cons t831 (.cons t975 (.cons t961 (.cons t804 (.cons t844 (.cons t985 (.cons t477 (.cons t334 (.cons t203 (.cons t111 .nil))))))))))))) (by decide +kernel)
  have t987 : Satisfied c 0x800000000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t953 (.cons t803 (.cons t831 (.cons t975 (.cons t961 (.cons t804 (.cons t334 (.cons t203 (.cons t388 (.cons t111 .nil))))))))))) (by decide +kernel)
  have t988 : Satisfied c 0x80080020088000020000080000020000000000000000000000000000000000000 :=
    rup_sound (.cons t961 (.cons t975 (.cons t831 (.cons t804 (.cons t810 (.cons t962 (.cons t802 (.cons t798 (.cons t953 (.cons t803 (.cons t958 (.cons t805 (.cons t809 (.cons t911 (.cons t808 (.cons t813 (.cons t801 (.cons t957 (.cons t811 (.cons t954 (.cons t959 (.cons t844 (.cons t976 (.cons t979 (.cons t987 (.cons t111 (.cons t199 (.cons t201 (.cons t217 (.cons t219 (.cons t263 (.cons t287 (.cons t686 (.cons t113 (.cons t509 (.cons t553 (.cons t578 (.cons t178 (.cons t984 (.cons t49 (.cons t624 (.cons t702 (.cons t727 (.cons t421 (.cons t529 (.cons t126 (.cons t123 (.cons t116 (.cons t602 (.cons t606 (.cons t592 (.cons t26 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t989 : Satisfied c 0x80000020088000020000080000020000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t804 (.cons t806 (.cons t831 (.cons t961 (.cons t975 (.cons t805 (.cons t803 (.cons t959 (.cons t802 (.cons t801 (.cons t809 (.cons t811 (.cons t986 (.cons t976 (.cons t844 (.cons t988 (.cons t172 (.cons t181 (.cons t325 (.cons t399 (.cons t400 (.cons t661 (.cons t721 (.cons t950 (.cons t952 (.cons t105 (.cons t89 (.cons t118 (.cons t512 (.cons t585 (.cons t250 (.cons t617 (.cons t122 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t990 : Satisfied c 0x40000000888000028001000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t801 (.cons t802 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t519 (.cons t506 (.cons t247 (.cons t349 (.cons t335 (.cons t844 (.cons t987 (.cons t578 (.cons t598 (.cons t6 .nil))))))))))))))))) (by decide +kernel)
  have t991 : Satisfied c 0x20088000028001080000020000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t953 (.cons t801 (.cons t831 (.cons t805 (.cons t804 (.cons t911 (.cons t808 (.cons t810 (.cons t962 (.cons t989 (.cons t251 (.cons t458 (.cons t349 (.cons t162 (.cons t986 (.cons t844 (.cons t976 (.cons t979 (.cons t413 (.cons t990 (.cons t119 (.cons t415 (.cons t262 (.cons t51 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t992 : Satisfied c 0x20088000028000080000020000000000000000000000000000000000000 :=
    rup_sound (.cons t959 (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t975 (.cons t961 (.cons t801 (.cons t953 (.cons t911 (.cons t808 (.cons t811 (.cons t810 (.cons t813 (.cons t989 (.cons t251 (.cons t458 (.cons t335 (.cons t164 (.cons t844 (.cons t976 (.cons t979 (.cons t980 (.cons t991 (.cons t118 (.cons t205 (.cons t438 (.cons t460 (.cons t464 (.cons t273 (.cons t160 (.cons t110 (.cons t250 (.cons t332 (.cons t20 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t993 : Satisfied c 0x20088000020000080000020000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t953 (.cons t801 (.cons t976 (.cons t989 (.cons t349 (.cons t251 (.cons t992 (.cons t293 (.cons t427 (.cons t858 .nil))))))))))) (by decide +kernel)
  have t994 : Satisfied c 0x40000000048000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t953 (.cons t962 (.cons t803 (.cons t831 (.cons t975 (.cons t961 (.cons t802 (.cons t801 (.cons t806 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t251 (.cons t705 (.cons t677 (.cons t349 (.cons t335 (.cons t196 (.cons t164 (.cons t279 (.cons t531 (.cons t950 (.cons t940 (.cons t121 (.cons t110 (.cons t246 (.cons t411 (.cons t502 (.cons t506 (.cons t791 (.cons t490 (.cons t228 (.cons t250 (.cons t62 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t995 : Satisfied c 0x40000020008000020000080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t806 (.cons t831 (.cons t961 (.cons t803 (.cons t805 (.cons t802 (.cons t801 (.cons t953 (.cons t811 (.cons t810 (.cons t813 (.cons t975 (.cons t954 (.cons t808 (.cons t955 (.cons t962 (.cons t994 (.cons t251 (.cons t466 (.cons t458 (.cons t247 (.cons t705 (.cons t349 (.cons t335 (.cons t164 (.cons t844 (.cons t987 (.cons t993 (.cons t979 (.cons t719 (.cons t502 (.cons t636 (.cons t950 (.cons t940 (.cons t110 (.cons t121 (.cons t209 (.cons t250 (.cons t269 (.cons t694 (.cons t419 (.cons t538 (.cons t542 (.cons t641 (.cons t405 (.cons t7 (.cons t84 (.cons t415 .nil))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t996 : Satisfied c 0x40000000008000010200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t798 (.cons t802 (.cons t803 (.cons t805 (.cons t962 (.cons t246 (.cons t750 (.cons t705 (.cons t349 (.cons t164 (.cons t940 (.cons t121 .nil)))))))))))) (by decide +kernel)
  have t997 : Satisfied c 0x40000020008000000000080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t801 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t962 (.cons t803 (.cons t959 (.cons t811 (.cons t953 (.cons t994 (.cons t251 (.cons t466 (.cons t458 (.cons t349 (.cons t164 (.cons t162 (.cons t844 (.cons t995 (.cons t257 (.cons t414 (.cons t428 (.cons t996 (.cons t452 (.cons t636 (.cons t332 (.cons t168 (.cons t49 (.cons t118 (.cons t833 (.cons t293 (.cons t858 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t998 : Satisfied c 0x40000010000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t802 (.cons t803 (.cons t806 (.cons t831 (.cons t975 (.cons t961 (.cons t805 (.cons t251 (.cons t164 (.cons t228 (.cons t303 (.cons t99 .nil))))))))))))) (by decide +kernel)
  have t999 : Satisfied c 0x20040000000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t959 (.cons t798 (.cons t806 (.cons t831 (.cons t961 (.cons t953 (.cons t803 (.cons t805 (.cons t809 (.cons t808 (.cons t811 (.cons t810 (.cons t975 (.cons t957 (.cons t813 (.cons t962 (.cons t956 (.cons t800 (.cons t801 (.cons t998 (.cons t997 (.cons t749 (.cons t994 (.cons t844 (.cons t164 (.cons t423 (.cons t118 (.cons t156 (.cons t519 (.cons t425 (.cons t506 (.cons t413 (.cons t674 (.cons t474 (.cons t533 (.cons t251 (.cons t247 (.cons t772 (.cons t705 (.cons t349 (.cons t335 (.cons t196 (.cons t162 (.cons t110 (.cons t250 (.cons t332 (.cons t569 (.cons t557 (.cons t107 (.cons t996 (.cons t121 (.cons t668 (.cons t22 (.cons t601 (.cons t74 (.cons t475 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1000 : Satisfied c 0x40000000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t798 (.cons t803 (.cons t959 (.cons t811 (.cons t802 (.cons t801 (.cons t806 (.cons t805 (.cons t809 (.cons t813 (.cons t844 (.cons t164 (.cons t196 (.cons t335 (.cons t705 (.cons t994 (.cons t998 (.cons t997 (.cons t749 (.cons t423 (.cons t118 (.cons t496 (.cons t662 (.cons t670 (.cons t156 (.cons t999 (.cons t950 (.cons t626 (.cons t452 (.cons t144 (.cons t593 (.cons t56 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1001 : Satisfied c 0x10000000000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t831 (.cons t975 (.cons t961 (.cons t804 (.cons t802 (.cons t1000 (.cons t844 (.cons t219 (.cons t950 (.cons t111 (.cons t399 .nil)))))))))))) (by decide +kernel)
  have t1002 : Satisfied c 0x2000000020008000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t953 (.cons t975 (.cons t798 (.cons t806 (.cons t958 (.cons t955 (.cons t961 (.cons t803 (.cons t959 (.cons t811 (.cons t801 (.cons t802 (.cons t831 (.cons t805 (.cons t804 (.cons t956 (.cons t808 (.cons t810 (.cons t1001 (.cons t1000 (.cons t844 (.cons t651 (.cons t279 (.cons t386 (.cons t399 (.cons t437 (.cons t111 (.cons t199 (.cons t217 (.cons t261 (.cons t287 (.cons t322 (.cons t592 (.cons t113 (.cons t329 (.cons t410 (.cons t509 (.cons t758 (.cons t68 (.cons t118 (.cons t606 (.cons t656 (.cons t674 (.cons t144 (.cons t50 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1003 : Satisfied c 0x42000000020008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t802 (.cons t953 (.cons t809 (.cons t813 (.cons t975 (.cons t801 (.cons t831 (.cons t805 (.cons t804 (.cons t808 (.cons t810 (.cons t911 (.cons t962 (.cons t1002 (.cons t940 (.cons t1001 (.cons t1000 (.cons t844 (.cons t201 (.cons t217 (.cons t261 (.cons t263 (.cons t287 (.cons t325 (.cons t322 (.cons t116 (.cons t113 (.cons t502 (.cons t421 (.cons t553 (.cons t49 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1004 : Satisfied c 0x2000000020008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t804 (.cons t806 (.cons t961 (.cons t953 (.cons t802 (.cons t801 (.cons t809 (.cons t831 (.cons t957 (.cons t955 (.cons t975 (.cons t803 (.cons t959 (.cons t811 (.cons t1001 (.cons t1000 (.cons t844 (.cons t1002 (.cons t940 (.cons t1003 (.cons t111 (.cons t110 (.cons t172 (.cons t181 (.cons t379 (.cons t400 (.cons t250 (.cons t319 (.cons t93 (.cons t493 (.cons t234 (.cons t87 (.cons t118 (.cons t345 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1005 : Satisfied c 0x20008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t801 (.cons t803 (.cons t804 (.cons t831 (.cons t975 (.cons t953 (.cons t802 (.cons t806 (.cons t811 (.cons t810 (.cons t961 (.cons t955 (.cons t1000 (.cons t844 (.cons t1004 (.cons t192 (.cons t952 (.cons t282 (.cons t422 (.cons t912 (.cons t279 (.cons t386 (.cons t399 (.cons t309 (.cons t111 (.cons t217 (.cons t383 (.cons t322 (.cons t592 (.cons t113 (.cons t993 (.cons t410 (.cons t650 (.cons t699 (.cons t728 (.cons t67 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1006 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t806 (.cons t961 (.cons t831 (.cons t975 (.cons t805 (.cons t809 (.cons t808 (.cons t813 (.cons t911 (.cons t803 (.cons t959 (.cons t811 (.cons t798 (.cons t801 (.cons t802 (.cons t953 (.cons t960 (.cons t955 (.cons t956 (.cons t844 (.cons t1000 (.cons t1001 (.cons t1005 (.cons t459 (.cons t465 (.cons t479 (.cons t180 (.cons t228 (.cons t134 (.cons t576 (.cons t952 (.cons t89 (.cons t261 (.cons t287 (.cons t383 (.cons t311 (.cons t113 (.cons t102 (.cons t118 (.cons t329 (.cons t410 (.cons t553 (.cons t600 (.cons t643 (.cons t650 (.cons t266 (.cons t521 (.cons t596 (.cons t421 (.cons t613 (.cons t24 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1007 : Satisfied c 0x1000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t801 (.cons t308 .nil))) (by decide +kernel)
  have t1008 : Satisfied c 0x10000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t801 (.cons t527 .nil))) (by decide +kernel)
  have t1009 : Satisfied c 0x40000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t801 (.cons t532 .nil))) (by decide +kernel)
  have t1010 : Satisfied c 0x10000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t798 (.cons t618 .nil))) (by decide +kernel)
  have t1011 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t798 (.cons t737 .nil))) (by decide +kernel)
  have t1012 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t780 .nil)) (by decide +kernel)
  have t1013 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t802 (.cons t284 .nil))) (by decide +kernel)
  have t1014 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t953 (.cons t189 .nil))) (by decide +kernel)
  have t1015 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t953 (.cons t380 .nil))) (by decide +kernel)
  have t1016 : Satisfied c 0x4000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t953 (.cons t628 .nil))) (by decide +kernel)
  have t1017 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1006 (.cons t953 (.cons t159 .nil))) (by decide +kernel)
  have t1018 : Satisfied c 0x200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t803 (.cons t806 (.cons t831 (.cons t961 (.cons t1015 (.cons t1012 (.cons t1013 (.cons t975 (.cons t805 (.cons t950 (.cons t952 (.cons t89 .nil)))))))))))) (by decide +kernel)
  have t1019 : Satisfied c 0x100000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t953 (.cons t697 .nil))) (by decide +kernel)
  have t1020 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t801 (.cons t279 .nil))) (by decide +kernel)
  have t1021 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t801 (.cons t386 .nil))) (by decide +kernel)
  have t1022 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t802 (.cons t399 .nil))) (by decide +kernel)
  have t1023 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t802 (.cons t437 .nil))) (by decide +kernel)
  have t1024 : Satisfied c 0x4000000000000000000000000000000000000000 :=
    rup_sound (.cons t1018 (.cons t1006 (.cons t254 .nil))) (by decide +kernel)
  have t1025 : Satisfied c 0x100000000000000000 :=
    rup_sound (.cons t1018 (.cons t1006 (.cons t716 .nil))) (by decide +kernel)
  have t1026 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1022 (.cons t804 (.cons t961 (.cons t1013 (.cons t1012 (.cons t975 (.cons t831 (.cons t803 (.cons t111 .nil))))))))) (by decide +kernel)
  have t1027 : Satisfied c 0x4000000000000000 :=
    rup_sound (.cons t1026 (.cons t798 (.cons t769 .nil))) (by decide +kernel)
  have t1028 : Satisfied c 0x4000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t783 .nil)) (by decide +kernel)
  have t1029 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t953 (.cons t318 .nil))) (by decide +kernel)
  have t1030 : Satisfied c 0x400000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t953 (.cons t503 .nil))) (by decide +kernel)
  have t1031 : Satisfied c 0x40000000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t1006 (.cons t550 .nil))) (by decide +kernel)
  have t1032 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t1006 (.cons t204 .nil))) (by decide +kernel)
  have t1033 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1026 (.cons t1015 (.cons t975 (.cons t1006 (.cons t943 .nil))))) (by decide +kernel)
  have t1034 : Satisfied c 0x1000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1033 (.cons t953 (.cons t422 .nil))) (by decide +kernel)
  have t1035 : Satisfied c 0x400000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1033 (.cons t953 (.cons t429 .nil))) (by decide +kernel)
  have t1036 : Satisfied c 0x400000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1033 (.cons t1006 (.cons t491 .nil))) (by decide +kernel)
  have t1037 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1033 (.cons t1018 (.cons t309 .nil))) (by decide +kernel)
  have t1038 : Satisfied c 0x80000000000000000000000000000 :=
    rup_sound (.cons t1035 (.cons t975 (.cons t1019 (.cons t1020 (.cons t1024 (.cons t962 (.cons t956 (.cons t1029 (.cons t813 (.cons t1007 (.cons t1017 (.cons t1010 (.cons t1021 (.cons t1022 (.cons t1008 (.cons t957 (.cons t78 .nil))))))))))))))))) (by decide +kernel)
  have t1039 : Satisfied c 0x80000000000000000000000 :=
    rup_sound (.cons t1035 (.cons t1010 (.cons t1020 (.cons t957 (.cons t1007 (.cons t1025 (.cons t956 (.cons t962 (.cons t813 (.cons t1024 (.cons t1008 (.cons t1017 (.cons t1021 (.cons t1022 (.cons t975 (.cons t1029 (.cons t76 .nil))))))))))))))))) (by decide +kernel)
  have t1040 : Satisfied c 0x80000000000000000000000000000000000000 :=
    rup_sound (.cons t1036 (.cons t1021 (.cons t961 (.cons t1008 (.cons t955 (.cons t1011 (.cons t958 (.cons t810 (.cons t811 (.cons t1020 (.cons t1030 (.cons t1012 (.cons t1034 (.cons t1037 (.cons t1023 (.cons t806 (.cons t68 .nil))))))))))))))))) (by decide +kernel)
  have t1041 : Satisfied c 0x4000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1038 (.cons t1026 (.cons t450 .nil))) (by decide +kernel)
  have t1042 : Satisfied c 0x400000000000000000000000000000000000 :=
    rup_sound (.cons t1038 (.cons t1033 (.cons t720 .nil))) (by decide +kernel)
  have t1043 : Satisfied c 0x400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1039 (.cons t1006 (.cons t672 .nil))) (by decide +kernel)
  have t1044 : Satisfied c 0x400000000000000000000 :=
    rup_sound (.cons t1040 (.cons t1006 (.cons t449 .nil))) (by decide +kernel)
  have t1045 : Satisfied c 0x0 :=
    rup_sound (.cons t1044 (.cons t1041 (.cons t961 (.cons t1042 (.cons t960 (.cons t1031 (.cons t1009 (.cons t1016 (.cons t1028 (.cons t1043 (.cons t1027 (.cons t1020 (.cons t1032 (.cons t1014 (.cons t804 (.cons t1035 (.cons t831 (.cons t69 .nil)))))))))))))))))) (by decide +kernel)
  exact empty_unsat t1045

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem edge276 {c : Nat → Bool} (hav : Avoid c) (hs : Symmetric c)
    (he : c 276 = true) (ht : ∀ j : Nat, 276 < j → j < 279 → c j = false)
    (h126 : c 126 = true) (h128 : c 128 = true) : False := by
  have input (code) (hc) := folded_sat hav hs (code := code) hc
  have t1 := input 1216 (by decide +kernel)
  have t2 := input 1220 (by decide +kernel)
  have t3 := input 1222 (by decide +kernel)
  have t4 := input 1226 (by decide +kernel)
  have t5 := input 1228 (by decide +kernel)
  have t6 := input 1234 (by decide +kernel)
  have t7 := input 1240 (by decide +kernel)
  have t8 := input 1242 (by decide +kernel)
  have t9 := input 2160 (by decide +kernel)
  have t10 := input 2196 (by decide +kernel)
  have t11 := input 2200 (by decide +kernel)
  have t12 := input 2216 (by decide +kernel)
  have t13 := input 2224 (by decide +kernel)
  have t14 := input 2228 (by decide +kernel)
  have t15 := input 2232 (by decide +kernel)
  have t16 := input 3202 (by decide +kernel)
  have t17 := input 3220 (by decide +kernel)
  have t18 := input 3226 (by decide +kernel)
  have t19 := input 4112 (by decide +kernel)
  have t20 := input 4146 (by decide +kernel)
  have t21 := input 4208 (by decide +kernel)
  have t22 := input 4210 (by decide +kernel)
  have t23 := input 4212 (by decide +kernel)
  have t24 := input 4216 (by decide +kernel)
  have t25 := input 4218 (by decide +kernel)
  have t26 := input 4226 (by decide +kernel)
  have t27 := input 5206 (by decide +kernel)
  have t28 := input 5244 (by decide +kernel)
  have t29 := input 5254 (by decide +kernel)
  have t30 := input 6164 (by decide +kernel)
  have t31 := input 6192 (by decide +kernel)
  have t32 := input 6212 (by decide +kernel)
  have t33 := input 7310 (by decide +kernel)
  have t34 := input 7316 (by decide +kernel)
  have t35 := input 7324 (by decide +kernel)
  have t36 := input 7330 (by decide +kernel)
  have t37 := input 8228 (by decide +kernel)
  have t38 := input 8248 (by decide +kernel)
  have t39 := input 8264 (by decide +kernel)
  have t40 := input 8276 (by decide +kernel)
  have t41 := input 8280 (by decide +kernel)
  have t42 := input 8292 (by decide +kernel)
  have t43 := input 8296 (by decide +kernel)
  have t44 := input 8312 (by decide +kernel)
  have t45 := input 8340 (by decide +kernel)
  have t46 := input 9218 (by decide +kernel)
  have t47 := input 9236 (by decide +kernel)
  have t48 := input 9248 (by decide +kernel)
  have t49 := input 9276 (by decide +kernel)
  have t50 := input 9316 (by decide +kernel)
  have t51 := input 9348 (by decide +kernel)
  have t52 := input 10266 (by decide +kernel)
  have t53 := input 10294 (by decide +kernel)
  have t54 := input 10314 (by decide +kernel)
  have t55 := input 11336 (by decide +kernel)
  have t56 := input 11352 (by decide +kernel)
  have t57 := input 11356 (by decide +kernel)
  have t58 := input 11358 (by decide +kernel)
  have t59 := input 12288 (by decide +kernel)
  have t60 := input 12316 (by decide +kernel)
  have t61 := input 14352 (by decide +kernel)
  have t62 := input 14372 (by decide +kernel)
  have t63 := input 15366 (by decide +kernel)
  have t64 := input 15370 (by decide +kernel)
  have t65 := input 15396 (by decide +kernel)
  have t66 := input 3284 (by decide +kernel)
  have t67 := input 7292 (by decide +kernel)
  have t68 := input 4290 (by decide +kernel)
  have t69 := input 6296 (by decide +kernel)
  have t70 := input 7306 (by decide +kernel)
  have t71 := input 1284 (by decide +kernel)
  have t72 := input 3296 (by decide +kernel)
  have t73 := input 4298 (by decide +kernel)
  have t74 := input 4302 (by decide +kernel)
  have t75 := input 6308 (by decide +kernel)
  have t76 := input 7320 (by decide +kernel)
  have t77 := input 1286 (by decide +kernel)
  have t78 := input 2294 (by decide +kernel)
  have t79 := input 3302 (by decide +kernel)
  have t80 := input 4306 (by decide +kernel)
  have t81 := input 4310 (by decide +kernel)
  have t82 := input 5318 (by decide +kernel)
  have t83 := input 6320 (by decide +kernel)
  have t84 := input 6326 (by decide +kernel)
  have t85 := input 7334 (by decide +kernel)
  have t86 := input 8334 (by decide +kernel)
  have t87 := input 8342 (by decide +kernel)
  have t88 := input 9350 (by decide +kernel)
  have t89 := input 10348 (by decide +kernel)
  have t90 := input 12374 (by decide +kernel)
  have t91 := input 14376 (by decide +kernel)
  have t92 := input 14390 (by decide +kernel)
  have t93 := input 15398 (by decide +kernel)
  have t94 := input 16406 (by decide +kernel)
  have t95 := input 1213 (by decide +kernel)
  have t96 := input 1219 (by decide +kernel)
  have t97 := input 1239 (by decide +kernel)
  have t98 := input 1257 (by decide +kernel)
  have t99 := input 1277 (by decide +kernel)
  have t100 := input 1289 (by decide +kernel)
  have t101 := input 1291 (by decide +kernel)
  have t102 := input 1295 (by decide +kernel)
  have t103 := input 2149 (by decide +kernel)
  have t104 := input 2209 (by decide +kernel)
  have t105 := input 2217 (by decide +kernel)
  have t106 := input 2225 (by decide +kernel)
  have t107 := input 2239 (by decide +kernel)
  have t108 := input 2243 (by decide +kernel)
  have t109 := input 2265 (by decide +kernel)
  have t110 := input 2273 (by decide +kernel)
  have t111 := input 2277 (by decide +kernel)
  have t112 := input 2297 (by decide +kernel)
  have t113 := input 2301 (by decide +kernel)
  have t114 := input 2307 (by decide +kernel)
  have t115 := input 3249 (by decide +kernel)
  have t116 := input 3291 (by decide +kernel)
  have t117 := input 3297 (by decide +kernel)
  have t118 := input 3313 (by decide +kernel)
  have t119 := input 3317 (by decide +kernel)
  have t120 := input 3319 (by decide +kernel)
  have t121 := input 3323 (by decide +kernel)
  have t122 := input 3325 (by decide +kernel)
  have t123 := input 3329 (by decide +kernel)
  have t124 := input 4205 (by decide +kernel)
  have t125 := input 4265 (by decide +kernel)
  have t126 := input 4269 (by decide +kernel)
  have t127 := input 4317 (by decide +kernel)
  have t128 := input 4319 (by decide +kernel)
  have t129 := input 4327 (by decide +kernel)
  have t130 := input 4331 (by decide +kernel)
  have t131 := input 4333 (by decide +kernel)
  have t132 := input 4347 (by decide +kernel)
  have t133 := input 4353 (by decide +kernel)
  have t134 := input 5353 (by decide +kernel)
  have t135 := input 5357 (by decide +kernel)
  have t136 := input 5363 (by decide +kernel)
  have t137 := input 5367 (by decide +kernel)
  have t138 := input 5373 (by decide +kernel)
  have t139 := input 6363 (by decide +kernel)
  have t140 := input 6371 (by decide +kernel)
  have t141 := input 6373 (by decide +kernel)
  have t142 := input 6377 (by decide +kernel)
  have t143 := input 6385 (by decide +kernel)
  have t144 := input 6389 (by decide +kernel)
  have t145 := input 6403 (by decide +kernel)
  have t146 := input 7331 (by decide +kernel)
  have t147 := input 7339 (by decide +kernel)
  have t148 := input 7357 (by decide +kernel)
  have t149 := input 7379 (by decide +kernel)
  have t150 := input 7383 (by decide +kernel)
  have t151 := input 7393 (by decide +kernel)
  have t152 := input 7397 (by decide +kernel)
  have t153 := input 7399 (by decide +kernel)
  have t154 := input 7407 (by decide +kernel)
  have t155 := input 7411 (by decide +kernel)
  have t156 := input 7425 (by decide +kernel)
  have t157 := input 8301 (by decide +kernel)
  have t158 := input 8375 (by decide +kernel)
  have t159 := input 8411 (by decide +kernel)
  have t160 := input 8413 (by decide +kernel)
  have t161 := input 8417 (by decide +kernel)
  have t162 := input 8429 (by decide +kernel)
  have t163 := input 8433 (by decide +kernel)
  have t164 := input 8435 (by decide +kernel)
  have t165 := input 8445 (by decide +kernel)
  have t166 := input 9451 (by decide +kernel)
  have t167 := input 9455 (by decide +kernel)
  have t168 := input 9469 (by decide +kernel)
  have t169 := input 9473 (by decide +kernel)
  have t170 := input 10389 (by decide +kernel)
  have t171 := input 10431 (by decide +kernel)
  have t172 := input 10447 (by decide +kernel)
  have t173 := input 10451 (by decide +kernel)
  have t174 := input 10457 (by decide +kernel)
  have t175 := input 10471 (by decide +kernel)
  have t176 := input 10473 (by decide +kernel)
  have t177 := input 11441 (by decide +kernel)
  have t178 := input 11489 (by decide +kernel)
  have t179 := input 11495 (by decide +kernel)
  have t180 := input 12483 (by decide +kernel)
  have t181 := input 12541 (by decide +kernel)
  have t182 := input 13485 (by decide +kernel)
  have t183 := input 13523 (by decide +kernel)
  have t184 := input 13529 (by decide +kernel)
  have t185 := input 14381 (by decide +kernel)
  have t186 := input 14429 (by decide +kernel)
  have t187 := input 14445 (by decide +kernel)
  have t188 := input 14497 (by decide +kernel)
  have t189 := input 14507 (by decide +kernel)
  have t190 := input 14519 (by decide +kernel)
  have t191 := input 14533 (by decide +kernel)
  have t192 := input 14555 (by decide +kernel)
  have t193 := input 14565 (by decide +kernel)
  have t194 := input 14567 (by decide +kernel)
  have t195 := input 14571 (by decide +kernel)
  have t196 := input 14581 (by decide +kernel)
  have t197 := input 15495 (by decide +kernel)
  have t198 := input 15525 (by decide +kernel)
  have t199 := input 15553 (by decide +kernel)
  have t200 := input 15563 (by decide +kernel)
  have t201 := input 15567 (by decide +kernel)
  have t202 := input 15583 (by decide +kernel)
  have t203 := input 15587 (by decide +kernel)
  have t204 := input 15601 (by decide +kernel)
  have t205 := input 15605 (by decide +kernel)
  have t206 := input 16389 (by decide +kernel)
  have t207 := input 16551 (by decide +kernel)
  have t208 := input 16573 (by decide +kernel)
  have t209 := input 16577 (by decide +kernel)
  have t210 := input 16603 (by decide +kernel)
  have t211 := input 16605 (by decide +kernel)
  have t212 := input 16609 (by decide +kernel)
  have t213 := input 16611 (by decide +kernel)
  have t214 := input 16619 (by decide +kernel)
  have t215 := input 16621 (by decide +kernel)
  have t216 := input 16627 (by decide +kernel)
  have t217 := input 17413 (by decide +kernel)
  have t218 := input 17509 (by decide +kernel)
  have t219 := input 17535 (by decide +kernel)
  have t220 := input 17543 (by decide +kernel)
  have t221 := input 17585 (by decide +kernel)
  have t222 := input 17593 (by decide +kernel)
  have t223 := input 17597 (by decide +kernel)
  have t224 := input 17599 (by decide +kernel)
  have t225 := input 17603 (by decide +kernel)
  have t226 := input 17605 (by decide +kernel)
  have t227 := input 17625 (by decide +kernel)
  have t228 := input 17627 (by decide +kernel)
  have t229 := input 17631 (by decide +kernel)
  have t230 := input 17641 (by decide +kernel)
  have t231 := input 17645 (by decide +kernel)
  have t232 := input 17647 (by decide +kernel)
  have t233 := input 18617 (by decide +kernel)
  have t234 := input 18627 (by decide +kernel)
  have t235 := input 18631 (by decide +kernel)
  have t236 := input 18649 (by decide +kernel)
  have t237 := input 18653 (by decide +kernel)
  have t238 := input 18655 (by decide +kernel)
  have t239 := input 18659 (by decide +kernel)
  have t240 := input 18661 (by decide +kernel)
  have t241 := input 18665 (by decide +kernel)
  have t242 := input 19617 (by decide +kernel)
  have t243 := input 19633 (by decide +kernel)
  have t244 := input 19637 (by decide +kernel)
  have t245 := input 19645 (by decide +kernel)
  have t246 := input 19649 (by decide +kernel)
  have t247 := input 19651 (by decide +kernel)
  have t248 := input 19655 (by decide +kernel)
  have t249 := input 19671 (by decide +kernel)
  have t250 := input 19675 (by decide +kernel)
  have t251 := input 19681 (by decide +kernel)
  have t252 := input 19685 (by decide +kernel)
  have t253 := input 19687 (by decide +kernel)
  have t254 := input 20657 (by decide +kernel)
  have t255 := input 20663 (by decide +kernel)
  have t256 := input 20665 (by decide +kernel)
  have t257 := input 20671 (by decide +kernel)
  have t258 := input 20675 (by decide +kernel)
  have t259 := input 20705 (by decide +kernel)
  have t260 := input 20711 (by decide +kernel)
  have t261 := input 21571 (by decide +kernel)
  have t262 := input 21651 (by decide +kernel)
  have t263 := input 21653 (by decide +kernel)
  have t264 := input 21673 (by decide +kernel)
  have t265 := input 21677 (by decide +kernel)
  have t266 := input 21687 (by decide +kernel)
  have t267 := input 21693 (by decide +kernel)
  have t268 := input 21707 (by decide +kernel)
  have t269 := input 21715 (by decide +kernel)
  have t270 := input 21719 (by decide +kernel)
  have t271 := input 21721 (by decide +kernel)
  have t272 := input 21725 (by decide +kernel)
  have t273 := input 21727 (by decide +kernel)
  have t274 := input 23703 (by decide +kernel)
  have t275 := input 23713 (by decide +kernel)
  have t276 := input 23717 (by decide +kernel)
  have t277 := input 23725 (by decide +kernel)
  have t278 := input 23731 (by decide +kernel)
  have t279 := input 23743 (by decide +kernel)
  have t280 := input 23745 (by decide +kernel)
  have t281 := input 23749 (by decide +kernel)
  have t282 := input 23751 (by decide +kernel)
  have t283 := input 23759 (by decide +kernel)
  have t284 := input 23771 (by decide +kernel)
  have t285 := input 23775 (by decide +kernel)
  have t286 := input 23779 (by decide +kernel)
  have t287 := input 23781 (by decide +kernel)
  have t288 := input 24647 (by decide +kernel)
  have t289 := input 24697 (by decide +kernel)
  have t290 := input 24739 (by decide +kernel)
  have t291 := input 24765 (by decide +kernel)
  have t292 := input 24781 (by decide +kernel)
  have t293 := input 24785 (by decide +kernel)
  have t294 := input 24801 (by decide +kernel)
  have t295 := input 25767 (by decide +kernel)
  have t296 := input 25785 (by decide +kernel)
  have t297 := input 25789 (by decide +kernel)
  have t298 := input 25793 (by decide +kernel)
  have t299 := input 25807 (by decide +kernel)
  have t300 := input 25815 (by decide +kernel)
  have t301 := input 27793 (by decide +kernel)
  have t302 := input 27797 (by decide +kernel)
  have t303 := input 27813 (by decide +kernel)
  have t304 := input 27815 (by decide +kernel)
  have t305 := input 27825 (by decide +kernel)
  have t306 := input 27829 (by decide +kernel)
  have t307 := input 27839 (by decide +kernel)
  have t308 := input 27841 (by decide +kernel)
  have t309 := input 27845 (by decide +kernel)
  have t310 := input 27847 (by decide +kernel)
  have t311 := input 27859 (by decide +kernel)
  have t312 := input 28741 (by decide +kernel)
  have t313 := input 28847 (by decide +kernel)
  have t314 := input 28861 (by decide +kernel)
  have t315 := input 28887 (by decide +kernel)
  have t316 := input 29797 (by decide +kernel)
  have t317 := input 29811 (by decide +kernel)
  have t318 := input 29833 (by decide +kernel)
  have t319 := input 29865 (by decide +kernel)
  have t320 := input 29867 (by decide +kernel)
  have t321 := input 29869 (by decide +kernel)
  have t322 := input 29873 (by decide +kernel)
  have t323 := input 29881 (by decide +kernel)
  have t324 := input 29885 (by decide +kernel)
  have t325 := input 29891 (by decide +kernel)
  have t326 := input 29895 (by decide +kernel)
  have t327 := input 29911 (by decide +kernel)
  have t328 := input 30853 (by decide +kernel)
  have t329 := input 30857 (by decide +kernel)
  have t330 := input 30863 (by decide +kernel)
  have t331 := input 30885 (by decide +kernel)
  have t332 := input 30891 (by decide +kernel)
  have t333 := input 30905 (by decide +kernel)
  have t334 := input 30927 (by decide +kernel)
  have t335 := input 31853 (by decide +kernel)
  have t336 := input 31871 (by decide +kernel)
  have t337 := input 31893 (by decide +kernel)
  have t338 := input 31907 (by decide +kernel)
  have t339 := input 31913 (by decide +kernel)
  have t340 := input 31919 (by decide +kernel)
  have t341 := input 31921 (by decide +kernel)
  have t342 := input 31925 (by decide +kernel)
  have t343 := input 31935 (by decide +kernel)
  have t344 := input 31939 (by decide +kernel)
  have t345 := input 31941 (by decide +kernel)
  have t346 := input 31947 (by decide +kernel)
  have t347 := input 31955 (by decide +kernel)
  have t348 := input 32893 (by decide +kernel)
  have t349 := input 32903 (by decide +kernel)
  have t350 := input 32941 (by decide +kernel)
  have t351 := input 32945 (by decide +kernel)
  have t352 := input 32957 (by decide +kernel)
  have t353 := input 32961 (by decide +kernel)
  have t354 := input 32979 (by decide +kernel)
  have t355 := input 33933 (by decide +kernel)
  have t356 := input 33951 (by decide +kernel)
  have t357 := input 33961 (by decide +kernel)
  have t358 := input 33983 (by decide +kernel)
  have t359 := input 33989 (by decide +kernel)
  have t360 := input 33991 (by decide +kernel)
  have t361 := input 34857 (by decide +kernel)
  have t362 := input 34875 (by decide +kernel)
  have t363 := input 34925 (by decide +kernel)
  have t364 := input 34931 (by decide +kernel)
  have t365 := input 34933 (by decide +kernel)
  have t366 := input 34937 (by decide +kernel)
  have t367 := input 34963 (by decide +kernel)
  have t368 := input 34965 (by decide +kernel)
  have t369 := input 34975 (by decide +kernel)
  have t370 := input 34981 (by decide +kernel)
  have t371 := input 34985 (by decide +kernel)
  have t372 := input 34999 (by decide +kernel)
  have t373 := input 35001 (by decide +kernel)
  have t374 := input 35005 (by decide +kernel)
  have t375 := input 35007 (by decide +kernel)
  have t376 := input 35011 (by decide +kernel)
  have t377 := input 35023 (by decide +kernel)
  have t378 := input 35959 (by decide +kernel)
  have t379 := input 35999 (by decide +kernel)
  have t380 := input 36001 (by decide +kernel)
  have t381 := input 36027 (by decide +kernel)
  have t382 := input 36973 (by decide +kernel)
  have t383 := input 36977 (by decide +kernel)
  have t384 := input 37025 (by decide +kernel)
  have t385 := input 37045 (by decide +kernel)
  have t386 := input 37049 (by decide +kernel)
  have t387 := input 37929 (by decide +kernel)
  have t388 := input 37997 (by decide +kernel)
  have t389 := input 37999 (by decide +kernel)
  have t390 := input 38031 (by decide +kernel)
  have t391 := input 38039 (by decide +kernel)
  have t392 := input 38045 (by decide +kernel)
  have t393 := input 38065 (by decide +kernel)
  have t394 := input 38067 (by decide +kernel)
  have t395 := input 38073 (by decide +kernel)
  have t396 := input 38079 (by decide +kernel)
  have t397 := input 38087 (by decide +kernel)
  have t398 := input 38917 (by decide +kernel)
  have t399 := input 38945 (by decide +kernel)
  have t400 := input 38995 (by decide +kernel)
  have t401 := input 39013 (by decide +kernel)
  have t402 := input 39017 (by decide +kernel)
  have t403 := input 39025 (by decide +kernel)
  have t404 := input 39033 (by decide +kernel)
  have t405 := input 39035 (by decide +kernel)
  have t406 := input 39061 (by decide +kernel)
  have t407 := input 39079 (by decide +kernel)
  have t408 := input 39089 (by decide +kernel)
  have t409 := input 39093 (by decide +kernel)
  have t410 := input 39101 (by decide +kernel)
  have t411 := input 39107 (by decide +kernel)
  have t412 := input 39111 (by decide +kernel)
  have t413 := input 40037 (by decide +kernel)
  have t414 := input 40047 (by decide +kernel)
  have t415 := input 40053 (by decide +kernel)
  have t416 := input 40085 (by decide +kernel)
  have t417 := input 40095 (by decide +kernel)
  have t418 := input 41029 (by decide +kernel)
  have t419 := input 41031 (by decide +kernel)
  have t420 := input 41057 (by decide +kernel)
  have t421 := input 41069 (by decide +kernel)
  have t422 := input 41075 (by decide +kernel)
  have t423 := input 41105 (by decide +kernel)
  have t424 := input 41133 (by decide +kernel)
  have t425 := input 41137 (by decide +kernel)
  have t426 := input 41143 (by decide +kernel)
  have t427 := input 41989 (by decide +kernel)
  have t428 := input 42051 (by decide +kernel)
  have t429 := input 42073 (by decide +kernel)
  have t430 := input 42083 (by decide +kernel)
  have t431 := input 42121 (by decide +kernel)
  have t432 := input 42159 (by decide +kernel)
  have t433 := input 42167 (by decide +kernel)
  have t434 := input 43093 (by decide +kernel)
  have t435 := input 43113 (by decide +kernel)
  have t436 := input 43141 (by decide +kernel)
  have t437 := input 43177 (by decide +kernel)
  have t438 := input 43181 (by decide +kernel)
  have t439 := input 43199 (by decide +kernel)
  have t440 := input 44131 (by decide +kernel)
  have t441 := input 44181 (by decide +kernel)
  have t442 := input 44199 (by decide +kernel)
  have t443 := input 44203 (by decide +kernel)
  have t444 := input 44219 (by decide +kernel)
  have t445 := input 45137 (by decide +kernel)
  have t446 := input 45153 (by decide +kernel)
  have t447 := input 45163 (by decide +kernel)
  have t448 := input 45165 (by decide +kernel)
  have t449 := input 45167 (by decide +kernel)
  have t450 := input 45205 (by decide +kernel)
  have t451 := input 45213 (by decide +kernel)
  have t452 := input 45221 (by decide +kernel)
  have t453 := input 45227 (by decide +kernel)
  have t454 := input 45239 (by decide +kernel)
  have t455 := input 45241 (by decide +kernel)
  have t456 := input 45243 (by decide +kernel)
  have t457 := input 46085 (by decide +kernel)
  have t458 := input 46157 (by decide +kernel)
  have t459 := input 46201 (by decide +kernel)
  have t460 := input 46205 (by decide +kernel)
  have t461 := input 46243 (by decide +kernel)
  have t462 := input 46247 (by decide +kernel)
  have t463 := input 46263 (by decide +kernel)
  have t464 := input 47109 (by decide +kernel)
  have t465 := input 47173 (by decide +kernel)
  have t466 := input 47177 (by decide +kernel)
  have t467 := input 47205 (by decide +kernel)
  have t468 := input 47241 (by decide +kernel)
  have t469 := input 47243 (by decide +kernel)
  have t470 := input 47247 (by decide +kernel)
  have t471 := input 47249 (by decide +kernel)
  have t472 := input 47275 (by decide +kernel)
  have t473 := input 47279 (by decide +kernel)
  have t474 := input 47281 (by decide +kernel)
  have t475 := input 48207 (by decide +kernel)
  have t476 := input 49245 (by decide +kernel)
  have t477 := input 49275 (by decide +kernel)
  have t478 := input 49299 (by decide +kernel)
  have t479 := input 49319 (by decide +kernel)
  have t480 := input 49329 (by decide +kernel)
  have t481 := input 50281 (by decide +kernel)
  have t482 := input 50285 (by decide +kernel)
  have t483 := input 50335 (by decide +kernel)
  have t484 := input 51251 (by decide +kernel)
  have t485 := input 51271 (by decide +kernel)
  have t486 := input 51289 (by decide +kernel)
  have t487 := input 51299 (by decide +kernel)
  have t488 := input 51325 (by decide +kernel)
  have t489 := input 51333 (by decide +kernel)
  have t490 := input 51343 (by decide +kernel)
  have t491 := input 51359 (by decide +kernel)
  have t492 := input 51369 (by decide +kernel)
  have t493 := input 51373 (by decide +kernel)
  have t494 := input 52311 (by decide +kernel)
  have t495 := input 52321 (by decide +kernel)
  have t496 := input 52325 (by decide +kernel)
  have t497 := input 52359 (by decide +kernel)
  have t498 := input 52389 (by decide +kernel)
  have t499 := input 52393 (by decide +kernel)
  have t500 := input 53313 (by decide +kernel)
  have t501 := input 53333 (by decide +kernel)
  have t502 := input 53409 (by decide +kernel)
  have t503 := input 53413 (by decide +kernel)
  have t504 := input 53417 (by decide +kernel)
  have t505 := input 54277 (by decide +kernel)
  have t506 := input 54313 (by decide +kernel)
  have t507 := input 54317 (by decide +kernel)
  have t508 := input 54361 (by decide +kernel)
  have t509 := input 54365 (by decide +kernel)
  have t510 := input 54381 (by decide +kernel)
  have t511 := input 54419 (by decide +kernel)
  have t512 := input 54423 (by decide +kernel)
  have t513 := input 55337 (by decide +kernel)
  have t514 := input 55351 (by decide +kernel)
  have t515 := input 55385 (by decide +kernel)
  have t516 := input 55405 (by decide +kernel)
  have t517 := input 55445 (by decide +kernel)
  have t518 := input 56359 (by decide +kernel)
  have t519 := input 57351 (by decide +kernel)
  have t520 := input 57453 (by decide +kernel)
  have t521 := input 57479 (by decide +kernel)
  have t522 := input 57489 (by decide +kernel)
  have t523 := input 58405 (by decide +kernel)
  have t524 := input 58507 (by decide +kernel)
  have t525 := input 58517 (by decide +kernel)
  have t526 := input 59397 (by decide +kernel)
  have t527 := input 59433 (by decide +kernel)
  have t528 := input 59445 (by decide +kernel)
  have t529 := input 59453 (by decide +kernel)
  have t530 := input 59461 (by decide +kernel)
  have t531 := input 59465 (by decide +kernel)
  have t532 := input 59487 (by decide +kernel)
  have t533 := input 59501 (by decide +kernel)
  have t534 := input 59507 (by decide +kernel)
  have t535 := input 59529 (by decide +kernel)
  have t536 := input 59533 (by decide +kernel)
  have t537 := input 59543 (by decide +kernel)
  have t538 := input 59549 (by decide +kernel)
  have t539 := input 60549 (by decide +kernel)
  have t540 := input 60551 (by decide +kernel)
  have t541 := input 61573 (by decide +kernel)
  have t542 := input 61577 (by decide +kernel)
  have t543 := input 62505 (by decide +kernel)
  have t544 := input 62519 (by decide +kernel)
  have t545 := input 62599 (by decide +kernel)
  have t546 := input 62601 (by decide +kernel)
  have t547 := input 63493 (by decide +kernel)
  have t548 := input 63513 (by decide +kernel)
  have t549 := input 63541 (by decide +kernel)
  have t550 := input 63579 (by decide +kernel)
  have t551 := input 63621 (by decide +kernel)
  have t552 := input 63629 (by decide +kernel)
  have t553 := input 63631 (by decide +kernel)
  have t554 := input 64517 (by decide +kernel)
  have t555 := input 64629 (by decide +kernel)
  have t556 := input 64639 (by decide +kernel)
  have t557 := input 65581 (by decide +kernel)
  have t558 := input 65661 (by decide +kernel)
  have t559 := input 66565 (by decide +kernel)
  have t560 := input 66601 (by decide +kernel)
  have t561 := input 66687 (by decide +kernel)
  have t562 := input 67589 (by decide +kernel)
  have t563 := input 67621 (by decide +kernel)
  have t564 := input 67625 (by decide +kernel)
  have t565 := input 67689 (by decide +kernel)
  have t566 := input 67709 (by decide +kernel)
  have t567 := input 68613 (by decide +kernel)
  have t568 := input 68663 (by decide +kernel)
  have t569 := input 68705 (by decide +kernel)
  have t570 := input 69665 (by decide +kernel)
  have t571 := input 69749 (by decide +kernel)
  have t572 := input 69753 (by decide +kernel)
  have t573 := input 69769 (by decide +kernel)
  have t574 := input 70749 (by decide +kernel)
  have t575 := input 70755 (by decide +kernel)
  have t576 := input 71685 (by decide +kernel)
  have t577 := input 71691 (by decide +kernel)
  have t578 := input 71807 (by decide +kernel)
  have t579 := input 73733 (by decide +kernel)
  have t580 := input 73779 (by decide +kernel)
  have t581 := input 73803 (by decide +kernel)
  have t582 := input 73837 (by decide +kernel)
  have t583 := input 75781 (by decide +kernel)
  have t584 := input 75823 (by decide +kernel)
  have t585 := input 75843 (by decide +kernel)
  have t586 := input 75881 (by decide +kernel)
  have t587 := input 76805 (by decide +kernel)
  have t588 := input 76869 (by decide +kernel)
  have t589 := input 76873 (by decide +kernel)
  have t590 := input 76907 (by decide +kernel)
  have t591 := input 76923 (by decide +kernel)
  have t592 := input 77847 (by decide +kernel)
  have t593 := input 77929 (by decide +kernel)
  have t594 := input 79969 (by decide +kernel)
  have t595 := input 80969 (by decide +kernel)
  have t596 := input 83013 (by decide +kernel)
  have t597 := input 83055 (by decide +kernel)
  have t598 := input 83973 (by decide +kernel)
  have t599 := input 84077 (by decide +kernel)
  have t600 := input 85033 (by decide +kernel)
  have t601 := input 88165 (by decide +kernel)
  have t602 := input 89113 (by decide +kernel)
  have t603 := input 89129 (by decide +kernel)
  have t604 := input 89171 (by decide +kernel)
  have t605 := input 90129 (by decide +kernel)
  have t606 := input 90209 (by decide +kernel)
  have t607 := input 91141 (by decide +kernel)
  have t608 := input 91217 (by decide +kernel)
  have t609 := input 92165 (by decide +kernel)
  have t610 := input 92233 (by decide +kernel)
  have t611 := input 93189 (by decide +kernel)
  have t612 := input 94213 (by decide +kernel)
  have t613 := input 94293 (by decide +kernel)
  have t614 := input 94297 (by decide +kernel)
  have t615 := input 95299 (by decide +kernel)
  have t616 := input 96261 (by decide +kernel)
  have t617 := input 98309 (by decide +kernel)
  have t618 := input 99333 (by decide +kernel)
  have t619 := input 100413 (by decide +kernel)
  have t620 := input 103429 (by decide +kernel)
  have t621 := input 107525 (by decide +kernel)
  have t622 := input 108585 (by decide +kernel)
  have t623 := input 113669 (by decide +kernel)
  have t624 := input 114693 (by decide +kernel)
  have t625 := input 115717 (by decide +kernel)
  have t626 := input 118789 (by decide +kernel)
  have t627 := input 118805 (by decide +kernel)
  have t628 := input 118809 (by decide +kernel)
  have t629 := input 123909 (by decide +kernel)
  have t630 := input 126981 (by decide +kernel)
  have t631 := input 129029 (by decide +kernel)
  have t632 := input 133125 (by decide +kernel)
  have t633 := input 134149 (by decide +kernel)
  have t634 := input 136197 (by decide +kernel)
  have t635 := input 137221 (by decide +kernel)
  have t636 := input 4363 (by decide +kernel)
  have t637 := input 12531 (by decide +kernel)
  have t638 := input 14573 (by decide +kernel)
  have t639 := input 16615 (by decide +kernel)
  have t640 := input 22741 (by decide +kernel)
  have t641 := input 26825 (by decide +kernel)
  have t642 := input 28867 (by decide +kernel)
  have t643 := input 32951 (by decide +kernel)
  have t644 := input 34993 (by decide +kernel)
  have t645 := input 37035 (by decide +kernel)
  have t646 := input 41119 (by decide +kernel)
  have t647 := input 47245 (by decide +kernel)
  have t648 := input 49287 (by decide +kernel)
  have t649 := input 55413 (by decide +kernel)
  have t650 := input 61539 (by decide +kernel)
  have t651 := input 63581 (by decide +kernel)
  have t652 := input 65623 (by decide +kernel)
  have t653 := input 69707 (by decide +kernel)
  have t654 := input 81959 (by decide +kernel)
  have t655 := input 86043 (by decide +kernel)
  have t656 := input 140293 (by decide +kernel)
  have t657 := unit_sat ((hs 276 (by decide)).trans he)
  have t658 := unit_sat ((hs 277 (by decide)).trans (ht 277 (by decide) (by decide)))
  have t659 := unit_sat ((hs 278 (by decide)).trans (ht 278 (by decide) (by decide)))
  have t660 := unit_sat h128
  have t661 := unit_sat h126
  have t662 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t656 .nil)) (by decide +kernel)
  have t663 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t99 .nil))) (by decide +kernel)
  have t664 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t113 .nil))) (by decide +kernel)
  have t665 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t181 .nil))) (by decide +kernel)
  have t666 : Satisfied c 0x400000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t554 .nil))) (by decide +kernel)
  have t667 : Satisfied c 0x100000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t583 .nil))) (by decide +kernel)
  have t668 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t631 .nil))) (by decide +kernel)
  have t669 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t640 .nil)) (by decide +kernel)
  have t670 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t112 .nil))) (by decide +kernel)
  have t671 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t292 .nil))) (by decide +kernel)
  have t672 : Satisfied c 0x10000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t293 .nil))) (by decide +kernel)
  have t673 : Satisfied c 0x100000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t657 (.cons t547 .nil))) (by decide +kernel)
  have t674 : Satisfied c 0x400000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t657 (.cons t587 .nil))) (by decide +kernel)
  have t675 : Satisfied c 0x100000000000000 :=
    rup_sound (.cons t661 (.cons t657 (.cons t630 .nil))) (by decide +kernel)
  have t676 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t641 .nil)) (by decide +kernel)
  have t677 : Satisfied c 0x500040000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t663 (.cons t138 (.cons t102 (.cons t202 (.cons t179 (.cons t167 (.cons t120 (.cons t270 (.cons t81 .nil)))))))))))) (by decide +kernel)
  have t678 : Satisfied c 0x500000008100000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t670 (.cons t672 (.cons t662 (.cons t664 (.cons t667 (.cons t443 (.cons t377 (.cons t677 (.cons t193 (.cons t165 (.cons t167 (.cons t248 (.cons t291 (.cons t294 (.cons t82 (.cons t88 (.cons t497 .nil))))))))))))))))))) (by decide +kernel)
  have t679 : Satisfied c 0x500000888000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t663 (.cons t662 (.cons t672 (.cons t667 (.cons t660 (.cons t661 (.cons t666 (.cons t670 (.cons t671 (.cons t674 (.cons t102 (.cons t138 (.cons t202 (.cons t167 (.cons t179 (.cons t81 (.cons t678 (.cons t327 (.cons t652 (.cons t621 (.cons t461 (.cons t443 (.cons t377 (.cons t367 (.cons t243 (.cons t567 (.cons t211 (.cons t636 (.cons t169 (.cons t244 (.cons t354 (.cons t442 (.cons t550 (.cons t650 (.cons t76 (.cons t415 (.cons t422 (.cons t447 (.cons t456 (.cons t463 (.cons t508 (.cons t584 (.cons t585 (.cons t655 (.cons t580 (.cons t581 (.cons t52 (.cons t362 (.cons t604 (.cons t556 (.cons t219 (.cons t20 (.cons t597 (.cons t405 (.cons t56 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t680 : Satisfied c 0x500000888000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t663 (.cons t661 (.cons t660 (.cons t665 (.cons t672 (.cons t671 (.cons t674 (.cons t670 (.cons t657 (.cons t102 (.cons t138 (.cons t202 (.cons t167 (.cons t179 (.cons t81 (.cons t327 (.cons t621 (.cons t377 (.cons t265 (.cons t677 (.cons t211 (.cons t193 (.cons t176 (.cons t165 (.cons t163 (.cons t636 (.cons t205 (.cons t678 (.cons t679 (.cons t82 (.cons t158 (.cons t439 (.cons t444 (.cons t84 (.cons t318 (.cons t512 (.cons t258 (.cons t51 (.cons t8 (.cons t598 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t681 : Satisfied c 0x500000880000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t670 (.cons t660 (.cons t661 (.cons t663 (.cons t662 (.cons t672 (.cons t667 (.cons t102 (.cons t138 (.cons t202 (.cons t167 (.cons t179 (.cons t81 (.cons t460 (.cons t377 (.cons t677 (.cons t567 (.cons t193 (.cons t165 (.cons t169 (.cons t680 (.cons t326 (.cons t342 (.cons t343 (.cons t490 (.cons t82 (.cons t432 (.cons t442 (.cons t180 (.cons t86 (.cons t67 (.cons t417 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t682 : Satisfied c 0x500000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t670 (.cons t672 (.cons t677 (.cons t193 (.cons t165 (.cons t167 (.cons t210 (.cons t310 (.cons t82 .nil)))))))))))) (by decide +kernel)
  have t683 : Satisfied c 0x500000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t670 (.cons t672 (.cons t660 (.cons t662 (.cons t663 (.cons t636 (.cons t179 (.cons t167 (.cons t165 (.cons t193 (.cons t677 (.cons t682 (.cons t681 (.cons t192 (.cons t325 (.cons t643 (.cons t82 (.cons t326 (.cons t412 (.cons t84 .nil))))))))))))))))))))) (by decide +kernel)
  have t684 : Satisfied c 0x400000040000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t664 (.cons t663 (.cons t660 (.cons t661 (.cons t662 (.cons t670 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t683 (.cons t636 (.cons t205 (.cons t202 (.cons t179 (.cons t169 (.cons t167 (.cons t118 (.cons t135 (.cons t192 (.cons t308 (.cons t324 (.cons t325 (.cons t120 (.cons t79 (.cons t134 (.cons t152 (.cons t323 (.cons t326 (.cons t342 (.cons t216 (.cons t82 (.cons t85 (.cons t178 (.cons t184 (.cons t281 (.cons t304 (.cons t15 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t685 : Satisfied c 0x410000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t662 (.cons t663 (.cons t661 (.cons t660 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t684 (.cons t683 (.cons t636 (.cons t205 (.cons t202 (.cons t179 (.cons t169 (.cons t167 (.cons t123 (.cons t162 (.cons t168 (.cons t212 (.cons t236 (.cons t241 (.cons t562 (.cons t81 (.cons t79 (.cons t243 (.cons t150 (.cons t323 (.cons t342 (.cons t281 (.cons t83 (.cons t366 (.cons t492 (.cons t44 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t686 : Satisfied c 0x400000000001000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t664 (.cons t663 (.cons t670 (.cons t683 (.cons t636 (.cons t179 (.cons t152 (.cons t287 (.cons t79 .nil)))))))))))) (by decide +kernel)
  have t687 : Satisfied c 0x400000000000008000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t664 (.cons t670 (.cons t662 (.cons t661 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t660 (.cons t663 (.cons t686 (.cons t685 (.cons t684 (.cons t683 (.cons t636 (.cons t202 (.cons t179 (.cons t167 (.cons t82 (.cons t164 (.cons t270 (.cons t271 (.cons t283 (.cons t145 (.cons t79 (.cons t74 (.cons t160 (.cons t183 (.cons t279 (.cons t340 (.cons t251 (.cons t239 (.cons t3 (.cons t330 (.cons t483 (.cons t86 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t688 : Satisfied c 0x400000000000000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t664 (.cons t663 (.cons t670 (.cons t683 (.cons t636 (.cons t179 (.cons t326 (.cons t248 (.cons t79 .nil)))))))))))) (by decide +kernel)
  have t689 : Satisfied c 0x400000000100000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t663 (.cons t662 (.cons t657 (.cons t661 (.cons t660 (.cons t665 (.cons t664 (.cons t670 (.cons t676 (.cons t667 (.cons t626 (.cons t526 (.cons t371 (.cons t688 (.cons t687 (.cons t228 (.cons t684 (.cons t202 (.cons t167 (.cons t179 (.cons t250 (.cons t81 (.cons t97 (.cons t431 (.cons t222 (.cons t686 (.cons t205 (.cons t169 (.cons t531 (.cons t565 (.cons t374 (.cons t39 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t690 : Satisfied c 0x400000008000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t663 (.cons t661 (.cons t662 (.cons t664 (.cons t667 (.cons t670 (.cons t672 (.cons t673 (.cons t660 (.cons t688 (.cons t687 (.cons t228 (.cons t684 (.cons t202 (.cons t167 (.cons t179 (.cons t250 (.cons t81 (.cons t443 (.cons t377 (.cons t686 (.cons t685 (.cons t683 (.cons t636 (.cons t79 (.cons t371 (.cons t510 (.cons t497 (.cons t689 (.cons t88 (.cons t89 (.cons t406 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t691 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t672 (.cons t667 (.cons t663 (.cons t167 (.cons t169 (.cons t179 (.cons t202 (.cons t684 (.cons t688 (.cons t687 (.cons t244 (.cons t432 (.cons t442 (.cons t250 (.cons t228 (.cons t210 (.cons t81 (.cons t377 (.cons t690 (.cons t343 (.cons t180 (.cons t490 (.cons t76 (.cons t86 (.cons t417 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t692 : Satisfied c 0x200000004100000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t665 (.cons t691 (.cons t664 (.cons t136 (.cons t155 (.cons t637 (.cons t638 (.cons t215 (.cons t71 .nil)))))))))))) (by decide +kernel)
  have t693 : Satisfied c 0x220000004008000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t691 (.cons t665 (.cons t664 (.cons t660 (.cons t669 (.cons t671 (.cons t676 (.cons t670 (.cons t672 (.cons t657 (.cons t661 (.cons t662 (.cons t136 (.cons t637 (.cons t155 (.cons t77 (.cons t300 (.cons t298 (.cons t259 (.cons t237 (.cons t143 (.cons t122 (.cons t692 (.cons t342 (.cons t326 (.cons t323 (.cons t152 (.cons t134 (.cons t83 (.cons t644 (.cons t254 (.cons t341 (.cons t14 (.cons t82 (.cons t274 (.cons t607 (.cons t442 (.cons t284 (.cons t87 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t694 : Satisfied c 0x220000004008000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t673 (.cons t667 (.cons t676 (.cons t665 (.cons t691 (.cons t662 (.cons t660 (.cons t671 (.cons t672 (.cons t663 (.cons t670 (.cons t669 (.cons t661 (.cons t136 (.cons t693 (.cons t324 (.cons t326 (.cons t155 (.cons t637 (.cons t77 (.cons t122 (.cons t78 (.cons t223 (.cons t300 (.cons t81 (.cons t372 (.cons t407 (.cons t87 (.cons t590 (.cons t484 (.cons t143 (.cons t535 (.cons t259 (.cons t410 (.cons t502 (.cons t323 (.cons t366 (.cons t522 (.cons t134 (.cons t403 (.cons t298 (.cons t341 (.cons t21 (.cons t552 (.cons t427 (.cons t646 (.cons t311 (.cons t336 (.cons t130 (.cons t642 (.cons t309 (.cons t245 (.cons t611 (.cons t555 (.cons t464 (.cons t632 (.cons t237 (.cons t692 (.cons t152 (.cons t5 (.cons t478 (.cons t477 (.cons t588 (.cons t27 (.cons t48 (.cons t586 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t695 : Satisfied c 0x220000004008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t665 (.cons t661 (.cons t662 (.cons t691 (.cons t663 (.cons t660 (.cons t136 (.cons t155 (.cons t637 (.cons t77 (.cons t122 (.cons t693 (.cons t324 (.cons t78 (.cons t694 (.cons t299 .nil)))))))))))))))) (by decide +kernel)
  have t696 : Satisfied c 0x10000004008000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t662 (.cons t663 (.cons t281 (.cons t562 (.cons t285 (.cons t236 (.cons t144 (.cons t136 (.cons t155 (.cons t342 (.cons t323 (.cons t152 (.cons t134 (.cons t366 (.cons t492 (.cons t324 (.cons t297 (.cons t44 (.cons t81 (.cons t300 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t697 : Satisfied c 0x200000004008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t664 (.cons t670 (.cons t657 (.cons t660 (.cons t661 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t692 (.cons t342 (.cons t323 (.cons t152 (.cons t134 (.cons t695 (.cons t144 (.cons t212 (.cons t236 (.cons t281 (.cons t696 (.cons t83 (.cons t616 (.cons t425 (.cons t351 (.cons t14 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t698 : Satisfied c 0x210000004000000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t664 (.cons t660 (.cons t661 (.cons t670 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t281 (.cons t697 (.cons t246 (.cons t236 (.cons t212 (.cons t144 (.cons t692 (.cons t323 (.cons t152 (.cons t134 (.cons t83 (.cons t425 (.cons t351 (.cons t15 .nil)))))))))))))))))))))) (by decide +kernel)
  have t699 : Satisfied c 0x210000004000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t662 (.cons t691 (.cons t663 (.cons t661 (.cons t697 (.cons t136 (.cons t155 (.cons t637 (.cons t342 (.cons t323 (.cons t152 (.cons t134 (.cons t144 (.cons t236 (.cons t253 (.cons t562 (.cons t281 (.cons t698 (.cons t366 (.cons t492 (.cons t324 (.cons t44 (.cons t78 (.cons t122 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t700 : Satisfied c 0x200000004000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t665 (.cons t661 (.cons t670 (.cons t672 (.cons t660 (.cons t662 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t134 (.cons t152 (.cons t323 (.cons t326 (.cons t343 (.cons t637 (.cons t645 (.cons t155 (.cons t136 (.cons t697 (.cons t139 (.cons t392 (.cons t699 (.cons t77 (.cons t122 (.cons t143 (.cons t82 (.cons t129 (.cons t341 (.cons t78 (.cons t35 (.cons t140 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t701 : Satisfied c 0x221000400024000000000020200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t670 (.cons t676 (.cons t667 (.cons t664 (.cons t669 (.cons t673 (.cons t660 (.cons t665 (.cons t672 (.cons t671 (.cons t674 (.cons t273 (.cons t119 (.cons t339 (.cons t638 (.cons t579 (.cons t259 (.cons t143 (.cons t122 (.cons t639 (.cons t625 (.cons t392 (.cons t381 (.cons t380 (.cons t83 (.cons t366 (.cons t522 (.cons t531 (.cons t535 (.cons t574 (.cons t410 (.cons t245 (.cons t539 (.cons t24 (.cons t95 (.cons t605 (.cons t61 (.cons t507 (.cons t557 (.cons t51 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t702 : Satisfied c 0x221000400026000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t670 (.cons t669 (.cons t671 (.cons t676 (.cons t661 (.cons t672 (.cons t674 (.cons t346 (.cons t226 (.cons t638 (.cons t579 (.cons t259 (.cons t237 (.cons t143 (.cons t394 (.cons t380 (.cons t119 (.cons t173 (.cons t273 (.cons t299 (.cons t310 (.cons t642 (.cons t701 (.cons t616 (.cons t254 (.cons t341 (.cons t243 (.cons t1 (.cons t15 (.cons t277 (.cons t442 (.cons t396 (.cons t245 (.cons t17 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t703 : Satisfied c 0x50008a0024802000000820020000000022000000002000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t671 (.cons t672 (.cons t674 (.cons t661 (.cons t665 (.cons t666 (.cons t249 (.cons t229 (.cons t154 (.cons t346 (.cons t339 (.cons t226 (.cons t237 (.cons t143 (.cons t122 (.cons t639 (.cons t625 (.cons t394 (.cons t392 (.cons t381 (.cons t380 (.cons t50 (.cons t51 (.cons t18 (.cons t288 (.cons t519 (.cons t615 (.cons t523 (.cons t578 (.cons t63 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t704 : Satisfied c 0x5000880026000000000920100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t661 (.cons t672 (.cons t671 (.cons t668 (.cons t665 (.cons t666 (.cons t529 (.cons t616 (.cons t551 (.cons t245 (.cons t501 (.cons t410 (.cons t314 (.cons t535 (.cons t531 (.cons t522 (.cons t464 (.cons t366 (.cons t229 (.cons t339 (.cons t237 (.cons t143 (.cons t122 (.cons t639 (.cons t625 (.cons t392 (.cons t381 (.cons t380 (.cons t703 (.cons t317 (.cons t475 (.cons t564 (.cons t126 (.cons t49 (.cons t31 (.cons t419 (.cons t577 (.cons t578 (.cons t261 (.cons t64 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t705 : Satisfied c 0x5000888026000000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t667 (.cons t664 (.cons t662 (.cons t661 (.cons t674 (.cons t666 (.cons t334 (.cons t259 (.cons t648 (.cons t332 (.cons t88 (.cons t245 (.cons t262 (.cons t234 (.cons t346 (.cons t122 (.cons t394 (.cons t381 (.cons t322 (.cons t704 (.cons t146 (.cons t524 (.cons t396 (.cons t171 (.cons t26 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t706 : Satisfied c 0x25000888026000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t657 (.cons t672 (.cons t676 (.cons t667 (.cons t661 (.cons t664 (.cons t669 (.cons t671 (.cons t673 (.cons t660 (.cons t339 (.cons t579 (.cons t259 (.cons t143 (.cons t648 (.cons t625 (.cons t392 (.cons t380 (.cons t332 (.cons t334 (.cons t88 (.cons t366 (.cons t464 (.cons t522 (.cons t531 (.cons t535 (.cons t574 (.cons t314 (.cons t410 (.cons t403 (.cons t245 (.cons t705 (.cons t21 (.cons t95 (.cons t328 (.cons t605 (.cons t703 (.cons t61 (.cons t557 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t707 : Satisfied c 0x221000080026000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t691 (.cons t660 (.cons t662 (.cons t672 (.cons t661 (.cons t663 (.cons t670 (.cons t676 (.cons t673 (.cons t675 (.cons t639 (.cons t700 (.cons t122 (.cons t638 (.cons t346 (.cons t702 (.cons t706 (.cons t78 (.cons t166 (.cons t203 (.cons t228 (.cons t634 (.cons t73 (.cons t276 (.cons t433 (.cons t653 (.cons t311 (.cons t82 (.cons t509 (.cons t511 (.cons t654 (.cons t449 (.cons t47 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t708 : Satisfied c 0x248000000000000000040000000200008000000000000200008000000000000000000 :=
    rup_sound (.cons t661 (.cons t657 (.cons t663 (.cons t676 (.cons t673 (.cons t675 (.cons t658 (.cons t634 (.cons t231 (.cons t228 (.cons t654 (.cons t449 (.cons t454 (.cons t46 .nil)))))))))))))) (by decide +kernel)
  have t709 : Satisfied c 0x40000008404000040800000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t691 (.cons t663 (.cons t674 (.cons t653 (.cons t534 (.cons t532 (.cons t411 (.cons t315 (.cons t313 (.cons t166 (.cons t648 (.cons t639 (.cons t128 (.cons t190 (.cons t54 (.cons t53 (.cons t514 .nil)))))))))))))))))) (by decide +kernel)
  have t710 : Satisfied c 0x248000000000000000040000000200000000000000000200008000000000000000000 :=
    rup_sound (.cons t661 (.cons t511 (.cons t708 .nil))) (by decide +kernel)
  have t711 : Satisfied c 0x262000080026000040080020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t672 (.cons t691 (.cons t663 (.cons t669 (.cons t671 (.cons t660 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t676 (.cons t667 (.cons t462 (.cons t459 (.cons t411 (.cons t264 (.cons t257 (.cons t231 (.cons t228 (.cons t204 (.cons t203 (.cons t194 (.cons t175 (.cons t392 (.cons t700 (.cons t82 (.cons t128 (.cons t149 (.cons t341 (.cons t709 (.cons t76 (.cons t83 (.cons t35 (.cons t148 (.cons t481 (.cons t268 (.cons t542 (.cons t531 (.cons t429 (.cons t39 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t712 : Satisfied c 0x248000000000000000040000000200000000000000000000008000000000000000000 :=
    rup_sound (.cons t661 (.cons t509 (.cons t710 .nil))) (by decide +kernel)
  have t713 : Satisfied c 0x26a000080024000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t257 (.cons t228 (.cons t204 (.cons t203 (.cons t194 (.cons t175 (.cons t166 (.cons t392 (.cons t700 (.cons t80 (.cons t276 (.cons t653 (.cons t712 (.cons t711 (.cons t408 (.cons t320 (.cons t35 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t714 : Satisfied c 0x262000080024000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t670 (.cons t661 (.cons t657 (.cons t662 (.cons t672 (.cons t667 (.cons t691 (.cons t663 (.cons t671 (.cons t674 (.cons t660 (.cons t648 (.cons t639 (.cons t166 (.cons t175 (.cons t194 (.cons t228 (.cons t231 (.cons t313 (.cons t315 (.cons t713 (.cons t154 (.cons t229 (.cons t234 (.cons t252 (.cons t82 (.cons t207 (.cons t301 (.cons t618 (.cons t282 (.cons t76 (.cons t29 (.cons t409 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t715 : Satisfied c 0x2000800004180000008000000800000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t662 (.cons t672 (.cons t409 (.cons t117 (.cons t85 .nil)))))) (by decide +kernel)
  have t716 : Satisfied c 0x2a4000000004000000040020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t664 (.cons t667 (.cons t691 (.cons t671 (.cons t674 (.cons t660 (.cons t662 (.cons t663 (.cons t207 (.cons t334 (.cons t332 (.cons t234 (.cons t648 (.cons t639 (.cons t282 (.cons t310 (.cons t618 (.cons t473 (.cons t301 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t700 (.cons t707 (.cons t715 (.cons t88 (.cons t29 (.cons t414 (.cons t358 (.cons t469 (.cons t470 (.cons t568 (.cons t92 (.cons t86 (.cons t400 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t717 : Satisfied c 0x2a4000000004000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t657 (.cons t662 (.cons t664 (.cons t667 (.cons t310 (.cons t229 (.cons t700 (.cons t648 (.cons t234 (.cons t332 (.cons t334 (.cons t207 (.cons t716 (.cons t612 (.cons t88 (.cons t256 (.cons t715 .nil))))))))))))))))))) (by decide +kernel)
  have t718 : Satisfied c 0x22000000002000000000010100000000000000000002000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t667 (.cons t660 (.cons t670 (.cons t672 (.cons t673 (.cons t373 (.cons t612 (.cons t530 (.cons t125 (.cons t558 (.cons t106 (.cons t91 (.cons t513 (.cons t361 (.cons t89 .nil))))))))))))))))) (by decide +kernel)
  have t719 : Satisfied c 0x4000000008100000000010000000000000000000000000000000000008000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t660 (.cons t670 (.cons t673 (.cons t662 (.cons t663 (.cons t222 (.cons t612 (.cons t530 (.cons t249 (.cons t229 (.cons t154 (.cons t137 (.cons t356 (.cons t251 (.cons t93 (.cons t81 (.cons t440 .nil))))))))))))))))))) (by decide +kernel)
  have t720 : Satisfied c 0x224000000008000000040010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t664 (.cons t669 (.cons t676 (.cons t660 (.cons t661 (.cons t670 (.cons t282 (.cons t654 (.cons t618 (.cons t495 (.cons t252 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t700 (.cons t612 (.cons t233 (.cons t222 (.cons t373 (.cons t719 (.cons t75 (.cons t254 (.cons t351 (.cons t718 (.cons t360 (.cons t322 (.cons t7 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t721 : Satisfied c 0x4000000048000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t663 (.cons t249 (.cons t229 (.cons t154 (.cons t137 (.cons t235 (.cons t195 (.cons t81 .nil))))))))))) (by decide +kernel)
  have t722 : Satisfied c 0x4000008004200000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t664 (.cons t667 (.cons t648 (.cons t332 (.cons t334 (.cons t88 .nil))))))) (by decide +kernel)
  have t723 : Satisfied c 0x200210000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t618 (.cons t177 (.cons t208 (.cons t211 (.cons t69 .nil)))))))))))) (by decide +kernel)
  have t724 : Satisfied c 0x4000000008004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t663 (.cons t249 (.cons t229 (.cons t154 (.cons t137 (.cons t250 (.cons t228 (.cons t81 .nil))))))))))) (by decide +kernel)
  have t725 : Satisfied c 0x1200200000000000000200000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t351 (.cons t352 (.cons t163 (.cons t75 .nil)))))))))) (by decide +kernel)
  have t726 : Satisfied c 0x4000000208200000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t691 (.cons t663 (.cons t671 (.cons t674 (.cons t672 (.cons t667 (.cons t661 (.cons t662 (.cons t670 (.cons t673 (.cons t618 (.cons t725 (.cons t723 (.cons t282 (.cons t310 (.cons t654 (.cons t473 (.cons t301 (.cons t637 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t721 (.cons t724 (.cons t8 (.cons t360 (.cons t203 (.cons t81 (.cons t123 (.cons t138 (.cons t349 (.cons t479 (.cons t369 (.cons t376 (.cons t720 (.cons t28 (.cons t76 (.cons t312 (.cons t348 (.cons t430 (.cons t93 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t727 : Satisfied c 0x205000000004000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t252 (.cons t230 (.cons t137 (.cons t707 (.cons t100 .nil))))))) (by decide +kernel)
  have t728 : Satisfied c 0x4000000200200000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t657 (.cons t691 (.cons t663 (.cons t671 (.cons t674 (.cons t662 (.cons t672 (.cons t667 (.cons t282 (.cons t310 (.cons t618 (.cons t473 (.cons t301 (.cons t637 (.cons t249 (.cons t229 (.cons t726 (.cons t639 (.cons t648 (.cons t234 (.cons t207 (.cons t722 (.cons t612 (.cons t267 (.cons t727 (.cons t29 (.cons t76 (.cons t235 (.cons t306 (.cons t717 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t729 : Satisfied c 0x4000000004200000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t728 (.cons t231 (.cons t215 (.cons t637 (.cons t722 (.cons t717 (.cons t291 .nil))))))))) (by decide +kernel)
  have t730 : Satisfied c 0x20120000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t676 (.cons t667 (.cons t675 (.cons t638 (.cons t626 (.cons t526 (.cons t373 (.cons t371 (.cons t174 (.cons t531 (.cons t535 (.cons t565 (.cons t38 .nil))))))))))))))))))) (by decide +kernel)
  have t731 : Satisfied c 0x4000000000200000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t663 (.cons t661 (.cons t662 (.cons t664 (.cons t667 (.cons t669 (.cons t672 (.cons t671 (.cons t282 (.cons t637 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t728 (.cons t160 (.cons t174 (.cons t201 (.cons t231 (.cons t729 (.cons t721 (.cons t724 (.cons t81 (.cons t269 (.cons t349 (.cons t730 (.cons t88 (.cons t189 (.cons t472 (.cons t4 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t732 : Satisfied c 0x4000000100100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t663 (.cons t251 (.cons t249 (.cons t229 (.cons t154 (.cons t137 (.cons t117 (.cons t231 (.cons t81 .nil)))))))))))) (by decide +kernel)
  have t733 : Satisfied c 0x4000000008000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t663 (.cons t660 (.cons t665 (.cons t664 (.cons t669 (.cons t676 (.cons t662 (.cons t667 (.cons t670 (.cons t673 (.cons t661 (.cons t672 (.cons t674 (.cons t666 (.cons t731 (.cons t732 (.cons t259 (.cons t251 (.cons t212 (.cons t598 (.cons t409 (.cons t406 (.cons t191 (.cons t182 (.cons t282 (.cons t310 (.cons t654 (.cons t618 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t81 (.cons t719 (.cons t203 (.cons t278 (.cons t45 (.cons t295 (.cons t390 (.cons t533 (.cons t109 (.cons t76 (.cons t89 (.cons t318 (.cons t107 (.cons t108 (.cons t188 (.cons t16 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t734 : Satisfied c 0x4000000000000000040000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t229 (.cons t310 (.cons t731 (.cons t259 (.cons t733 (.cons t234 (.cons t207 (.cons t715 .nil)))))))))) (by decide +kernel)
  have t735 : Satisfied c 0x4000000004100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t662 (.cons t670 (.cons t672 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t259 (.cons t212 (.cons t161 (.cons t734 (.cons t252 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t392 (.cons t234 (.cons t332 (.cons t116 (.cons t82 (.cons t132 (.cons t213 (.cons t375 (.cons t395 (.cons t715 (.cons t33 (.cons t553 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t736 : Satisfied c 0x4000000000100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t670 (.cons t672 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t662 (.cons t661 (.cons t660 (.cons t734 (.cons t633 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t191 (.cons t209 (.cons t266 (.cons t406 (.cons t423 (.cons t424 (.cons t598 (.cons t161 (.cons t212 (.cons t251 (.cons t259 (.cons t735 (.cons t724 (.cons t81 (.cons t82 (.cons t203 (.cons t338 (.cons t271 (.cons t395 (.cons t224 (.cons t391 (.cons t34 (.cons t87 (.cons t401 (.cons t549 (.cons t558 (.cons t644 (.cons t425 (.cons t458 (.cons t60 .nil))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t737 : Satisfied c 0x14000000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t663 (.cons t249 (.cons t229 (.cons t154 (.cons t137 (.cons t101 (.cons t123 (.cons t81 .nil))))))))))) (by decide +kernel)
  have t738 : Satisfied c 0x40000000000210000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t231 (.cons t156 (.cons t208 (.cons t425 (.cons t83 .nil))))))))))) (by decide +kernel)
  have t739 : Satisfied c 0x4000000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t672 (.cons t662 (.cons t660 (.cons t670 (.cons t661 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t736 (.cons t734 (.cons t637 (.cons t252 (.cons t249 (.cons t230 (.cons t229 (.cons t154 (.cons t137 (.cons t724 (.cons t737 (.cons t82 (.cons t213 (.cons t214 (.cons t114 (.cons t271 (.cons t81 (.cons t204 (.cons t231 (.cons t738 (.cons t7 (.cons t6 (.cons t221 (.cons t307 (.cons t333 (.cons t290 (.cons t453 (.cons t36 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t740 : Satisfied c 0x24000000000008000000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t661 (.cons t662 (.cons t670 (.cons t672 (.cons t691 (.cons t664 (.cons t663 (.cons t669 (.cons t671 (.cons t637 (.cons t736 (.cons t739 (.cons t722 (.cons t352 (.cons t612 (.cons t332 (.cons t392 (.cons t734 (.cons t252 (.cons t230 (.cons t154 (.cons t137 (.cons t82 (.cons t213 (.cons t375 (.cons t35 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t741 : Satisfied c 0x4000000000004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t661 (.cons t691 (.cons t663 (.cons t671 (.cons t674 (.cons t662 (.cons t672 (.cons t739 (.cons t637 (.cons t736 (.cons t722 (.cons t612 (.cons t267 (.cons t727 (.cons t230 (.cons t314 (.cons t730 (.cons t522 (.cons t498 (.cons t348 (.cons t234 (.cons t648 (.cons t249 (.cons t229 (.cons t244 (.cons t432 (.cons t442 (.cons t28 (.cons t85 (.cons t159 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t742 : Satisfied c 0x24000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t657 (.cons t670 (.cons t672 (.cons t691 (.cons t663 (.cons t671 (.cons t674 (.cons t662 (.cons t741 (.cons t739 (.cons t637 (.cons t736 (.cons t722 (.cons t612 (.cons t267 (.cons t727 (.cons t314 (.cons t522 (.cons t498 (.cons t494 (.cons t348 (.cons t234 (.cons t648 (.cons t734 (.cons t252 (.cons t249 (.cons t154 (.cons t137 (.cons t82 (.cons t740 (.cons t214 (.cons t378 (.cons t115 (.cons t544 (.cons t28 (.cons t537 (.cons t592 (.cons t94 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t743 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t665 (.cons t664 (.cons t675 (.cons t670 (.cons t672 (.cons t676 (.cons t667 (.cons t673 (.cons t660 (.cons t671 (.cons t668 (.cons t230 (.cons t252 (.cons t637 (.cons t736 (.cons t739 (.cons t380 (.cons t392 (.cons t722 (.cons t366 (.cons t464 (.cons t522 (.cons t531 (.cons t535 (.cons t612 (.cons t314 (.cons t352 (.cons t267 (.cons t727 (.cons t742 (.cons t236 (.cons t246 (.cons t421 (.cons t486 (.cons t492 (.cons t38 (.cons t24 (.cons t613 (.cons t619 (.cons t402 (.cons t551 (.cons t31 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t744 : Satisfied c 0x2000020022002000020020002000000020002000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t667 (.cons t676 (.cons t669 (.cons t670 (.cons t664 (.cons t665 (.cons t43 (.cons t44 (.cons t402 .nil)))))))))) (by decide +kernel)
  have t745 : Satisfied c 0x10000000000000000000020100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t664 (.cons t670 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t660 (.cons t662 (.cons t691 (.cons t743 (.cons t663 (.cons t661 (.cons t165 (.cons t162 (.cons t700 (.cons t79 (.cons t253 (.cons t246 (.cons t562 (.cons t241 (.cons t236 (.cons t212 (.cons t168 (.cons t144 (.cons t123 (.cons t425 (.cons t351 (.cons t408 (.cons t474 (.cons t15 (.cons t366 (.cons t324 (.cons t492 (.cons t78 (.cons t122 (.cons t744 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t746 : Satisfied c 0x10000000000000000000020000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t663 (.cons t743 (.cons t662 (.cons t664 (.cons t669 (.cons t660 (.cons t661 (.cons t670 (.cons t672 (.cons t676 (.cons t667 (.cons t673 (.cons t165 (.cons t162 (.cons t700 (.cons t79 (.cons t246 (.cons t380 (.cons t562 (.cons t241 (.cons t236 (.cons t212 (.cons t745 (.cons t83 (.cons t366 (.cons t522 (.cons t352 (.cons t492 (.cons t24 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t747 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t743 (.cons t663 (.cons t664 (.cons t670 (.cons t676 (.cons t661 (.cons t669 (.cons t671 (.cons t660 (.cons t657 (.cons t672 (.cons t667 (.cons t144 (.cons t162 (.cons t165 (.cons t212 (.cons t700 (.cons t79 (.cons t392 (.cons t321 (.cons t746 (.cons t365 (.cons t503 (.cons t530 (.cons t536 (.cons t541 (.cons t612 (.cons t233 (.cons t386 (.cons t83 (.cons t420 (.cons t558 (.cons t106 (.cons t474 (.cons t23 (.cons t513 (.cons t579 (.cons t91 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t748 : Satisfied c 0x10102000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t670 (.cons t672 (.cons t747 (.cons t673 (.cons t661 (.cons t662 (.cons t664 (.cons t667 (.cons t222 (.cons t386 (.cons t323 (.cons t612 (.cons t420 (.cons t341 (.cons t718 (.cons t122 (.cons t259 (.cons t559 (.cons t579 (.cons t82 (.cons t89 (.cons t147 (.cons t482 (.cons t88 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t749 : Satisfied c 0x100080000000200000040010000000000008000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t661 (.cons t663 (.cons t662 (.cons t664 (.cons t667 (.cons t691 (.cons t743 (.cons t296 (.cons t156 (.cons t138 (.cons t222 (.cons t323 (.cons t612 (.cons t310 (.cons t147 (.cons t397 (.cons t78 (.cons t88 (.cons t80 (.cons t172 .nil)))))))))))))))))))))) (by decide +kernel)
  have t750 : Satisfied c 0x100080000400000000000010002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t691 (.cons t743 (.cons t660 (.cons t670 (.cons t747 (.cons t673 (.cons t662 (.cons t672 (.cons t667 (.cons t661 (.cons t296 (.cons t567 (.cons t133 (.cons t373 (.cons t222 (.cons t386 (.cons t323 (.cons t612 (.cons t286 (.cons t344 (.cons t232 (.cons t80 (.cons t337 (.cons t462 (.cons t347 (.cons t89 (.cons t70 (.cons t382 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t751 : Satisfied c 0x80000000200000000010002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t676 (.cons t669 (.cons t657 (.cons t664 (.cons t660 (.cons t670 (.cons t747 (.cons t672 (.cons t661 (.cons t662 (.cons t691 (.cons t743 (.cons t663 (.cons t748 (.cons t373 (.cons t612 (.cons t83 (.cons t156 (.cons t138 (.cons t222 (.cons t386 (.cons t750 (.cons t82 (.cons t310 (.cons t749 (.cons t78 (.cons t521 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t752 : Satisfied c 0x40000000000000040010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t661 (.cons t662 (.cons t670 (.cons t673 (.cons t222 (.cons t612 (.cons t530 (.cons t654 (.cons t487 (.cons t491 (.cons t93 .nil))))))))))))) (by decide +kernel)
  have t753 : Satisfied c 0x82000000000800000080010200000000080000009000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t661 (.cons t670 (.cons t671 (.cons t674 (.cons t323 (.cons t233 (.cons t541 (.cons t457 (.cons t365 (.cons t388 (.cons t582 (.cons t58 .nil)))))))))))))) (by decide +kernel)
  have t754 : Satisfied c 0xa02000000010002000000000002000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t664 (.cons t661 (.cons t670 (.cons t673 (.cons t660 (.cons t747 (.cons t668 (.cons t659 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t751 (.cons t752 (.cons t389 (.cons t283 (.cons t270 (.cons t748 (.cons t373 (.cons t612 (.cons t83 (.cons t455 (.cons t493 (.cons t446 (.cons t576 (.cons t567 (.cons t163 (.cons t156 (.cons t133 (.cons t333 (.cons t222 (.cons t386 (.cons t233 (.cons t609 (.cons t753 (.cons t89 (.cons t548 (.cons t302 (.cons t337 (.cons t59 (.cons t2 (.cons t589 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t755 : Satisfied c 0x400000000010002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t657 (.cons t670 (.cons t672 (.cons t747 (.cons t673 (.cons t386 (.cons t612 (.cons t416 (.cons t623 (.cons t89 .nil)))))))))))) (by decide +kernel)
  have t756 : Satisfied c 0x20002000000010002000000020002000000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t672 (.cons t660 (.cons t665 (.cons t664 (.cons t670 (.cons t747 (.cons t668 (.cons t659 (.cons t661 (.cons t669 (.cons t676 (.cons t675 (.cons t667 (.cons t673 (.cons t657 (.cons t755 (.cons t748 (.cons t333 (.cons t222 (.cons t386 (.cons t233 (.cons t612 (.cons t609 (.cons t541 (.cons t536 (.cons t530 (.cons t383 (.cons t365 (.cons t754 (.cons t191 (.cons t406 (.cons t409 (.cons t423 (.cons t424 (.cons t161 (.cons t151 (.cons t259 (.cons t395 (.cons t89 (.cons t82 (.cons t399 (.cons t582 (.cons t495 (.cons t509 (.cons t618 (.cons t602 (.cons t42 (.cons t59 (.cons t103 (.cons t185 (.cons t627 (.cons t610 (.cons t30 (.cons t9 (.cons t398 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t757 : Satisfied c 0x20002000000010002000020000001000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t672 (.cons t747 (.cons t673 (.cons t662 (.cons t743 (.cons t663 (.cons t657 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t572 (.cons t748 (.cons t373 (.cons t333 (.cons t386 (.cons t323 (.cons t612 (.cons t541 (.cons t365 (.cons t89 (.cons t382 (.cons t599 (.cons t79 (.cons t83 (.cons t625 (.cons t191 (.cons t259 (.cons t42 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t758 : Satisfied c 0x20002000000010002000000000001000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t661 (.cons t660 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t673 (.cons t748 (.cons t373 (.cons t612 (.cons t536 (.cons t530 (.cons t365 (.cons t572 (.cons t757 (.cons t593 (.cons t406 (.cons t186 (.cons t32 (.cons t751 (.cons t608 .nil))))))))))))))))))))))) (by decide +kernel)
  have t759 : Satisfied c 0x20002000000010002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t672 (.cons t747 (.cons t673 (.cons t660 (.cons t661 (.cons t662 (.cons t743 (.cons t663 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t657 (.cons t333 (.cons t222 (.cons t386 (.cons t323 (.cons t612 (.cons t541 (.cons t365 (.cons t755 (.cons t758 (.cons t754 (.cons t756 (.cons t191 (.cons t406 (.cons t409 (.cons t259 (.cons t318 (.cons t89 (.cons t388 (.cons t482 (.cons t187 (.cons t84 (.cons t42 (.cons t625 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t760 : Satisfied c 0x10001000000000000000000000000000000000000000000 :=
    rup_sound (.cons t676 (.cons t672 (.cons t669 (.cons t662 (.cons t664 (.cons t667 (.cons t657 (.cons t660 (.cons t661 (.cons t670 (.cons t671 (.cons t674 (.cons t666 (.cons t373 (.cons t333 (.cons t222 (.cons t386 (.cons t323 (.cons t233 (.cons t612 (.cons t541 (.cons t536 (.cons t530 (.cons t457 (.cons t365 (.cons t566 (.cons t598 (.cons t617 (.cons t357 (.cons t264 (.cons t125 (.cons t499 (.cons t83 (.cons t133 (.cons t567 (.cons t319 (.cons t446 (.cons t493 (.cons t538 (.cons t504 (.cons t91 (.cons t513 (.cons t560 (.cons t506 (.cons t543 (.cons t600 (.cons t23 (.cons t88 (.cons t104 (.cons t197 (.cons t466 (.cons t618 (.cons t591 (.cons t545 (.cons t540 (.cons t220 (.cons t55 (.cons t25 (.cons t22 (.cons t364 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t761 : Satisfied c 0x1000000010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t670 (.cons t672 (.cons t747 (.cons t673 (.cons t760 (.cons t386 (.cons t612 (.cons t271 (.cons t751 (.cons t406 (.cons t533 (.cons t89 .nil)))))))))))))) (by decide +kernel)
  have t762 : Satisfied c 0x10000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t662 (.cons t743 (.cons t663 (.cons t664 (.cons t670 (.cons t676 (.cons t660 (.cons t661 (.cons t669 (.cons t671 (.cons t365 (.cons t536 (.cons t541 (.cons t612 (.cons t233 (.cons t323 (.cons t386 (.cons t333 (.cons t373 (.cons t760 (.cons t748 (.cons t761 (.cons t759 (.cons t370 (.cons t385 (.cons t176 (.cons t79 (.cons t83 (.cons t392 (.cons t191 (.cons t406 (.cons t424 (.cons t488 (.cons t23 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t763 : Satisfied c 0x10100000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t670 (.cons t672 (.cons t673 (.cons t665 (.cons t691 (.cons t747 (.cons t660 (.cons t662 (.cons t743 (.cons t663 (.cons t669 (.cons t671 (.cons t661 (.cons t259 (.cons t251 (.cons t649 (.cons t424 (.cons t409 (.cons t191 (.cons t110 (.cons t370 (.cons t489 (.cons t647 (.cons t142 (.cons t134 (.cons t176 (.cons t488 (.cons t89 (.cons t77 (.cons t388 (.cons t482 (.cons t520 (.cons t228 (.cons t231 (.cons t247 (.cons t84 (.cons t23 (.cons t392 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t764 : Satisfied c 0x2102000000200002200020000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t673 (.cons t747 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t762 (.cons t667 (.cons t89 (.cons t582 (.cons t763 (.cons t259 (.cons t424 (.cons t409 (.cons t209 (.cons t191 (.cons t45 (.cons t363 (.cons t451 (.cons t11 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t765 : Satisfied c 0x2102000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t673 (.cons t660 (.cons t657 (.cons t665 (.cons t691 (.cons t762 (.cons t661 (.cons t670 (.cons t747 (.cons t672 (.cons t662 (.cons t743 (.cons t663 (.cons t763 (.cons t259 (.cons t151 (.cons t251 (.cons t191 (.cons t89 (.cons t388 (.cons t482 (.cons t764 (.cons t572 (.cons t618 (.cons t331 (.cons t198 (.cons t187 (.cons t700 (.cons t77 (.cons t744 (.cons t228 (.cons t82 (.cons t84 (.cons t153 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t766 : Satisfied c 0x2800000021000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t665 (.cons t691 (.cons t661 (.cons t662 (.cons t743 (.cons t664 (.cons t663 (.cons t670 (.cons t747 (.cons t762 (.cons t152 (.cons t193 (.cons t77 (.cons t231 (.cons t79 (.cons t260 (.cons t714 .nil)))))))))))))))))) (by decide +kernel)
  have t767 : Satisfied c 0x100000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t661 (.cons t670 (.cons t672 (.cons t747 (.cons t673 (.cons t251 (.cons t259 (.cons t763 (.cons t766 (.cons t89 (.cons t765 (.cons t533 .nil))))))))))))) (by decide +kernel)
  have t768 : Satisfied c 0x2000000000001000000200002000020000000001000000000000000000000000000 :=
    rup_sound (.cons t662 (.cons t691 (.cons t743 (.cons t663 (.cons t660 (.cons t671 (.cons t762 (.cons t657 (.cons t661 (.cons t672 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t667 (.cons t673 (.cons t582 (.cons t382 (.cons t767 (.cons t254 (.cons t438 (.cons t452 (.cons t651 (.cons t174 (.cons t271 (.cons t83 (.cons t138 (.cons t156 (.cons t606 (.cons t448 (.cons t227 (.cons t78 (.cons t308 (.cons t629 (.cons t10 (.cons t398 (.cons t527 (.cons t586 (.cons t91 (.cons t124 (.cons t157 (.cons t32 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t769 : Satisfied c 0x102000000022002000000000002000020000000001000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t762 (.cons t667 (.cons t382 (.cons t196 (.cons t448 (.cons t599 (.cons t45 (.cons t44 (.cons t187 .nil)))))))))))))))) (by decide +kernel)
  have t770 : Satisfied c 0x242000000020200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t662 (.cons t664 (.cons t663 (.cons t670 (.cons t743 (.cons t669 (.cons t747 (.cons t762 (.cons t700 (.cons t228 (.cons t231 (.cons t66 (.cons t260 (.cons t714 .nil))))))))))))))) (by decide +kernel)
  have t771 : Satisfied c 0x2000000022000000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t673 (.cons t665 (.cons t691 (.cons t664 (.cons t743 (.cons t663 (.cons t657 (.cons t661 (.cons t660 (.cons t762 (.cons t662 (.cons t670 (.cons t747 (.cons t672 (.cons t89 (.cons t482 (.cons t388 (.cons t767 (.cons t768 (.cons t769 (.cons t700 (.cons t770 (.cons t71 (.cons t250 (.cons t639 (.cons t79 (.cons t84 (.cons t526 (.cons t131 (.cons t318 (.cons t344 (.cons t744 (.cons t96 (.cons t345 (.cons t82 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t772 : Satisfied c 0x22000000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t747 (.cons t673 (.cons t661 (.cons t662 (.cons t664 (.cons t663 (.cons t670 (.cons t743 (.cons t657 (.cons t660 (.cons t762 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t767 (.cons t89 (.cons t382 (.cons t771 (.cons t133 (.cons t143 (.cons t237 (.cons t638 (.cons t700 (.cons t83 (.cons t72 (.cons t616 (.cons t644 (.cons t254 (.cons t226 (.cons t14 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t773 : Satisfied c 0x20000000000200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t665 (.cons t664 (.cons t675 (.cons t762 (.cons t667 (.cons t657 (.cons t661 (.cons t743 (.cons t663 (.cons t662 (.cons t670 (.cons t673 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t660 (.cons t767 (.cons t772 (.cons t408 (.cons t624 (.cons t152 (.cons t193 (.cons t240 (.cons t141 (.cons t83 (.cons t766 (.cons t127 (.cons t174 (.cons t353 (.cons t526 (.cons t626 (.cons t131 (.cons t468 (.cons t471 (.cons t250 (.cons t269 (.cons t639 (.cons t225 (.cons t359 (.cons t38 (.cons t24 (.cons t217 (.cons t465 (.cons t275 (.cons t242 (.cons t84 (.cons t575 (.cons t255 (.cons t426 (.cons t93 (.cons t1 (.cons t483 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t774 : Satisfied c 0x11200000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t176 (.cons t408 (.cons t111 (.cons t83 .nil))))))))) (by decide +kernel)
  have t775 : Satisfied c 0x200002000020000000000000000000000000000000000000 :=
    rup_sound (.cons t676 (.cons t671 (.cons t672 (.cons t669 (.cons t743 (.cons t691 (.cons t661 (.cons t660 (.cons t664 (.cons t747 (.cons t665 (.cons t662 (.cons t670 (.cons t663 (.cons t657 (.cons t667 (.cons t673 (.cons t767 (.cons t773 (.cons t134 (.cons t176 (.cons t774 (.cons t89 (.cons t623 (.cons t482 (.cons t335 (.cons t516 (.cons t88 (.cons t559 (.cons t648 (.cons t79 (.cons t160 (.cons t231 (.cons t98 (.cons t510 (.cons t497 (.cons t71 (.cons t121 (.cons t269 (.cons t200 (.cons t349 (.cons t80 (.cons t3 (.cons t238 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t776 : Satisfied c 0x200000000010000000000200000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t669 (.cons t676 (.cons t663 (.cons t670 (.cons t661 (.cons t672 (.cons t691 (.cons t747 (.cons t743 (.cons t662 (.cons t664 (.cons t667 (.cons t657 (.cons t660 (.cons t665 (.cons t666 (.cons t700 (.cons t406 (.cons t620 (.cons t594 (.cons t579 (.cons t513 (.cons t384 (.cons t385 (.cons t450 (.cons t263 (.cons t83 (.cons t72 (.cons t401 (.cons t558 (.cons t254 (.cons t425 (.cons t393 (.cons t381 (.cons t392 (.cons t639 (.cons t648 (.cons t428 (.cons t91 (.cons t77 (.cons t88 (.cons t206 (.cons t629 (.cons t485 (.cons t561 (.cons t65 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t777 : Satisfied c 0x200000000002000000000200002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t747 (.cons t662 (.cons t663 (.cons t657 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t667 (.cons t691 (.cons t743 (.cons t660 (.cons t762 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t775 (.cons t416 (.cons t517 (.cons t406 (.cons t302 (.cons t593 (.cons t579 (.cons t700 (.cons t776 (.cons t770 (.cons t71 (.cons t121 (.cons t250 (.cons t269 (.cons t272 (.cons t639 (.cons t525 (.cons t79 (.cons t174 (.cons t350 (.cons t526 (.cons t626 (.cons t131 (.cons t441 (.cons t41 (.cons t73 (.cons t329 (.cons t546 (.cons t12 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t778 : Satisfied c 0x20122002000000000002000010020000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t762 (.cons t667 (.cons t593 (.cons t579 (.cons t526 (.cons t626 (.cons t41 .nil)))))))))))))) (by decide +kernel)
  have t779 : Satisfied c 0x2000000000200002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t660 (.cons t672 (.cons t671 (.cons t661 (.cons t665 (.cons t664 (.cons t670 (.cons t669 (.cons t676 (.cons t762 (.cons t667 (.cons t775 (.cons t517 (.cons t406 (.cons t593 (.cons t579 (.cons t777 (.cons t163 (.cons t176 (.cons t196 (.cons t211 (.cons t368 (.cons t573 (.cons t778 (.cons t15 (.cons t404 (.cons t515 (.cons t41 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t780 : Satisfied c 0x200002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t673 (.cons t670 (.cons t662 (.cons t743 (.cons t691 (.cons t663 (.cons t661 (.cons t660 (.cons t676 (.cons t669 (.cons t664 (.cons t657 (.cons t775 (.cons t579 (.cons t620 (.cons t302 (.cons t406 (.cons t416 (.cons t779 (.cons t408 (.cons t152 (.cons t193 (.cons t774 (.cons t418 (.cons t766 (.cons t83 (.cons t121 (.cons t250 (.cons t269 (.cons t639 (.cons t225 (.cons t441 (.cons t84 (.cons t68 (.cons t575 (.cons t379 (.cons t518 (.cons t93 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t781 : Satisfied c 0x2000020022002000000000002000000020002000200000002000000000000000000 :=
    rup_sound (.cons t661 (.cons t762 (.cons t667 (.cons t676 (.cons t670 (.cons t664 (.cons t665 (.cons t39 (.cons t744 (.cons t515 .nil)))))))))) (by decide +kernel)
  have t782 : Satisfied c 0x100000000000000000000000002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t660 (.cons t662 (.cons t691 (.cons t743 (.cons t663 (.cons t780 (.cons t324 (.cons t374 (.cons t314 (.cons t535 (.cons t531 (.cons t366 (.cons t133 (.cons t138 (.cons t156 (.cons t193 (.cons t435 (.cons t781 (.cons t271 (.cons t227 (.cons t78 .nil)))))))))))))))))))))) (by decide +kernel)
  have t783 : Satisfied c 0x2000000000000000000000002000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t670 (.cons t663 (.cons t664 (.cons t660 (.cons t762 (.cons t662 (.cons t665 (.cons t691 (.cons t747 (.cons t743 (.cons t780 (.cons t374 (.cons t314 (.cons t730 (.cons t782 (.cons t700 (.cons t79 (.cons t639 (.cons t324 (.cons t714 (.cons t77 .nil)))))))))))))))))))))) (by decide +kernel)
  have t784 : Satisfied c 0x2000000000000000000000000000000000000000000 :=
    rup_sound (.cons t661 (.cons t662 (.cons t743 (.cons t664 (.cons t663 (.cons t670 (.cons t660 (.cons t762 (.cons t747 (.cons t780 (.cons t314 (.cons t374 (.cons t324 (.cons t730 (.cons t782 (.cons t700 (.cons t79 (.cons t783 (.cons t240 (.cons t707 .nil)))))))))))))))))))) (by decide +kernel)
  have t785 : Satisfied c 0x4000000000000000000000 :=
    rup_sound (.cons t784 (.cons t657 (.cons t427 .nil))) (by decide +kernel)
  have t786 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons t784 (.cons t661 (.cons t434 .nil))) (by decide +kernel)
  have t787 : Satisfied c 0x100000000000000000000 :=
    rup_sound (.cons t784 (.cons t660 (.cons t445 .nil))) (by decide +kernel)
  have t788 : Satisfied c 0x1000000000 :=
    rup_sound (.cons t784 (.cons t660 (.cons t563 .nil))) (by decide +kernel)
  have t789 : Satisfied c 0x10000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t660 (.cons t566 .nil))) (by decide +kernel)
  have t790 : Satisfied c 0x100000000 :=
    rup_sound (.cons t784 (.cons t661 (.cons t570 .nil))) (by decide +kernel)
  have t791 : Satisfied c 0x100000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t661 (.cons t571 .nil))) (by decide +kernel)
  have t792 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t657 (.cons t598 .nil))) (by decide +kernel)
  have t793 : Satisfied c 0x10000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t657 (.cons t617 .nil))) (by decide +kernel)
  have t794 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t661 (.cons t371 .nil))) (by decide +kernel)
  have t795 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t661 (.cons t437 .nil))) (by decide +kernel)
  have t796 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t784 (.cons t662 (.cons t792 (.cons t664 (.cons t663 (.cons t670 (.cons t794 (.cons t743 (.cons t133 (.cons t339 (.cons t700 (.cons t72 .nil))))))))))))) (by decide +kernel)
  have t797 : Satisfied c 0x200000000020000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t663 (.cons t670 (.cons t794 (.cons t792 (.cons t662 (.cons t665 (.cons t691 (.cons t796 (.cons t747 (.cons t743 (.cons t664 (.cons t700 (.cons t72 (.cons t770 (.cons t639 (.cons t71 .nil)))))))))))))))) (by decide +kernel)
  have t798 : Satisfied c 0x24002000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t657 (.cons t784 (.cons t795 (.cons t676 (.cons t792 (.cons t665 (.cons t791 (.cons t670 (.cons t786 (.cons t793 (.cons t660 (.cons t664 (.cons t747 (.cons t669 (.cons t671 (.cons t762 (.cons t673 (.cons t788 (.cons t789 (.cons t672 (.cons t794 (.cons t667 (.cons t796 (.cons t661 (.cons t797 (.cons t267 (.cons t595 (.cons t305 (.cons t625 (.cons t500 (.cons t504 (.cons t538 (.cons t196 (.cons t193 (.cons t163 (.cons t15 (.cons t328 (.cons t517 (.cons t569 (.cons t40 (.cons t572 (.cons t596 (.cons t62 (.cons t91 (.cons t622 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t799 : Satisfied c 0x24000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t657 (.cons t784 (.cons t664 (.cons t747 (.cons t669 (.cons t671 (.cons t762 (.cons t673 (.cons t788 (.cons t797 (.cons t500 (.cons t538 (.cons t163 (.cons t625 (.cons t305 (.cons t595 (.cons t798 (.cons t651 (.cons t368 (.cons t289 (.cons t62 .nil)))))))))))))))))))))) (by decide +kernel)
  have t800 : Satisfied c 0x20001000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t691 (.cons t743 (.cons t661 (.cons t657 (.cons t795 (.cons t671 (.cons t789 (.cons t794 (.cons t665 (.cons t786 (.cons t664 (.cons t669 (.cons t788 (.cons t796 (.cons t791 (.cons t793 (.cons t784 (.cons t662 (.cons t663 (.cons t785 (.cons t799 (.cons t797 (.cons t504 (.cons t538 (.cons t528 (.cons t196 (.cons t193 (.cons t156 (.cons t138 (.cons t436 (.cons t438 (.cons t452 (.cons t505 (.cons t271 (.cons t368 (.cons t227 (.cons t78 (.cons t324 (.cons t629 (.cons t643 (.cons t23 (.cons t37 (.cons t355 (.cons t218 (.cons t316 (.cons t90 .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t801 : Satisfied c 0x20000000000000000000000000000000010000000000000010000000000 :=
    rup_sound (.cons t793 (.cons t671 (.cons t672 (.cons t669 (.cons t661 (.cons t794 (.cons t660 (.cons t795 (.cons t762 (.cons t784 (.cons t662 (.cons t663 (.cons t747 (.cons t743 (.cons t792 (.cons t676 (.cons t797 (.cons t193 (.cons t800 (.cons t401 (.cons t504 (.cons t163 (.cons t467 (.cons t13 (.cons t476 (.cons t324 (.cons t223 (.cons t535 (.cons t218 (.cons t601 (.cons t496 (.cons t413 (.cons t799 (.cons t538 (.cons t196 (.cons t156 (.cons t138 (.cons t603 (.cons t387 (.cons t81 (.cons t57 (.cons t646 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t802 : Satisfied c 0x20000000000000000000000000000000010000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t762 (.cons t795 (.cons t669 (.cons t671 (.cons t676 (.cons t792 (.cons t793 (.cons t657 (.cons t661 (.cons t789 (.cons t672 (.cons t794 (.cons t667 (.cons t796 (.cons t673 (.cons t675 (.cons t668 (.cons t787 (.cons t790 (.cons t660 (.cons t800 (.cons t797 (.cons t500 (.cons t504 (.cons t635 (.cons t576 (.cons t193 (.cons t163 (.cons t401 (.cons t467 (.cons t601 (.cons t614 (.cons t13 (.cons t366 (.cons t464 (.cons t531 (.cons t535 (.cons t435 (.cons t801 (.cons t91 (.cons t19 (.cons t628 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t803 : Satisfied c 0x20000000000100000000020000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t660 (.cons t661 (.cons t664 (.cons t747 (.cons t669 (.cons t671 (.cons t762 (.cons t673 (.cons t788 (.cons t802 (.cons t797 (.cons t500 (.cons t538 (.cons t163 (.cons t366 (.cons t531 (.cons t480 (.cons t476 (.cons t62 .nil)))))))))))))))))))) (by decide +kernel)
  have t804 : Satisfied c 0x20000000000000000000020000000000000000000000000000000000000 :=
    rup_sound (.cons t784 (.cons t794 (.cons t762 (.cons t795 (.cons t671 (.cons t676 (.cons t792 (.cons t661 (.cons t665 (.cons t791 (.cons t664 (.cons t669 (.cons t786 (.cons t796 (.cons t793 (.cons t663 (.cons t657 (.cons t660 (.cons t662 (.cons t670 (.cons t747 (.cons t672 (.cons t802 (.cons t800 (.cons t799 (.cons t797 (.cons t504 (.cons t196 (.cons t193 (.cons t163 (.cons t156 (.cons t138 (.cons t803 (.cons t15 (.cons t328 (.cons t308 (.cons t199 (.cons t280 (.cons t40 (.cons t81 (.cons t618 (.cons t303 (.cons t270 (.cons t82 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t805 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t660 (.cons t784 (.cons t670 (.cons t794 (.cons t793 (.cons t762 (.cons t795 (.cons t669 (.cons t672 (.cons t671 (.cons t676 (.cons t792 (.cons t797 (.cons t163 (.cons t193 (.cons t196 (.cons t800 (.cons t804 (.cons t517 (.cons t170 (.cons t15 .nil))))))))))))))))))))) (by decide +kernel)
  have t806 : Satisfied c 0x100000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t660 (.cons t370 .nil))) (by decide +kernel)
  have t807 : Satisfied c 0x100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t660 (.cons t374 .nil))) (by decide +kernel)
  have t808 : Satisfied c 0x1000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t661 (.cons t385 .nil))) (by decide +kernel)
  have t809 : Satisfied c 0x100000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t647 .nil)) (by decide +kernel)
  have t810 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t660 (.cons t142 .nil))) (by decide +kernel)
  have t811 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t661 (.cons t134 .nil))) (by decide +kernel)
  have t812 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t661 (.cons t176 .nil))) (by decide +kernel)
  have t813 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t805 (.cons t792 (.cons t807 (.cons t774 .nil)))) (by decide +kernel)
  have t814 : Satisfied c 0x200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t807 (.cons t676 (.cons t669 (.cons t812 (.cons t794 (.cons t670 (.cons t664 (.cons t792 (.cons t83 .nil))))))))) (by decide +kernel)
  have t815 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t811 (.cons t812 (.cons t670 (.cons t663 (.cons t664 (.cons t743 (.cons t794 (.cons t662 (.cons t79 .nil))))))))) (by decide +kernel)
  have t816 : Satisfied c 0x10000000000000000000000000000000000000 :=
    rup_sound (.cons t812 (.cons t805 (.cons t807 (.cons t776 .nil)))) (by decide +kernel)
  have t817 : Satisfied c 0x1000000000000000000000000000000000 :=
    rup_sound (.cons t814 (.cons t660 (.cons t551 .nil))) (by decide +kernel)
  have t818 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons t814 (.cons t784 (.cons t105 .nil))) (by decide +kernel)
  have t819 : Satisfied c 0x1000000000000000000000000000000000000000 :=
    rup_sound (.cons t815 (.cons t661 (.cons t392 .nil))) (by decide +kernel)
  have t820 : Satisfied c 0x0 :=
    rup_sound (.cons t818 (.cons t819 (.cons t806 (.cons t794 (.cons t789 (.cons t810 (.cons t809 (.cons t816 (.cons t817 (.cons t793 (.cons t791 (.cons t671 (.cons t669 (.cons t807 (.cons t808 (.cons t813 (.cons t795 (.cons t23 .nil)))))))))))))))))) (by decide +kernel)
  exact empty_unsat t820

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem edge277 {c : Nat → Bool} (hav : Avoid c) (hs : Symmetric c)
    (he : c 277 = true) (ht : ∀ j : Nat, 277 < j → j < 279 → c j = false)
    (h126 : c 126 = true) (h128 : c 128 = true) : False := by
  have input (code) (hc) := folded_sat hav hs (code := code) hc
  have t1 := input 1164 (by decide +kernel)
  have t2 := input 1170 (by decide +kernel)
  have t3 := input 1178 (by decide +kernel)
  have t4 := input 1198 (by decide +kernel)
  have t5 := input 1200 (by decide +kernel)
  have t6 := input 1208 (by decide +kernel)
  have t7 := input 1212 (by decide +kernel)
  have t8 := input 1216 (by decide +kernel)
  have t9 := input 1218 (by decide +kernel)
  have t10 := input 1220 (by decide +kernel)
  have t11 := input 1222 (by decide +kernel)
  have t12 := input 1224 (by decide +kernel)
  have t13 := input 1226 (by decide +kernel)
  have t14 := input 1228 (by decide +kernel)
  have t15 := input 1240 (by decide +kernel)
  have t16 := input 1242 (by decide +kernel)
  have t17 := input 2116 (by decide +kernel)
  have t18 := input 2120 (by decide +kernel)
  have t19 := input 2124 (by decide +kernel)
  have t20 := input 2146 (by decide +kernel)
  have t21 := input 2166 (by decide +kernel)
  have t22 := input 2174 (by decide +kernel)
  have t23 := input 2186 (by decide +kernel)
  have t24 := input 2188 (by decide +kernel)
  have t25 := input 2192 (by decide +kernel)
  have t26 := input 2196 (by decide +kernel)
  have t27 := input 2216 (by decide +kernel)
  have t28 := input 2224 (by decide +kernel)
  have t29 := input 2228 (by decide +kernel)
  have t30 := input 2232 (by decide +kernel)
  have t31 := input 3204 (by decide +kernel)
  have t32 := input 3220 (by decide +kernel)
  have t33 := input 3226 (by decide +kernel)
  have t34 := input 4128 (by decide +kernel)
  have t35 := input 4154 (by decide +kernel)
  have t36 := input 4202 (by decide +kernel)
  have t37 := input 4204 (by decide +kernel)
  have t38 := input 4212 (by decide +kernel)
  have t39 := input 4216 (by decide +kernel)
  have t40 := input 4218 (by decide +kernel)
  have t41 := input 4226 (by decide +kernel)
  have t42 := input 5182 (by decide +kernel)
  have t43 := input 5202 (by decide +kernel)
  have t44 := input 5230 (by decide +kernel)
  have t45 := input 5250 (by decide +kernel)
  have t46 := input 5254 (by decide +kernel)
  have t47 := input 6192 (by decide +kernel)
  have t48 := input 6198 (by decide +kernel)
  have t49 := input 6274 (by decide +kernel)
  have t50 := input 6286 (by decide +kernel)
  have t51 := input 6298 (by decide +kernel)
  have t52 := input 6310 (by decide +kernel)
  have t53 := input 6318 (by decide +kernel)
  have t54 := input 7220 (by decide +kernel)
  have t55 := input 7260 (by decide +kernel)
  have t56 := input 7282 (by decide +kernel)
  have t57 := input 7288 (by decide +kernel)
  have t58 := input 7296 (by decide +kernel)
  have t59 := input 7316 (by decide +kernel)
  have t60 := input 7324 (by decide +kernel)
  have t61 := input 7330 (by decide +kernel)
  have t62 := input 8248 (by decide +kernel)
  have t63 := input 8264 (by decide +kernel)
  have t64 := input 8276 (by decide +kernel)
  have t65 := input 8280 (by decide +kernel)
  have t66 := input 8292 (by decide +kernel)
  have t67 := input 8296 (by decide +kernel)
  have t68 := input 8308 (by decide +kernel)
  have t69 := input 8312 (by decide +kernel)
  have t70 := input 8324 (by decide +kernel)
  have t71 := input 8328 (by decide +kernel)
  have t72 := input 8340 (by decide +kernel)
  have t73 := input 9280 (by decide +kernel)
  have t74 := input 9298 (by decide +kernel)
  have t75 := input 9316 (by decide +kernel)
  have t76 := input 9334 (by decide +kernel)
  have t77 := input 9348 (by decide +kernel)
  have t78 := input 10266 (by decide +kernel)
  have t79 := input 10286 (by decide +kernel)
  have t80 := input 10294 (by decide +kernel)
  have t81 := input 10330 (by decide +kernel)
  have t82 := input 10342 (by decide +kernel)
  have t83 := input 10354 (by decide +kernel)
  have t84 := input 11270 (by decide +kernel)
  have t85 := input 11308 (by decide +kernel)
  have t86 := input 11314 (by decide +kernel)
  have t87 := input 11354 (by decide +kernel)
  have t88 := input 12288 (by decide +kernel)
  have t89 := input 13368 (by decide +kernel)
  have t90 := input 13376 (by decide +kernel)
  have t91 := input 14344 (by decide +kernel)
  have t92 := input 16388 (by decide +kernel)
  have t93 := input 17408 (by decide +kernel)
  have t94 := input 17412 (by decide +kernel)
  have t95 := input 4278 (by decide +kernel)
  have t96 := input 7278 (by decide +kernel)
  have t97 := input 2282 (by decide +kernel)
  have t98 := input 4286 (by decide +kernel)
  have t99 := input 10288 (by decide +kernel)
  have t100 := input 1282 (by decide +kernel)
  have t101 := input 2286 (by decide +kernel)
  have t102 := input 3290 (by decide +kernel)
  have t103 := input 4290 (by decide +kernel)
  have t104 := input 4294 (by decide +kernel)
  have t105 := input 9314 (by decide +kernel)
  have t106 := input 12326 (by decide +kernel)
  have t107 := input 1284 (by decide +kernel)
  have t108 := input 2290 (by decide +kernel)
  have t109 := input 3296 (by decide +kernel)
  have t110 := input 4298 (by decide +kernel)
  have t111 := input 4302 (by decide +kernel)
  have t112 := input 5308 (by decide +kernel)
  have t113 := input 7320 (by decide +kernel)
  have t114 := input 9332 (by decide +kernel)
  have t115 := input 10328 (by decide +kernel)
  have t116 := input 12350 (by decide +kernel)
  have t117 := input 14348 (by decide +kernel)
  have t118 := input 15368 (by decide +kernel)
  have t119 := input 1286 (by decide +kernel)
  have t120 := input 2294 (by decide +kernel)
  have t121 := input 3302 (by decide +kernel)
  have t122 := input 4306 (by decide +kernel)
  have t123 := input 4310 (by decide +kernel)
  have t124 := input 5318 (by decide +kernel)
  have t125 := input 6320 (by decide +kernel)
  have t126 := input 6326 (by decide +kernel)
  have t127 := input 7334 (by decide +kernel)
  have t128 := input 8334 (by decide +kernel)
  have t129 := input 8342 (by decide +kernel)
  have t130 := input 9350 (by decide +kernel)
  have t131 := input 10348 (by decide +kernel)
  have t132 := input 10358 (by decide +kernel)
  have t133 := input 12362 (by decide +kernel)
  have t134 := input 12374 (by decide +kernel)
  have t135 := input 14376 (by decide +kernel)
  have t136 := input 14390 (by decide +kernel)
  have t137 := input 15398 (by decide +kernel)
  have t138 := input 16406 (by decide +kernel)
  have t139 := input 17414 (by decide +kernel)
  have t140 := input 1173 (by decide +kernel)
  have t141 := input 1191 (by decide +kernel)
  have t142 := input 1219 (by decide +kernel)
  have t143 := input 1239 (by decide +kernel)
  have t144 := input 1251 (by decide +kernel)
  have t145 := input 1253 (by decide +kernel)
  have t146 := input 1255 (by decide +kernel)
  have t147 := input 1277 (by decide +kernel)
  have t148 := input 1287 (by decide +kernel)
  have t149 := input 1289 (by decide +kernel)
  have t150 := input 1295 (by decide +kernel)
  have t151 := input 2193 (by decide +kernel)
  have t152 := input 2225 (by decide +kernel)
  have t153 := input 2229 (by decide +kernel)
  have t154 := input 2233 (by decide +kernel)
  have t155 := input 2239 (by decide +kernel)
  have t156 := input 2247 (by decide +kernel)
  have t157 := input 2251 (by decide +kernel)
  have t158 := input 2255 (by decide +kernel)
  have t159 := input 2263 (by decide +kernel)
  have t160 := input 2271 (by decide +kernel)
  have t161 := input 2275 (by decide +kernel)
  have t162 := input 2277 (by decide +kernel)
  have t163 := input 2281 (by decide +kernel)
  have t164 := input 2283 (by decide +kernel)
  have t165 := input 2287 (by decide +kernel)
  have t166 := input 2291 (by decide +kernel)
  have t167 := input 2297 (by decide +kernel)
  have t168 := input 2301 (by decide +kernel)
  have t169 := input 2307 (by decide +kernel)
  have t170 := input 2311 (by decide +kernel)
  have t171 := input 3215 (by decide +kernel)
  have t172 := input 3291 (by decide +kernel)
  have t173 := input 3297 (by decide +kernel)
  have t174 := input 3317 (by decide +kernel)
  have t175 := input 3319 (by decide +kernel)
  have t176 := input 3323 (by decide +kernel)
  have t177 := input 3325 (by decide +kernel)
  have t178 := input 3329 (by decide +kernel)
  have t179 := input 4265 (by decide +kernel)
  have t180 := input 4273 (by decide +kernel)
  have t181 := input 4277 (by decide +kernel)
  have t182 := input 4303 (by decide +kernel)
  have t183 := input 4319 (by decide +kernel)
  have t184 := input 4327 (by decide +kernel)
  have t185 := input 4333 (by decide +kernel)
  have t186 := input 4339 (by decide +kernel)
  have t187 := input 4347 (by decide +kernel)
  have t188 := input 4353 (by decide +kernel)
  have t189 := input 5123 (by decide +kernel)
  have t190 := input 5229 (by decide +kernel)
  have t191 := input 5253 (by decide +kernel)
  have t192 := input 5295 (by decide +kernel)
  have t193 := input 5353 (by decide +kernel)
  have t194 := input 5357 (by decide +kernel)
  have t195 := input 5363 (by decide +kernel)
  have t196 := input 5367 (by decide +kernel)
  have t197 := input 5373 (by decide +kernel)
  have t198 := input 6343 (by decide +kernel)
  have t199 := input 6351 (by decide +kernel)
  have t200 := input 6363 (by decide +kernel)
  have t201 := input 6373 (by decide +kernel)
  have t202 := input 6385 (by decide +kernel)
  have t203 := input 6389 (by decide +kernel)
  have t204 := input 7339 (by decide +kernel)
  have t205 := input 7343 (by decide +kernel)
  have t206 := input 7391 (by decide +kernel)
  have t207 := input 7393 (by decide +kernel)
  have t208 := input 7397 (by decide +kernel)
  have t209 := input 7407 (by decide +kernel)
  have t210 := input 7411 (by decide +kernel)
  have t211 := input 7425 (by decide +kernel)
  have t212 := input 8345 (by decide +kernel)
  have t213 := input 8375 (by decide +kernel)
  have t214 := input 8383 (by decide +kernel)
  have t215 := input 8391 (by decide +kernel)
  have t216 := input 8411 (by decide +kernel)
  have t217 := input 8413 (by decide +kernel)
  have t218 := input 8417 (by decide +kernel)
  have t219 := input 8419 (by decide +kernel)
  have t220 := input 8427 (by decide +kernel)
  have t221 := input 8429 (by decide +kernel)
  have t222 := input 8433 (by decide +kernel)
  have t223 := input 8445 (by decide +kernel)
  have t224 := input 9365 (by decide +kernel)
  have t225 := input 9375 (by decide +kernel)
  have t226 := input 9387 (by decide +kernel)
  have t227 := input 9409 (by decide +kernel)
  have t228 := input 9433 (by decide +kernel)
  have t229 := input 9437 (by decide +kernel)
  have t230 := input 9451 (by decide +kernel)
  have t231 := input 9455 (by decide +kernel)
  have t232 := input 9469 (by decide +kernel)
  have t233 := input 9473 (by decide +kernel)
  have t234 := input 10389 (by decide +kernel)
  have t235 := input 10393 (by decide +kernel)
  have t236 := input 10403 (by decide +kernel)
  have t237 := input 10415 (by decide +kernel)
  have t238 := input 10431 (by decide +kernel)
  have t239 := input 10443 (by decide +kernel)
  have t240 := input 10447 (by decide +kernel)
  have t241 := input 10451 (by decide +kernel)
  have t242 := input 10457 (by decide +kernel)
  have t243 := input 10459 (by decide +kernel)
  have t244 := input 10463 (by decide +kernel)
  have t245 := input 10471 (by decide +kernel)
  have t246 := input 10473 (by decide +kernel)
  have t247 := input 10491 (by decide +kernel)
  have t248 := input 11489 (by decide +kernel)
  have t249 := input 11495 (by decide +kernel)
  have t250 := input 12417 (by decide +kernel)
  have t251 := input 12431 (by decide +kernel)
  have t252 := input 12447 (by decide +kernel)
  have t253 := input 12471 (by decide +kernel)
  have t254 := input 12483 (by decide +kernel)
  have t255 := input 12487 (by decide +kernel)
  have t256 := input 12541 (by decide +kernel)
  have t257 := input 13529 (by decide +kernel)
  have t258 := input 14423 (by decide +kernel)
  have t259 := input 14445 (by decide +kernel)
  have t260 := input 14503 (by decide +kernel)
  have t261 := input 14519 (by decide +kernel)
  have t262 := input 14527 (by decide +kernel)
  have t263 := input 14531 (by decide +kernel)
  have t264 := input 14533 (by decide +kernel)
  have t265 := input 14539 (by decide +kernel)
  have t266 := input 14543 (by decide +kernel)
  have t267 := input 14555 (by decide +kernel)
  have t268 := input 14565 (by decide +kernel)
  have t269 := input 14567 (by decide +kernel)
  have t270 := input 14571 (by decide +kernel)
  have t271 := input 14581 (by decide +kernel)
  have t272 := input 15449 (by decide +kernel)
  have t273 := input 15489 (by decide +kernel)
  have t274 := input 15495 (by decide +kernel)
  have t275 := input 15519 (by decide +kernel)
  have t276 := input 15553 (by decide +kernel)
  have t277 := input 15557 (by decide +kernel)
  have t278 := input 15559 (by decide +kernel)
  have t279 := input 15563 (by decide +kernel)
  have t280 := input 15567 (by decide +kernel)
  have t281 := input 15583 (by decide +kernel)
  have t282 := input 15587 (by decide +kernel)
  have t283 := input 15589 (by decide +kernel)
  have t284 := input 15601 (by decide +kernel)
  have t285 := input 15605 (by decide +kernel)
  have t286 := input 16505 (by decide +kernel)
  have t287 := input 16511 (by decide +kernel)
  have t288 := input 16537 (by decide +kernel)
  have t289 := input 16551 (by decide +kernel)
  have t290 := input 16573 (by decide +kernel)
  have t291 := input 16577 (by decide +kernel)
  have t292 := input 16579 (by decide +kernel)
  have t293 := input 16587 (by decide +kernel)
  have t294 := input 16595 (by decide +kernel)
  have t295 := input 16603 (by decide +kernel)
  have t296 := input 16605 (by decide +kernel)
  have t297 := input 16609 (by decide +kernel)
  have t298 := input 16611 (by decide +kernel)
  have t299 := input 16621 (by decide +kernel)
  have t300 := input 16627 (by decide +kernel)
  have t301 := input 17517 (by decide +kernel)
  have t302 := input 17539 (by decide +kernel)
  have t303 := input 17547 (by decide +kernel)
  have t304 := input 17593 (by decide +kernel)
  have t305 := input 17597 (by decide +kernel)
  have t306 := input 17599 (by decide +kernel)
  have t307 := input 17603 (by decide +kernel)
  have t308 := input 17605 (by decide +kernel)
  have t309 := input 17625 (by decide +kernel)
  have t310 := input 17627 (by decide +kernel)
  have t311 := input 17631 (by decide +kernel)
  have t312 := input 17641 (by decide +kernel)
  have t313 := input 17645 (by decide +kernel)
  have t314 := input 17647 (by decide +kernel)
  have t315 := input 18585 (by decide +kernel)
  have t316 := input 18591 (by decide +kernel)
  have t317 := input 18613 (by decide +kernel)
  have t318 := input 18617 (by decide +kernel)
  have t319 := input 18623 (by decide +kernel)
  have t320 := input 18627 (by decide +kernel)
  have t321 := input 18649 (by decide +kernel)
  have t322 := input 18655 (by decide +kernel)
  have t323 := input 18661 (by decide +kernel)
  have t324 := input 18665 (by decide +kernel)
  have t325 := input 19611 (by decide +kernel)
  have t326 := input 19615 (by decide +kernel)
  have t327 := input 19633 (by decide +kernel)
  have t328 := input 19637 (by decide +kernel)
  have t329 := input 19645 (by decide +kernel)
  have t330 := input 19649 (by decide +kernel)
  have t331 := input 19655 (by decide +kernel)
  have t332 := input 19671 (by decide +kernel)
  have t333 := input 19675 (by decide +kernel)
  have t334 := input 19681 (by decide +kernel)
  have t335 := input 19685 (by decide +kernel)
  have t336 := input 19687 (by decide +kernel)
  have t337 := input 19691 (by decide +kernel)
  have t338 := input 20589 (by decide +kernel)
  have t339 := input 20629 (by decide +kernel)
  have t340 := input 20633 (by decide +kernel)
  have t341 := input 20637 (by decide +kernel)
  have t342 := input 20647 (by decide +kernel)
  have t343 := input 20657 (by decide +kernel)
  have t344 := input 20663 (by decide +kernel)
  have t345 := input 20669 (by decide +kernel)
  have t346 := input 20671 (by decide +kernel)
  have t347 := input 20683 (by decide +kernel)
  have t348 := input 20687 (by decide +kernel)
  have t349 := input 20705 (by decide +kernel)
  have t350 := input 20707 (by decide +kernel)
  have t351 := input 20715 (by decide +kernel)
  have t352 := input 21615 (by decide +kernel)
  have t353 := input 21639 (by decide +kernel)
  have t354 := input 21651 (by decide +kernel)
  have t355 := input 21673 (by decide +kernel)
  have t356 := input 21677 (by decide +kernel)
  have t357 := input 21687 (by decide +kernel)
  have t358 := input 21689 (by decide +kernel)
  have t359 := input 21693 (by decide +kernel)
  have t360 := input 21715 (by decide +kernel)
  have t361 := input 21719 (by decide +kernel)
  have t362 := input 21721 (by decide +kernel)
  have t363 := input 21725 (by decide +kernel)
  have t364 := input 21727 (by decide +kernel)
  have t365 := input 21735 (by decide +kernel)
  have t366 := input 23659 (by decide +kernel)
  have t367 := input 23691 (by decide +kernel)
  have t368 := input 23713 (by decide +kernel)
  have t369 := input 23725 (by decide +kernel)
  have t370 := input 23729 (by decide +kernel)
  have t371 := input 23743 (by decide +kernel)
  have t372 := input 23749 (by decide +kernel)
  have t373 := input 23751 (by decide +kernel)
  have t374 := input 23759 (by decide +kernel)
  have t375 := input 23771 (by decide +kernel)
  have t376 := input 23775 (by decide +kernel)
  have t377 := input 23779 (by decide +kernel)
  have t378 := input 23781 (by decide +kernel)
  have t379 := input 24679 (by decide +kernel)
  have t380 := input 24753 (by decide +kernel)
  have t381 := input 24765 (by decide +kernel)
  have t382 := input 24781 (by decide +kernel)
  have t383 := input 24785 (by decide +kernel)
  have t384 := input 24799 (by decide +kernel)
  have t385 := input 24801 (by decide +kernel)
  have t386 := input 25689 (by decide +kernel)
  have t387 := input 25739 (by decide +kernel)
  have t388 := input 25753 (by decide +kernel)
  have t389 := input 25757 (by decide +kernel)
  have t390 := input 25767 (by decide +kernel)
  have t391 := input 25773 (by decide +kernel)
  have t392 := input 25789 (by decide +kernel)
  have t393 := input 25793 (by decide +kernel)
  have t394 := input 25807 (by decide +kernel)
  have t395 := input 25815 (by decide +kernel)
  have t396 := input 25823 (by decide +kernel)
  have t397 := input 27771 (by decide +kernel)
  have t398 := input 27777 (by decide +kernel)
  have t399 := input 27783 (by decide +kernel)
  have t400 := input 27793 (by decide +kernel)
  have t401 := input 27797 (by decide +kernel)
  have t402 := input 27813 (by decide +kernel)
  have t403 := input 27825 (by decide +kernel)
  have t404 := input 27831 (by decide +kernel)
  have t405 := input 27833 (by decide +kernel)
  have t406 := input 27841 (by decide +kernel)
  have t407 := input 27845 (by decide +kernel)
  have t408 := input 27847 (by decide +kernel)
  have t409 := input 27851 (by decide +kernel)
  have t410 := input 27859 (by decide +kernel)
  have t411 := input 27867 (by decide +kernel)
  have t412 := input 28755 (by decide +kernel)
  have t413 := input 28759 (by decide +kernel)
  have t414 := input 28791 (by decide +kernel)
  have t415 := input 28823 (by decide +kernel)
  have t416 := input 28827 (by decide +kernel)
  have t417 := input 28847 (by decide +kernel)
  have t418 := input 28855 (by decide +kernel)
  have t419 := input 28861 (by decide +kernel)
  have t420 := input 28879 (by decide +kernel)
  have t421 := input 28883 (by decide +kernel)
  have t422 := input 28887 (by decide +kernel)
  have t423 := input 28891 (by decide +kernel)
  have t424 := input 29699 (by decide +kernel)
  have t425 := input 29805 (by decide +kernel)
  have t426 := input 29819 (by decide +kernel)
  have t427 := input 29833 (by decide +kernel)
  have t428 := input 29837 (by decide +kernel)
  have t429 := input 29867 (by decide +kernel)
  have t430 := input 29869 (by decide +kernel)
  have t431 := input 29873 (by decide +kernel)
  have t432 := input 29875 (by decide +kernel)
  have t433 := input 29881 (by decide +kernel)
  have t434 := input 29885 (by decide +kernel)
  have t435 := input 29891 (by decide +kernel)
  have t436 := input 29895 (by decide +kernel)
  have t437 := input 29907 (by decide +kernel)
  have t438 := input 29911 (by decide +kernel)
  have t439 := input 30749 (by decide +kernel)
  have t440 := input 30831 (by decide +kernel)
  have t441 := input 30853 (by decide +kernel)
  have t442 := input 30857 (by decide +kernel)
  have t443 := input 30859 (by decide +kernel)
  have t444 := input 30875 (by decide +kernel)
  have t445 := input 30891 (by decide +kernel)
  have t446 := input 30905 (by decide +kernel)
  have t447 := input 30919 (by decide +kernel)
  have t448 := input 30923 (by decide +kernel)
  have t449 := input 30927 (by decide +kernel)
  have t450 := input 31873 (by decide +kernel)
  have t451 := input 31877 (by decide +kernel)
  have t452 := input 31893 (by decide +kernel)
  have t453 := input 31905 (by decide +kernel)
  have t454 := input 31907 (by decide +kernel)
  have t455 := input 31913 (by decide +kernel)
  have t456 := input 31915 (by decide +kernel)
  have t457 := input 31919 (by decide +kernel)
  have t458 := input 31921 (by decide +kernel)
  have t459 := input 31925 (by decide +kernel)
  have t460 := input 31935 (by decide +kernel)
  have t461 := input 31939 (by decide +kernel)
  have t462 := input 31941 (by decide +kernel)
  have t463 := input 31947 (by decide +kernel)
  have t464 := input 31955 (by decide +kernel)
  have t465 := input 32843 (by decide +kernel)
  have t466 := input 32857 (by decide +kernel)
  have t467 := input 32893 (by decide +kernel)
  have t468 := input 32903 (by decide +kernel)
  have t469 := input 32911 (by decide +kernel)
  have t470 := input 32923 (by decide +kernel)
  have t471 := input 32941 (by decide +kernel)
  have t472 := input 32945 (by decide +kernel)
  have t473 := input 32957 (by decide +kernel)
  have t474 := input 32961 (by decide +kernel)
  have t475 := input 32963 (by decide +kernel)
  have t476 := input 32975 (by decide +kernel)
  have t477 := input 32979 (by decide +kernel)
  have t478 := input 33815 (by decide +kernel)
  have t479 := input 33917 (by decide +kernel)
  have t480 := input 33925 (by decide +kernel)
  have t481 := input 33945 (by decide +kernel)
  have t482 := input 33951 (by decide +kernel)
  have t483 := input 33965 (by decide +kernel)
  have t484 := input 33983 (by decide +kernel)
  have t485 := input 33989 (by decide +kernel)
  have t486 := input 33999 (by decide +kernel)
  have t487 := input 34857 (by decide +kernel)
  have t488 := input 34923 (by decide +kernel)
  have t489 := input 34937 (by decide +kernel)
  have t490 := input 34947 (by decide +kernel)
  have t491 := input 34963 (by decide +kernel)
  have t492 := input 34965 (by decide +kernel)
  have t493 := input 34975 (by decide +kernel)
  have t494 := input 34979 (by decide +kernel)
  have t495 := input 34985 (by decide +kernel)
  have t496 := input 34987 (by decide +kernel)
  have t497 := input 34991 (by decide +kernel)
  have t498 := input 34995 (by decide +kernel)
  have t499 := input 35001 (by decide +kernel)
  have t500 := input 35005 (by decide +kernel)
  have t501 := input 35007 (by decide +kernel)
  have t502 := input 35011 (by decide +kernel)
  have t503 := input 35023 (by decide +kernel)
  have t504 := input 35843 (by decide +kernel)
  have t505 := input 35959 (by decide +kernel)
  have t506 := input 35993 (by decide +kernel)
  have t507 := input 36001 (by decide +kernel)
  have t508 := input 36021 (by decide +kernel)
  have t509 := input 36023 (by decide +kernel)
  have t510 := input 36951 (by decide +kernel)
  have t511 := input 36973 (by decide +kernel)
  have t512 := input 36977 (by decide +kernel)
  have t513 := input 37015 (by decide +kernel)
  have t514 := input 37021 (by decide +kernel)
  have t515 := input 37025 (by decide +kernel)
  have t516 := input 37031 (by decide +kernel)
  have t517 := input 37045 (by decide +kernel)
  have t518 := input 37049 (by decide +kernel)
  have t519 := input 37055 (by decide +kernel)
  have t520 := input 38013 (by decide +kernel)
  have t521 := input 38041 (by decide +kernel)
  have t522 := input 38045 (by decide +kernel)
  have t523 := input 38067 (by decide +kernel)
  have t524 := input 38071 (by decide +kernel)
  have t525 := input 38073 (by decide +kernel)
  have t526 := input 38079 (by decide +kernel)
  have t527 := input 38087 (by decide +kernel)
  have t528 := input 38945 (by decide +kernel)
  have t529 := input 38995 (by decide +kernel)
  have t530 := input 39013 (by decide +kernel)
  have t531 := input 39017 (by decide +kernel)
  have t532 := input 39025 (by decide +kernel)
  have t533 := input 39031 (by decide +kernel)
  have t534 := input 39047 (by decide +kernel)
  have t535 := input 39059 (by decide +kernel)
  have t536 := input 39061 (by decide +kernel)
  have t537 := input 39065 (by decide +kernel)
  have t538 := input 39071 (by decide +kernel)
  have t539 := input 39075 (by decide +kernel)
  have t540 := input 39079 (by decide +kernel)
  have t541 := input 39087 (by decide +kernel)
  have t542 := input 39089 (by decide +kernel)
  have t543 := input 39093 (by decide +kernel)
  have t544 := input 39095 (by decide +kernel)
  have t545 := input 39101 (by decide +kernel)
  have t546 := input 39107 (by decide +kernel)
  have t547 := input 39111 (by decide +kernel)
  have t548 := input 40011 (by decide +kernel)
  have t549 := input 40037 (by decide +kernel)
  have t550 := input 40047 (by decide +kernel)
  have t551 := input 40065 (by decide +kernel)
  have t552 := input 40081 (by decide +kernel)
  have t553 := input 40085 (by decide +kernel)
  have t554 := input 40111 (by decide +kernel)
  have t555 := input 40115 (by decide +kernel)
  have t556 := input 41033 (by decide +kernel)
  have t557 := input 41035 (by decide +kernel)
  have t558 := input 41057 (by decide +kernel)
  have t559 := input 41069 (by decide +kernel)
  have t560 := input 41087 (by decide +kernel)
  have t561 := input 41091 (by decide +kernel)
  have t562 := input 41095 (by decide +kernel)
  have t563 := input 41131 (by decide +kernel)
  have t564 := input 41133 (by decide +kernel)
  have t565 := input 41137 (by decide +kernel)
  have t566 := input 41143 (by decide +kernel)
  have t567 := input 41151 (by decide +kernel)
  have t568 := input 42051 (by decide +kernel)
  have t569 := input 42071 (by decide +kernel)
  have t570 := input 42091 (by decide +kernel)
  have t571 := input 42093 (by decide +kernel)
  have t572 := input 42121 (by decide +kernel)
  have t573 := input 42125 (by decide +kernel)
  have t574 := input 42153 (by decide +kernel)
  have t575 := input 42155 (by decide +kernel)
  have t576 := input 42159 (by decide +kernel)
  have t577 := input 42175 (by decide +kernel)
  have t578 := input 43011 (by decide +kernel)
  have t579 := input 43109 (by decide +kernel)
  have t580 := input 43131 (by decide +kernel)
  have t581 := input 43141 (by decide +kernel)
  have t582 := input 43151 (by decide +kernel)
  have t583 := input 43177 (by decide +kernel)
  have t584 := input 43181 (by decide +kernel)
  have t585 := input 43191 (by decide +kernel)
  have t586 := input 43199 (by decide +kernel)
  have t587 := input 44035 (by decide +kernel)
  have t588 := input 44055 (by decide +kernel)
  have t589 := input 44113 (by decide +kernel)
  have t590 := input 44117 (by decide +kernel)
  have t591 := input 44165 (by decide +kernel)
  have t592 := input 44199 (by decide +kernel)
  have t593 := input 44203 (by decide +kernel)
  have t594 := input 45079 (by decide +kernel)
  have t595 := input 45139 (by decide +kernel)
  have t596 := input 45145 (by decide +kernel)
  have t597 := input 45153 (by decide +kernel)
  have t598 := input 45163 (by decide +kernel)
  have t599 := input 45167 (by decide +kernel)
  have t600 := input 45175 (by decide +kernel)
  have t601 := input 45185 (by decide +kernel)
  have t602 := input 45191 (by decide +kernel)
  have t603 := input 45199 (by decide +kernel)
  have t604 := input 45201 (by decide +kernel)
  have t605 := input 45207 (by decide +kernel)
  have t606 := input 45219 (by decide +kernel)
  have t607 := input 45227 (by decide +kernel)
  have t608 := input 45231 (by decide +kernel)
  have t609 := input 45239 (by decide +kernel)
  have t610 := input 45241 (by decide +kernel)
  have t611 := input 46167 (by decide +kernel)
  have t612 := input 46201 (by decide +kernel)
  have t613 := input 46243 (by decide +kernel)
  have t614 := input 46247 (by decide +kernel)
  have t615 := input 46263 (by decide +kernel)
  have t616 := input 47127 (by decide +kernel)
  have t617 := input 47177 (by decide +kernel)
  have t618 := input 47185 (by decide +kernel)
  have t619 := input 47207 (by decide +kernel)
  have t620 := input 47211 (by decide +kernel)
  have t621 := input 47215 (by decide +kernel)
  have t622 := input 47235 (by decide +kernel)
  have t623 := input 47243 (by decide +kernel)
  have t624 := input 47247 (by decide +kernel)
  have t625 := input 47255 (by decide +kernel)
  have t626 := input 47263 (by decide +kernel)
  have t627 := input 47275 (by decide +kernel)
  have t628 := input 47279 (by decide +kernel)
  have t629 := input 47281 (by decide +kernel)
  have t630 := input 47283 (by decide +kernel)
  have t631 := input 47285 (by decide +kernel)
  have t632 := input 48193 (by decide +kernel)
  have t633 := input 48233 (by decide +kernel)
  have t634 := input 48241 (by decide +kernel)
  have t635 := input 48271 (by decide +kernel)
  have t636 := input 48287 (by decide +kernel)
  have t637 := input 48291 (by decide +kernel)
  have t638 := input 48299 (by decide +kernel)
  have t639 := input 48303 (by decide +kernel)
  have t640 := input 49155 (by decide +kernel)
  have t641 := input 49323 (by decide +kernel)
  have t642 := input 50179 (by decide +kernel)
  have t643 := input 50267 (by decide +kernel)
  have t644 := input 50285 (by decide +kernel)
  have t645 := input 50311 (by decide +kernel)
  have t646 := input 50315 (by decide +kernel)
  have t647 := input 50331 (by decide +kernel)
  have t648 := input 50335 (by decide +kernel)
  have t649 := input 50349 (by decide +kernel)
  have t650 := input 51253 (by decide +kernel)
  have t651 := input 51285 (by decide +kernel)
  have t652 := input 51289 (by decide +kernel)
  have t653 := input 51315 (by decide +kernel)
  have t654 := input 51319 (by decide +kernel)
  have t655 := input 51325 (by decide +kernel)
  have t656 := input 51339 (by decide +kernel)
  have t657 := input 51343 (by decide +kernel)
  have t658 := input 51359 (by decide +kernel)
  have t659 := input 51367 (by decide +kernel)
  have t660 := input 51369 (by decide +kernel)
  have t661 := input 51373 (by decide +kernel)
  have t662 := input 52247 (by decide +kernel)
  have t663 := input 52273 (by decide +kernel)
  have t664 := input 52287 (by decide +kernel)
  have t665 := input 52307 (by decide +kernel)
  have t666 := input 52311 (by decide +kernel)
  have t667 := input 52319 (by decide +kernel)
  have t668 := input 52321 (by decide +kernel)
  have t669 := input 52325 (by decide +kernel)
  have t670 := input 52341 (by decide +kernel)
  have t671 := input 52345 (by decide +kernel)
  have t672 := input 52353 (by decide +kernel)
  have t673 := input 52355 (by decide +kernel)
  have t674 := input 52359 (by decide +kernel)
  have t675 := input 52379 (by decide +kernel)
  have t676 := input 52395 (by decide +kernel)
  have t677 := input 53293 (by decide +kernel)
  have t678 := input 53297 (by decide +kernel)
  have t679 := input 53329 (by decide +kernel)
  have t680 := input 53333 (by decide +kernel)
  have t681 := input 53339 (by decide +kernel)
  have t682 := input 53401 (by decide +kernel)
  have t683 := input 54275 (by decide +kernel)
  have t684 := input 54365 (by decide +kernel)
  have t685 := input 54423 (by decide +kernel)
  have t686 := input 54425 (by decide +kernel)
  have t687 := input 55299 (by decide +kernel)
  have t688 := input 55337 (by decide +kernel)
  have t689 := input 55363 (by decide +kernel)
  have t690 := input 55385 (by decide +kernel)
  have t691 := input 55427 (by decide +kernel)
  have t692 := input 55445 (by decide +kernel)
  have t693 := input 55463 (by decide +kernel)
  have t694 := input 56359 (by decide +kernel)
  have t695 := input 56399 (by decide +kernel)
  have t696 := input 56405 (by decide +kernel)
  have t697 := input 56427 (by decide +kernel)
  have t698 := input 56463 (by decide +kernel)
  have t699 := input 56469 (by decide +kernel)
  have t700 := input 57421 (by decide +kernel)
  have t701 := input 57479 (by decide +kernel)
  have t702 := input 57489 (by decide +kernel)
  have t703 := input 58371 (by decide +kernel)
  have t704 := input 58461 (by decide +kernel)
  have t705 := input 58491 (by decide +kernel)
  have t706 := input 58507 (by decide +kernel)
  have t707 := input 58521 (by decide +kernel)
  have t708 := input 58523 (by decide +kernel)
  have t709 := input 58529 (by decide +kernel)
  have t710 := input 59395 (by decide +kernel)
  have t711 := input 59461 (by decide +kernel)
  have t712 := input 59465 (by decide +kernel)
  have t713 := input 59487 (by decide +kernel)
  have t714 := input 59493 (by decide +kernel)
  have t715 := input 59501 (by decide +kernel)
  have t716 := input 59507 (by decide +kernel)
  have t717 := input 59527 (by decide +kernel)
  have t718 := input 59529 (by decide +kernel)
  have t719 := input 59533 (by decide +kernel)
  have t720 := input 59535 (by decide +kernel)
  have t721 := input 59541 (by decide +kernel)
  have t722 := input 59543 (by decide +kernel)
  have t723 := input 60419 (by decide +kernel)
  have t724 := input 60549 (by decide +kernel)
  have t725 := input 60565 (by decide +kernel)
  have t726 := input 61443 (by decide +kernel)
  have t727 := input 61505 (by decide +kernel)
  have t728 := input 61573 (by decide +kernel)
  have t729 := input 61577 (by decide +kernel)
  have t730 := input 62467 (by decide +kernel)
  have t731 := input 62559 (by decide +kernel)
  have t732 := input 62579 (by decide +kernel)
  have t733 := input 62599 (by decide +kernel)
  have t734 := input 63513 (by decide +kernel)
  have t735 := input 63529 (by decide +kernel)
  have t736 := input 63545 (by decide +kernel)
  have t737 := input 63571 (by decide +kernel)
  have t738 := input 63579 (by decide +kernel)
  have t739 := input 63591 (by decide +kernel)
  have t740 := input 63601 (by decide +kernel)
  have t741 := input 63617 (by decide +kernel)
  have t742 := input 63621 (by decide +kernel)
  have t743 := input 63639 (by decide +kernel)
  have t744 := input 64575 (by decide +kernel)
  have t745 := input 64629 (by decide +kernel)
  have t746 := input 64639 (by decide +kernel)
  have t747 := input 64643 (by decide +kernel)
  have t748 := input 65539 (by decide +kernel)
  have t749 := input 65585 (by decide +kernel)
  have t750 := input 65635 (by decide +kernel)
  have t751 := input 65639 (by decide +kernel)
  have t752 := input 65661 (by decide +kernel)
  have t753 := input 65665 (by decide +kernel)
  have t754 := input 65679 (by decide +kernel)
  have t755 := input 66563 (by decide +kernel)
  have t756 := input 66601 (by decide +kernel)
  have t757 := input 66619 (by decide +kernel)
  have t758 := input 66683 (by decide +kernel)
  have t759 := input 67587 (by decide +kernel)
  have t760 := input 67641 (by decide +kernel)
  have t761 := input 67689 (by decide +kernel)
  have t762 := input 67709 (by decide +kernel)
  have t763 := input 68611 (by decide +kernel)
  have t764 := input 68709 (by decide +kernel)
  have t765 := input 68727 (by decide +kernel)
  have t766 := input 69635 (by decide +kernel)
  have t767 := input 69655 (by decide +kernel)
  have t768 := input 69749 (by decide +kernel)
  have t769 := input 69753 (by decide +kernel)
  have t770 := input 69769 (by decide +kernel)
  have t771 := input 70707 (by decide +kernel)
  have t772 := input 70743 (by decide +kernel)
  have t773 := input 70749 (by decide +kernel)
  have t774 := input 70771 (by decide +kernel)
  have t775 := input 70789 (by decide +kernel)
  have t776 := input 71683 (by decide +kernel)
  have t777 := input 71689 (by decide +kernel)
  have t778 := input 71809 (by decide +kernel)
  have t779 := input 72711 (by decide +kernel)
  have t780 := input 72747 (by decide +kernel)
  have t781 := input 72793 (by decide +kernel)
  have t782 := input 72815 (by decide +kernel)
  have t783 := input 72819 (by decide +kernel)
  have t784 := input 73731 (by decide +kernel)
  have t785 := input 74755 (by decide +kernel)
  have t786 := input 74759 (by decide +kernel)
  have t787 := input 74859 (by decide +kernel)
  have t788 := input 74863 (by decide +kernel)
  have t789 := input 75779 (by decide +kernel)
  have t790 := input 75781 (by decide +kernel)
  have t791 := input 75843 (by decide +kernel)
  have t792 := input 75861 (by decide +kernel)
  have t793 := input 75863 (by decide +kernel)
  have t794 := input 75885 (by decide +kernel)
  have t795 := input 75895 (by decide +kernel)
  have t796 := input 75903 (by decide +kernel)
  have t797 := input 76839 (by decide +kernel)
  have t798 := input 76873 (by decide +kernel)
  have t799 := input 76881 (by decide +kernel)
  have t800 := input 77827 (by decide +kernel)
  have t801 := input 77847 (by decide +kernel)
  have t802 := input 77861 (by decide +kernel)
  have t803 := input 77889 (by decide +kernel)
  have t804 := input 77925 (by decide +kernel)
  have t805 := input 77929 (by decide +kernel)
  have t806 := input 77939 (by decide +kernel)
  have t807 := input 78851 (by decide +kernel)
  have t808 := input 79875 (by decide +kernel)
  have t809 := input 79969 (by decide +kernel)
  have t810 := input 79975 (by decide +kernel)
  have t811 := input 80899 (by decide +kernel)
  have t812 := input 82947 (by decide +kernel)
  have t813 := input 83035 (by decide +kernel)
  have t814 := input 83971 (by decide +kernel)
  have t815 := input 84069 (by decide +kernel)
  have t816 := input 84995 (by decide +kernel)
  have t817 := input 85079 (by decide +kernel)
  have t818 := input 86019 (by decide +kernel)
  have t819 := input 86023 (by decide +kernel)
  have t820 := input 86039 (by decide +kernel)
  have t821 := input 86119 (by decide +kernel)
  have t822 := input 87109 (by decide +kernel)
  have t823 := input 88067 (by decide +kernel)
  have t824 := input 88125 (by decide +kernel)
  have t825 := input 88151 (by decide +kernel)
  have t826 := input 89091 (by decide +kernel)
  have t827 := input 91139 (by decide +kernel)
  have t828 := input 92163 (by decide +kernel)
  have t829 := input 93187 (by decide +kernel)
  have t830 := input 93225 (by decide +kernel)
  have t831 := input 94213 (by decide +kernel)
  have t832 := input 94277 (by decide +kernel)
  have t833 := input 94295 (by decide +kernel)
  have t834 := input 95235 (by decide +kernel)
  have t835 := input 97347 (by decide +kernel)
  have t836 := input 98307 (by decide +kernel)
  have t837 := input 99331 (by decide +kernel)
  have t838 := input 100355 (by decide +kernel)
  have t839 := input 100409 (by decide +kernel)
  have t840 := input 102403 (by decide +kernel)
  have t841 := input 102423 (by decide +kernel)
  have t842 := input 103491 (by decide +kernel)
  have t843 := input 104451 (by decide +kernel)
  have t844 := input 104471 (by decide +kernel)
  have t845 := input 108547 (by decide +kernel)
  have t846 := input 108557 (by decide +kernel)
  have t847 := input 111651 (by decide +kernel)
  have t848 := input 113667 (by decide +kernel)
  have t849 := input 114691 (by decide +kernel)
  have t850 := input 116739 (by decide +kernel)
  have t851 := input 118787 (by decide +kernel)
  have t852 := input 119811 (by decide +kernel)
  have t853 := input 120835 (by decide +kernel)
  have t854 := input 122883 (by decide +kernel)
  have t855 := input 127001 (by decide +kernel)
  have t856 := input 128003 (by decide +kernel)
  have t857 := input 130051 (by decide +kernel)
  have t858 := input 136195 (by decide +kernel)
  have t859 := input 4363 (by decide +kernel)
  have t860 := input 12531 (by decide +kernel)
  have t861 := input 14573 (by decide +kernel)
  have t862 := input 16615 (by decide +kernel)
  have t863 := input 20699 (by decide +kernel)
  have t864 := input 22741 (by decide +kernel)
  have t865 := input 26825 (by decide +kernel)
  have t866 := input 28867 (by decide +kernel)
  have t867 := input 32951 (by decide +kernel)
  have t868 := input 34993 (by decide +kernel)
  have t869 := input 37035 (by decide +kernel)
  have t870 := input 41119 (by decide +kernel)
  have t871 := input 43161 (by decide +kernel)
  have t872 := input 47245 (by decide +kernel)
  have t873 := input 49287 (by decide +kernel)
  have t874 := input 51329 (by decide +kernel)
  have t875 := input 55413 (by decide +kernel)
  have t876 := input 57455 (by decide +kernel)
  have t877 := input 61539 (by decide +kernel)
  have t878 := input 65623 (by decide +kernel)
  have t879 := input 69707 (by decide +kernel)
  have t880 := input 73791 (by decide +kernel)
  have t881 := input 81959 (by decide +kernel)
  have t882 := input 86043 (by decide +kernel)
  have t883 := input 92169 (by decide +kernel)
  have t884 := input 94211 (by decide +kernel)
  have t885 := input 141315 (by decide +kernel)
  have t886 := unit_sat ((hs 277 (by decide)).trans he)
  have t887 := unit_sat ((hs 278 (by decide)).trans (ht 278 (by decide) (by decide)))
  have t888 := unit_sat h128
  have t889 := unit_sat h126
  have t890 : Satisfied c 0x40000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t884 .nil)) (by decide +kernel)
  have t891 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t885 .nil)) (by decide +kernel)
  have t892 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t147 .nil))) (by decide +kernel)
  have t893 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t168 .nil))) (by decide +kernel)
  have t894 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t256 .nil))) (by decide +kernel)
  have t895 : Satisfied c 0x400000000000 :=
    rup_sound (.cons t888 (.cons t886 (.cons t857 .nil))) (by decide +kernel)
  have t896 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t864 .nil)) (by decide +kernel)
  have t897 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t167 .nil))) (by decide +kernel)
  have t898 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t382 .nil))) (by decide +kernel)
  have t899 : Satisfied c 0x10000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t383 .nil))) (by decide +kernel)
  have t900 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t856 .nil))) (by decide +kernel)
  have t901 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t865 .nil)) (by decide +kernel)
  have t902 : Satisfied c 0x500040000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t892 (.cons t197 (.cons t150 (.cons t281 (.cons t249 (.cons t231 (.cons t175 (.cons t361 (.cons t123 .nil)))))))))))) (by decide +kernel)
  have t903 : Satisfied c 0x500000008100000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t897 (.cons t899 (.cons t891 (.cons t893 (.cons t593 (.cons t503 (.cons t902 (.cons t268 (.cons t223 (.cons t231 (.cons t331 (.cons t381 (.cons t385 (.cons t871 (.cons t124 (.cons t130 (.cons t674 .nil))))))))))))))))))) (by decide +kernel)
  have t904 : Satisfied c 0x500000880200004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t899 (.cons t888 (.cons t890 (.cons t895 (.cons t891 (.cons t892 (.cons t150 (.cons t281 (.cons t197 (.cons t231 (.cons t249 (.cons t123 (.cons t438 (.cons t878 (.cons t845 (.cons t593 (.cons t503 (.cons t491 (.cons t859 (.cons t233 (.cons t328 (.cons t477 (.cons t592 (.cons t687 (.cons t738 (.cons t127 (.cons t598 (.cons t615 (.cons t685 (.cons t791 (.cons t882 (.cons t81 (.cons t78 (.cons t287 (.cons t796 (.cons t134 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t905 : Satisfied c 0x500000888000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t886 (.cons t891 (.cons t892 (.cons t889 (.cons t888 (.cons t899 (.cons t898 (.cons t890 (.cons t894 (.cons t893 (.cons t901 (.cons t150 (.cons t281 (.cons t197 (.cons t231 (.cons t249 (.cons t123 (.cons t438 (.cons t845 (.cons t593 (.cons t503 (.cons t444 (.cons t356 (.cons t902 (.cons t296 (.cons t268 (.cons t223 (.cons t222 (.cons t859 (.cons t285 (.cons t903 (.cons t904 (.cons t124 (.cons t213 (.cons t428 (.cons t586 (.cons t827 (.cons t527 (.cons t126 (.cons t427 (.cons t451 (.cons t685 (.cons t77 (.cons t45 (.cons t709 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t906 : Satisfied c 0x500000004000000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t891 (.cons t897 (.cons t899 (.cons t892 (.cons t888 (.cons t902 (.cons t268 (.cons t223 (.cons t150 (.cons t776 (.cons t281 (.cons t231 (.cons t436 (.cons t460 (.cons t808 (.cons t124 (.cons t128 (.cons t576 .nil)))))))))))))))))))) (by decide +kernel)
  have t907 : Satisfied c 0x500000400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t902 (.cons t268 (.cons t223 (.cons t231 (.cons t295 (.cons t408 (.cons t124 .nil)))))))))))) (by decide +kernel)
  have t908 : Satisfied c 0x500000080000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t892 (.cons t907 (.cons t197 (.cons t150 (.cons t281 (.cons t249 (.cons t231 (.cons t123 (.cons t905 (.cons t503 (.cons t906 .nil)))))))))))))) (by decide +kernel)
  have t909 : Satisfied c 0x500000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t897 (.cons t899 (.cons t888 (.cons t891 (.cons t892 (.cons t859 (.cons t249 (.cons t231 (.cons t223 (.cons t268 (.cons t902 (.cons t908 (.cons t267 (.cons t435 (.cons t867 (.cons t124 (.cons t436 (.cons t547 (.cons t126 .nil)))))))))))))))))))) (by decide +kernel)
  have t910 : Satisfied c 0x400000040000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t893 (.cons t897 (.cons t889 (.cons t886 (.cons t888 (.cons t891 (.cons t899 (.cons t892 (.cons t909 (.cons t859 (.cons t776 (.cons t281 (.cons t249 (.cons t233 (.cons t231 (.cons t194 (.cons t435 (.cons t121 (.cons t459 (.cons t460 (.cons t497 (.cons t808 (.cons t210 (.cons t300 (.cons t127 (.cons t128 (.cons t342 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t911 : Satisfied c 0x400000004000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t886 (.cons t892 (.cons t888 (.cons t890 (.cons t895 (.cons t889 (.cons t910 (.cons t859 (.cons t776 (.cons t766 (.cons t281 (.cons t249 (.cons t231 (.cons t294 (.cons t347 (.cons t351 (.cons t460 (.cons t726 (.cons t808 (.cons t869 (.cons t210 (.cons t195 (.cons t300 (.cons t123 (.cons t444 (.cons t491 (.cons t503 (.cons t613 (.cons t845 (.cons t878 (.cons t653 (.cons t128 (.cons t488 (.cons t689 (.cons t693 (.cons t576 (.cons t554 (.cons t237 (.cons t36 (.cons t79 (.cons t746 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t912 : Satisfied c 0x400000000000000000000000040000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t892 (.cons t893 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t909 (.cons t859 (.cons t249 (.cons t911 (.cons t121 (.cons t299 (.cons t378 (.cons t331 (.cons t231 (.cons t576 (.cons t457 (.cons t124 .nil))))))))))))))))))) (by decide +kernel)
  have t913 : Satisfied c 0x400000000000008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t893 (.cons t889 (.cons t897 (.cons t891 (.cons t892 (.cons t888 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t909 (.cons t859 (.cons t249 (.cons t911 (.cons t121 (.cons t313 (.cons t231 (.cons t371 (.cons t776 (.cons t281 (.cons t912 (.cons t128 (.cons t636 (.cons t648 (.cons t299 (.cons t378 (.cons t331 (.cons t242 (.cons t217 (.cons t910 (.cons t124 (.cons t361 (.cons t462 (.cons t104 (.cons t334 (.cons t493 (.cons t10 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t914 : Satisfied c 0x400000000000000008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t892 (.cons t889 (.cons t886 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t891 (.cons t893 (.cons t888 (.cons t912 (.cons t909 (.cons t859 (.cons t249 (.cons t911 (.cons t121 (.cons t313 (.cons t871 (.cons t495 (.cons t471 (.cons t371 (.cons t776 (.cons t285 (.cons t281 (.cons t231 (.cons t128 (.cons t743 (.cons t913 (.cons t470 (.cons t572 (.cons t591 (.cons t674 (.cons t818 (.cons t863 (.cons t877 (.cons t333 (.cons t423 (.cons t670 (.cons t275 (.cons t77 (.cons t105 (.cons t218 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t915 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t893 (.cons t889 (.cons t897 (.cons t899 (.cons t891 (.cons t892 (.cons t888 (.cons t231 (.cons t249 (.cons t281 (.cons t859 (.cons t909 (.cons t910 (.cons t911 (.cons t121 (.cons t331 (.cons t378 (.cons t299 (.cons t313 (.cons t914 (.cons t374 (.cons t503 (.cons t124 (.cons t123 (.cons t333 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t916 : Satisfied c 0x80800000100000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t915 (.cons t892 (.cons t374 (.cons t394 (.cons t280 (.cons t194 (.cons t120 .nil)))))))))) (by decide +kernel)
  have t917 : Satisfied c 0x80000000000004004000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t891 (.cons t892 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t808 (.cons t826 (.cons t486 (.cons t333 (.cons t275 (.cons t199 (.cons t916 (.cons t121 (.cons t125 (.cons t482 .nil)))))))))))))))))) (by decide +kernel)
  have t918 : Satisfied c 0x84800000800080004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t892 (.cons t196 (.cons t332 (.cons t449 (.cons t123 .nil)))))))) (by decide +kernel)
  have t919 : Satisfied c 0x80800000800080004000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t891 (.cons t892 (.cons t889 (.cons t915 (.cons t917 (.cons t636 (.cons t648 (.cons t808 (.cons t374 (.cons t394 (.cons t918 (.cons t120 (.cons t435 (.cons t240 (.cons t538 (.cons t103 .nil)))))))))))))))))) (by decide +kernel)
  have t920 : Satisfied c 0x200000008208208000000008200000080000000800000000000000000000000800000 :=
    rup_sound (.cons t892 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t888 (.cons t889 (.cons t891 (.cons t900 (.cons t102 (.cons t125 (.cons t196 (.cons t332 (.cons t666 (.cons t138 .nil))))))))))))))) (by decide +kernel)
  have t921 : Satisfied c 0x80000000800080004000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t888 (.cons t915 (.cons t374 (.cons t394 (.cons t826 (.cons t808 (.cons t636 (.cons t252 (.cons t917 (.cons t919 (.cons t197 (.cons t334 (.cons t862 (.cons t767 (.cons t493 (.cons t415 (.cons t600 (.cons t266 (.cons t920 (.cons t122 (.cons t280 .nil))))))))))))))))))))))) (by decide +kernel)
  have t922 : Satisfied c 0x84400000800000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t896 (.cons t891 (.cons t897 (.cons t899 (.cons t889 (.cons t888 (.cons t886 (.cons t893 (.cons t901 (.cons t600 (.cons t415 (.cons t862 (.cons t363 (.cons t360 (.cons t334 (.cons t333 (.cons t197 (.cons t195 (.cons t178 (.cons t374 (.cons t394 (.cons t826 (.cons t368 (.cons t280 (.cons t335 (.cons t585 (.cons t920 (.cons t125 (.cons t124 (.cons t594 (.cons t226 (.cons t489 (.cons t473 (.cons t428 (.cons t490 (.cons t820 (.cons t827 (.cons t44 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t923 : Satisfied c 0x400000100080004800008000808000800000000080000800000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t896 (.cons t888 (.cons t705 (.cons t704 (.cons t871 (.cons t495 (.cons t474 (.cons t471 (.cons t415 (.cons t785 (.cons t755 (.cons t195 (.cons t880 (.cons t843 (.cons t647 (.cons t637 (.cons t634 (.cons t389 (.cons t368 (.cons t42 (.cons t43 (.cons t617 (.cons t456 (.cons t604 (.cons t872 (.cons t1 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t924 : Satisfied c 0x80400000800080004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t893 (.cons t892 (.cons t897 (.cons t915 (.cons t888 (.cons t886 (.cons t891 (.cons t921 (.cons t374 (.cons t394 (.cons t843 (.cons t195 (.cons t197 (.cons t333 (.cons t360 (.cons t862 (.cons t600 (.cons t266 (.cons t922 (.cons t121 (.cons t122 (.cons t705 (.cons t432 (.cons t502 (.cons t524 (.cons t635 (.cons t814 (.cons t737 (.cons t739 (.cons t923 (.cons t156 (.cons t627 (.cons t750 (.cons t132 (.cons t133 (.cons t465 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t925 : Satisfied c 0x100000000a00080004008000000800000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t886 (.cons t374 (.cons t394 (.cons t188 (.cons t223 (.cons t268 (.cons t486 (.cons t127 (.cons t124 (.cons t827 .nil))))))))))))))) (by decide +kernel)
  have t926 : Satisfied c 0x80000000800080004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t915 (.cons t892 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t888 (.cons t889 (.cons t891 (.cons t899 (.cons t374 (.cons t394 (.cons t826 (.cons t924 (.cons t916 (.cons t918 (.cons t120 (.cons t434 (.cons t435 (.cons t342 (.cons t925 (.cons t125 (.cons t543 (.cons t349 (.cons t127 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t927 : Satisfied c 0x288800000000000004000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t897 (.cons t896 (.cons t901 (.cons t888 (.cons t889 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t916 (.cons t374 (.cons t826 (.cons t125 (.cons t297 (.cons t349 (.cons t100 .nil))))))))))))))))) (by decide +kernel)
  have t928 : Satisfied c 0x80800000800000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t915 (.cons t892 (.cons t889 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t926 (.cons t311 (.cons t305 (.cons t374 (.cons t394 (.cons t120 (.cons t255 (.cons t927 (.cons t223 (.cons t268 (.cons t486 (.cons t112 .nil))))))))))))))))))) (by decide +kernel)
  have t929 : Satisfied c 0x80000000800000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t915 (.cons t888 (.cons t886 (.cons t900 (.cons t891 (.cons t890 (.cons t374 (.cons t394 (.cons t843 (.cons t826 (.cons t647 (.cons t637 (.cons t389 (.cons t368 (.cons t926 (.cons t182 (.cons t214 (.cons t305 (.cons t555 (.cons t575 (.cons t816 (.cons t311 (.cons t928 (.cons t195 (.cons t197 (.cons t333 (.cons t334 (.cons t360 (.cons t785 (.cons t415 (.cons t600 (.cons t266 (.cons t608 (.cons t344 (.cons t125 (.cons t122 (.cons t471 (.cons t852 (.cons t871 (.cons t194 (.cons t646 (.cons t493 (.cons t635 (.cons t814 (.cons t2 (.cons t138 (.cons t132 (.cons t302 (.cons t844 (.cons t841 (.cons t22 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t930 : Satisfied c 0x40400000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t893 (.cons t892 (.cons t897 (.cons t313 (.cons t310 (.cons t211 (.cons t210 (.cons t334 (.cons t862 (.cons t170 (.cons t102 .nil)))))))))))))) (by decide +kernel)
  have t931 : Satisfied c 0x48000000000000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t893 (.cons t897 (.cons t886 (.cons t915 (.cons t892 (.cons t900 (.cons t930 (.cons t476 (.cons t313 (.cons t310 (.cons t282 (.cons t230 (.cons t211 (.cons t210 (.cons t374 (.cons t394 (.cons t647 (.cons t122 (.cons t121 (.cons t534 (.cons t713 (.cons t823 (.cons t879 (.cons t158 (.cons t157 (.cons t716 (.cons t546 (.cons t253 (.cons t80 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t932 : Satisfied c 0x40000000000000004048000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t886 (.cons t915 (.cons t892 (.cons t891 (.cons t900 (.cons t156 (.cons t931 (.cons t628 (.cons t759 (.cons t585 (.cons t580 (.cons t332 (.cons t930 (.cons t476 (.cons t469 (.cons t348 (.cons t230 (.cons t210 (.cons t647 (.cons t637 (.cons t83 (.cons t82 (.cons t616 (.cons t833 (.cons t379 (.cons t821 (.cons t138 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t933 : Satisfied c 0x4000000000000000000008888080888800888840000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t759 (.cons t783 (.cons t774 (.cons t806 (.cons t21 .nil)))))))) (by decide +kernel)
  have t934 : Satisfied c 0x800022000880004004800000000000060000800020000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t374 (.cons t647 (.cons t412 (.cons t303 (.cons t74 .nil)))))))))) (by decide +kernel)
  have t935 : Satisfied c 0x800200004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t899 (.cons t891 (.cons t893 (.cons t896 (.cons t901 (.cons t897 (.cons t889 (.cons t929 (.cons t931 (.cons t374 (.cons t232 (.cons t310 (.cons t335 (.cons t124 (.cons t373 (.cons t449 (.cons t312 (.cons t476 (.cons t348 (.cons t313 (.cons t284 (.cons t282 (.cons t230 (.cons t211 (.cons t210 (.cons t394 (.cons t826 (.cons t125 (.cons t16 (.cons t290 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t936 : Satisfied c 0x800000004000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t886 (.cons t888 (.cons t637 (.cons t647 (.cons t843 (.cons t374 (.cons t929 (.cons t232 (.cons t282 (.cons t284 (.cons t310 (.cons t469 (.cons t476 (.cons t560 (.cons t567 (.cons t763 (.cons t930 (.cons t931 (.cons t335 (.cons t580 (.cons t585 (.cons t759 (.cons t124 (.cons t490 (.cons t599 (.cons t620 (.cons t628 (.cons t642 (.cons t373 (.cons t932 (.cons t533 (.cons t619 (.cons t630 (.cons t640 (.cons t641 (.cons t685 (.cons t933 (.cons t934 (.cons t935 (.cons t20 (.cons t482 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t937 : Satisfied c 0x44000022800808000004000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t893 (.cons t896 (.cons t901 (.cons t897 (.cons t889 (.cons t313 (.cons t247 (.cons t230 (.cons t211 (.cons t482 (.cons t860 (.cons t335 (.cons t312 (.cons t311 (.cons t196 (.cons t225 (.cons t316 (.cons t125 (.cons t16 (.cons t290 .nil))))))))))))))))))))) (by decide +kernel)
  have t938 : Satisfied c 0x44000022800808000000100000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t897 (.cons t888 (.cons t886 (.cons t891 (.cons t899 (.cons t937 (.cons t754 (.cons t313 (.cons t247 (.cons t232 (.cons t230 (.cons t211 (.cons t482 (.cons t632 (.cons t860 (.cons t335 (.cons t312 (.cons t311 (.cons t196 (.cons t936 (.cons t273 (.cons t643 (.cons t700 (.cons t290 (.cons t16 (.cons t703 (.cons t269 (.cons t124 (.cons t289 (.cons t675 (.cons t751 (.cons t827 (.cons t127 (.cons t90 (.cons t455 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t939 : Satisfied c 0x44000022800808000000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t896 (.cons t901 (.cons t888 (.cons t891 (.cons t893 (.cons t897 (.cons t482 (.cons t860 (.cons t759 (.cons t335 (.cons t312 (.cons t311 (.cons t196 (.cons t936 (.cons t211 (.cons t230 (.cons t247 (.cons t313 (.cons t938 (.cons t125 (.cons t707 (.cons t565 (.cons t130 (.cons t16 (.cons t445 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t940 : Satisfied c 0x84000800884808000048000000004000000008000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t886 (.cons t890 (.cons t915 (.cons t889 (.cons t862 (.cons t523 (.cons t445 (.cons t636 (.cons t648 (.cons t787 (.cons t783 (.cons t784 (.cons t332 (.cons t311 (.cons t196 (.cons t289 (.cons t490 (.cons t658 (.cons t675 (.cons t838 (.cons t36 (.cons t51 (.cons t706 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t941 : Satisfied c 0x4000822a80808000000000100004000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t897 (.cons t893 (.cons t896 (.cons t898 (.cons t901 (.cons t886 (.cons t891 (.cons t899 (.cons t939 (.cons t482 (.cons t636 (.cons t648 (.cons t860 (.cons t759 (.cons t335 (.cons t332 (.cons t312 (.cons t311 (.cons t196 (.cons t936 (.cons t225 (.cons t707 (.cons t343 (.cons t565 (.cons t16 (.cons t397 (.cons t445 (.cons t130 (.cons t940 (.cons t9 (.cons t181 (.cons t837 (.cons t308 (.cons t127 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t942 : Satisfied c 0x4000000000828008088101000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t482 (.cons t636 (.cons t648 (.cons t332 (.cons t311 (.cons t317 (.cons t181 (.cons t9 .nil)))))))))))))) (by decide +kernel)
  have t943 : Satisfied c 0x5000000800008000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t335 (.cons t177 (.cons t149 (.cons t124 .nil)))))))) (by decide +kernel)
  have t944 : Satisfied c 0x4000000004828008080001000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t891 (.cons t893 (.cons t888 (.cons t445 (.cons t316 (.cons t482 (.cons t636 (.cons t648 (.cons t860 (.cons t759 (.cons t332 (.cons t311 (.cons t317 (.cons t942 (.cons t9 (.cons t130 (.cons t682 .nil))))))))))))))))))))))) (by decide +kernel)
  have t945 : Satisfied c 0x4000800a04828000080000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t886 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t316 (.cons t482 (.cons t636 (.cons t648 (.cons t332 (.cons t311 (.cons t936 (.cons t943 (.cons t944 (.cons t127 (.cons t837 (.cons t390 (.cons t9 .nil))))))))))))))))))))) (by decide +kernel)
  have t946 : Satisfied c 0x84000800884808000040000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t886 (.cons t890 (.cons t915 (.cons t889 (.cons t862 (.cons t523 (.cons t445 (.cons t316 (.cons t636 (.cons t648 (.cons t860 (.cons t784 (.cons t332 (.cons t311 (.cons t196 (.cons t289 (.cons t490 (.cons t658 (.cons t675 (.cons t838 (.cons t41 (.cons t51 (.cons t706 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t947 : Satisfied c 0x200210000000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t290 (.cons t296 (.cons t125 .nil)))))))) (by decide +kernel)
  have t948 : Satisfied c 0x4000822a80808000000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t897 (.cons t939 (.cons t482 (.cons t860 (.cons t335 (.cons t312 (.cons t311 (.cons t196 (.cons t941 (.cons t947 (.cons t16 (.cons t945 (.cons t946 .nil))))))))))))))) (by decide +kernel)
  have t949 : Satisfied c 0x84000400800008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t892 (.cons t891 (.cons t897 (.cons t899 (.cons t335 (.cons t332 (.cons t311 (.cons t196 (.cons t936 (.cons t408 (.cons t176 (.cons t187 (.cons t104 (.cons t124 (.cons t336 .nil))))))))))))))))) (by decide +kernel)
  have t950 : Satisfied c 0x4000022880808000000000000004000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t896 (.cons t898 (.cons t901 (.cons t891 (.cons t897 (.cons t899 (.cons t939 (.cons t949 (.cons t482 (.cons t636 (.cons t648 (.cons t335 (.cons t332 (.cons t312 (.cons t311 (.cons t936 (.cons t948 (.cons t217 (.cons t242 (.cons t299 (.cons t12 (.cons t316 (.cons t946 (.cons t9 (.cons t124 (.cons t462 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t951 : Satisfied c 0x4000000900008000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t892 (.cons t899 (.cons t898 (.cons t891 (.cons t888 (.cons t889 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t313 (.cons t185 (.cons t299 (.cons t871 (.cons t861 (.cons t499 (.cons t495 (.cons t242 (.cons t217 (.cons t860 (.cons t759 (.cons t335 (.cons t332 (.cons t312 (.cons t311 (.cons t196 (.cons t936 (.cons t124 (.cons t298 (.cons t462 (.cons t169 (.cons t111 (.cons t173 (.cons t265 (.cons t445 (.cons t10 (.cons t130 (.cons t612 (.cons t718 (.cons t761 (.cons t67 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t952 : Satisfied c 0x4000000104000008000002000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t888 (.cons t896 (.cons t894 (.cons t893 (.cons t897 (.cons t901 (.cons t889 (.cons t185 (.cons t871 (.cons t861 (.cons t499 (.cons t495 (.cons t242 (.cons t860 (.cons t759 (.cons t335 (.cons t312 (.cons t173 (.cons t445 (.cons t812 (.cons t130 (.cons t489 (.cons t712 (.cons t718 (.cons t760 (.cons t761 (.cons t71 (.cons t62 (.cons t690 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t953 : Satisfied c 0x400000008000008400008000000000008000000000008000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t892 (.cons t621 (.cons t648 (.cons t134 .nil)))))) (by decide +kernel)
  have t954 : Satisfied c 0x4000000900008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t888 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t892 (.cons t759 (.cons t335 (.cons t332 (.cons t312 (.cons t311 (.cons t196 (.cons t936 (.cons t217 (.cons t242 (.cons t404 (.cons t852 (.cons t313 (.cons t951 (.cons t628 (.cons t827 (.cons t952 (.cons t111 (.cons t334 (.cons t360 (.cons t270 (.cons t953 (.cons t13 (.cons t319 (.cons t493 (.cons t635 (.cons t128 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t955 : Satisfied c 0x4000000a08400000000002000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t888 (.cons t892 (.cons t891 (.cons t899 (.cons t332 (.cons t311 (.cons t196 (.cons t936 (.cons t814 (.cons t282 (.cons t350 (.cons t111 (.cons t148 (.cons t502 (.cons t127 .nil))))))))))))))))) (by decide +kernel)
  have t956 : Satisfied c 0x200000010200200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t419 (.cons t868 (.cons t125 .nil)))))))) (by decide +kernel)
  have t957 : Satisfied c 0x200210000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t565 (.cons t947 .nil))) (by decide +kernel)
  have t958 : Satisfied c 0xaaaaaaa8000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t899 (.cons t897 (.cons t891 (.cons t889 (.cons t888 (.cons t16 (.cons t15 (.cons t408 (.cons t362 (.cons t321 (.cons t124 .nil))))))))))) (by decide +kernel)
  have t959 : Satisfied c 0x48008008008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t892 (.cons t435 (.cons t867 (.cons t196 (.cons t126 .nil)))))))) (by decide +kernel)
  have t960 : Satisfied c 0x1200200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t472 (.cons t473 (.cons t222 (.cons t125 .nil)))))))))) (by decide +kernel)
  have t961 : Satisfied c 0x28aaaa88000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t960 (.cons t957 (.cons t936 (.cons t959 (.cons t958 .nil))))) (by decide +kernel)
  have t962 : Satisfied c 0xa4a2aa88000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t898 (.cons t915 (.cons t892 (.cons t889 (.cons t886 (.cons t891 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t195 (.cons t210 (.cons t869 (.cons t860 (.cons t854 (.cons t808 (.cons t460 (.cons t459 (.cons t436 (.cons t433 (.cons t960 (.cons t936 (.cons t98 (.cons t327 (.cons t613 (.cons t657 (.cons t683 (.cons t361 (.cons t395 (.cons t61 (.cons t128 (.cons t120 (.cons t223 (.cons t257 (.cons t372 (.cons t823 (.cons t819 (.cons t125 (.cons t139 (.cons t724 (.cons t745 (.cons t688 (.cons t735 (.cons t68 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t963 : Satisfied c 0x20aaaa88000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t960 (.cons t957 (.cons t961 (.cons t433 (.cons t436 (.cons t962 (.cons t406 (.cons t434 (.cons t175 (.cons t112 (.cons t257 (.cons t372 (.cons t30 .nil))))))))))))))))))))) (by decide +kernel)
  have t964 : Satisfied c 0x10200200000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t271 (.cons t956 .nil))) (by decide +kernel)
  have t965 : Satisfied c 0x4a2aa88000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t964 (.cons t963 (.cons t228 (.cons t960 (.cons t957 (.cons t433 (.cons t436 (.cons t962 (.cons t406 (.cons t434 (.cons t175 (.cons t112 (.cons t30 (.cons t372 .nil)))))))))))))))))))))) (by decide +kernel)
  have t966 : Satisfied c 0x400000006aaa8008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t896 (.cons t899 (.cons t901 (.cons t898 (.cons t228 (.cons t332 (.cons t293 (.cons t421 (.cons t12 .nil)))))))))) (by decide +kernel)
  have t967 : Satisfied c 0xa2aa88000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t893 (.cons t897 (.cons t889 (.cons t891 (.cons t915 (.cons t892 (.cons t964 (.cons t957 (.cons t936 (.cons t963 (.cons t509 (.cons t230 (.cons t965 (.cons t959 (.cons t966 (.cons t121 (.cons t126 (.cons t197 (.cons t866 (.cons t475 (.cons t108 .nil))))))))))))))))))))) (by decide +kernel)
  have t968 : Satisfied c 0x4000000808084000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t892 (.cons t310 (.cons t333 (.cons t936 (.cons t196 (.cons t332 (.cons t111 .nil)))))))))) (by decide +kernel)
  have t969 : Satisfied c 0x188880080a2a280000000022000200200022000000000000000000000000000000000 :=
    rup_sound (.cons t915 (.cons t891 (.cons t892 (.cons t889 (.cons t894 (.cons t893 (.cons t897 (.cons t888 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t188 (.cons t964 (.cons t960 (.cons t957 (.cons t936 (.cons t120 (.cons t111 (.cons t407 (.cons t309 (.cons t327 (.cons t71 (.cons t768 (.cons t68 (.cons t692 (.cons t234 (.cons t28 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t970 : Satisfied c 0x8a2a284000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t892 (.cons t897 (.cons t893 (.cons t891 (.cons t899 (.cons t888 (.cons t889 (.cons t898 (.cons t901 (.cons t890 (.cons t968 (.cons t310 (.cons t333 (.cons t863 (.cons t818 (.cons t592 (.cons t591 (.cons t576 (.cons t572 (.cons t328 (.cons t304 (.cons t936 (.cons t121 (.cons t188 (.cons t402 (.cons t481 (.cons t969 (.cons t406 (.cons t409 (.cons t434 (.cons t435 (.cons t867 (.cons t262 (.cons t130 (.cons t127 (.cons t733 (.cons t701 (.cons t353 (.cons t407 (.cons t4 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t971 : Satisfied c 0xa2aa80000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t886 (.cons t892 (.cons t891 (.cons t899 (.cons t936 (.cons t967 (.cons t328 (.cons t576 (.cons t592 (.cons t333 (.cons t310 (.cons t970 (.cons t436 (.cons t460 (.cons t808 (.cons t254 (.cons t128 (.cons t657 (.cons t104 (.cons t166 (.cons t375 (.cons t127 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t972 : Satisfied c 0x218000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t893 (.cons t892 (.cons t897 (.cons t312 (.cons t193 (.cons t246 (.cons t121 .nil)))))))))) (by decide +kernel)
  have t973 : Satisfied c 0x4000080a0a488000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t892 (.cons t886 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t282 (.cons t936 (.cons t332 (.cons t298 (.cons t955 (.cons t111 (.cons t827 (.cons t178 (.cons t124 .nil)))))))))))))))) (by decide +kernel)
  have t974 : Satisfied c 0x8a0a280000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t893 (.cons t897 (.cons t889 (.cons t891 (.cons t892 (.cons t972 (.cons t971 (.cons t282 (.cons t936 (.cons t970 (.cons t959 (.cons t973 (.cons t121 (.cons t197 (.cons t438 (.cons t111 .nil))))))))))))))))) (by decide +kernel)
  have t975 : Satisfied c 0xa0a280000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t886 (.cons t889 (.cons t891 (.cons t892 (.cons t972 (.cons t936 (.cons t971 (.cons t524 (.cons t554 (.cons t282 (.cons t974 (.cons t436 (.cons t460 (.cons t808 (.cons t195 (.cons t128 (.cons t582 (.cons t657 (.cons t95 .nil)))))))))))))))))))) (by decide +kernel)
  have t976 : Satisfied c 0x180800000808480000000800000008000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t892 (.cons t936 (.cons t554 (.cons t438 (.cons t128 (.cons t111 (.cons t582 .nil))))))))) (by decide +kernel)
  have t977 : Satisfied c 0x44000100008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t915 (.cons t894 (.cons t891 (.cons t888 (.cons t889 (.cons t899 (.cons t898 (.cons t901 (.cons t890 (.cons t334 (.cons t297 (.cons t860 (.cons t349 (.cons t210 (.cons t119 (.cons t380 (.cons t460 (.cons t436 (.cons t433 (.cons t543 (.cons t291 (.cons t264 (.cons t409 (.cons t434 (.cons t435 (.cons t867 (.cons t498 (.cons t5 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t978 : Satisfied c 0x4828180000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t894 (.cons t891 (.cons t889 (.cons t915 (.cons t893 (.cons t896 (.cons t898 (.cons t892 (.cons t888 (.cons t349 (.cons t334 (.cons t297 (.cons t218 (.cons t536 (.cons t936 (.cons t433 (.cons t436 (.cons t460 (.cons t808 (.cons t860 (.cons t210 (.cons t119 (.cons t380 (.cons t976 (.cons t977 (.cons t111 (.cons t613 (.cons t657 (.cons t59 (.cons t128 (.cons t576 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t979 : Satisfied c 0x8000008882a980000080820200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t898 (.cons t892 (.cons t891 (.cons t915 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t349 (.cons t334 (.cons t297 (.cons t218 (.cons t543 (.cons t536 (.cons t264 (.cons t936 (.cons t111 (.cons t613 (.cons t361 (.cons t332 (.cons t59 (.cons t108 (.cons t100 (.cons t572 (.cons t402 (.cons t143 (.cons t174 (.cons t574 (.cons t481 (.cons t71 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t980 : Satisfied c 0x8882a980000080820200000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t297 (.cons t218 (.cons t536 (.cons t979 (.cons t310 (.cons t454 (.cons t59 .nil)))))))))))))) (by decide +kernel)
  have t981 : Satisfied c 0x88a08580000080800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t893 (.cons t892 (.cons t897 (.cons t334 (.cons t543 (.cons t936 (.cons t524 (.cons t282 (.cons t955 (.cons t95 (.cons t121 (.cons t438 .nil)))))))))))))) (by decide +kernel)
  have t982 : Satisfied c 0x88a0a980000000000100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t896 (.cons t901 (.cons t893 (.cons t897 (.cons t889 (.cons t886 (.cons t891 (.cons t892 (.cons t972 (.cons t349 (.cons t334 (.cons t218 (.cons t875 (.cons t848 (.cons t543 (.cons t536 (.cons t264 (.cons t936 (.cons t530 (.cons t742 (.cons t868 (.cons t343 (.cons t327 (.cons t380 (.cons t66 (.cons t111 (.cons t121 (.cons t664 (.cons t310 (.cons t939 (.cons t759 (.cons t357 (.cons t611 (.cons t116 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t983 : Satisfied c 0x88a0a180000080800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t972 (.cons t297 (.cons t981 (.cons t982 (.cons t980 (.cons t304 (.cons t525 (.cons t124 .nil))))))))))))) (by decide +kernel)
  have t984 : Satisfied c 0x80880880808080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t915 (.cons t892 (.cons t889 (.cons t936 (.cons t111 (.cons t120 (.cons t332 .nil)))))))) (by decide +kernel)
  have t985 : Satisfied c 0x40000088a08980000040800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t897 (.cons t915 (.cons t893 (.cons t892 (.cons t886 (.cons t891 (.cons t899 (.cons t889 (.cons t898 (.cons t895 (.cons t887 (.cons t408 (.cons t838 (.cons t684 (.cons t972 (.cons t349 (.cons t297 (.cons t218 (.cons t848 (.cons t543 (.cons t536 (.cons t936 (.cons t211 (.cons t310 (.cons t763 (.cons t609 (.cons t121 (.cons t335 (.cons t759 (.cons t482 (.cons t620 (.cons t982 (.cons t134 (.cons t55 (.cons t578 (.cons t847 (.cons t833 (.cons t772 (.cons t832 (.cons t846 (.cons t127 (.cons t589 (.cons t774 (.cons t390 (.cons t93 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t986 : Satisfied c 0x80800880808080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t892 (.cons t888 (.cons t936 (.cons t111 (.cons t984 (.cons t361 .nil))))))) (by decide +kernel)
  have t987 : Satisfied c 0x88a08180000040800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t334 (.cons t408 (.cons t986 (.cons t282 (.cons t985 .nil))))))) (by decide +kernel)
  have t988 : Satisfied c 0x88a08180000080800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t892 (.cons t893 (.cons t891 (.cons t889 (.cons t888 (.cons t983 (.cons t268 (.cons t335 (.cons t121 .nil)))))))))) (by decide +kernel)
  have t989 : Satisfied c 0x88a08180000000800000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t987 (.cons t988 .nil)) (by decide +kernel)
  have t990 : Satisfied c 0x80908180000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t892 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t889 (.cons t349 (.cons t334 (.cons t297 (.cons t936 (.cons t313 (.cons t385 (.cons t111 (.cons t107 (.cons t332 .nil)))))))))))))))) (by decide +kernel)
  have t991 : Satisfied c 0x4000080808180000000400000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t892 (.cons t897 (.cons t891 (.cons t899 (.cons t306 (.cons t990 (.cons t349 (.cons t334 (.cons t297 (.cons t543 (.cons t936 (.cons t332 (.cons t335 (.cons t968 (.cons t659 (.cons t111 (.cons t124 (.cons t247 (.cons t155 (.cons t127 .nil)))))))))))))))))))))) (by decide +kernel)
  have t992 : Satisfied c 0x88808180000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t893 (.cons t888 (.cons t891 (.cons t892 (.cons t897 (.cons t899 (.cons t886 (.cons t334 (.cons t297 (.cons t848 (.cons t536 (.cons t936 (.cons t990 (.cons t989 (.cons t450 (.cons t991 (.cons t121 (.cons t211 (.cons t268 (.cons t571 (.cons t111 (.cons t986 (.cons t878 (.cons t574 (.cons t626 (.cons t717 (.cons t134 (.cons t131 (.cons t834 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t993 : Satisfied c 0x8808180000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t892 (.cons t889 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t891 (.cons t899 (.cons t349 (.cons t875 (.cons t543 (.cons t536 (.cons t264 (.cons t936 (.cons t992 (.cons t194 (.cons t435 (.cons t196 (.cons t959 (.cons t972 (.cons t121 (.cons t304 (.cons t591 (.cons t592 (.cons t402 (.cons t268 (.cons t271 (.cons t68 (.cons t127 (.cons t309 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t994 : Satisfied c 0x808180000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t993 (.cons t193 (.cons t978 .nil)))) (by decide +kernel)
  have t995 : Satisfied c 0x4808080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t892 (.cons t891 (.cons t894 (.cons t915 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t994 (.cons t936 (.cons t193 (.cons t208 (.cons t433 (.cons t436 (.cons t459 (.cons t460 (.cons t860 (.cons t210 (.cons t195 (.cons t975 (.cons t217 (.cons t242 (.cons t471 (.cons t474 (.cons t495 (.cons t861 (.cons t194 (.cons t299 (.cons t98 (.cons t986 (.cons t119 (.cons t327 (.cons t407 (.cons t381 (.cons t27 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t996 : Satisfied c 0x800048092a080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t892 (.cons t891 (.cons t894 (.cons t915 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t313 (.cons t299 (.cons t861 (.cons t499 (.cons t495 (.cons t474 (.cons t471 (.cons t242 (.cons t217 (.cons t994 (.cons t936 (.cons t407 (.cons t408 (.cons t176 (.cons t508 (.cons t104 (.cons t119 (.cons t327 (.cons t381 (.cons t27 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t997 : Satisfied c 0x800000812a008008020002000000020002000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t893 (.cons t896 (.cons t901 (.cons t889 (.cons t897 (.cons t899 (.cons t891 (.cons t892 (.cons t185 (.cons t299 (.cons t871 (.cons t861 (.cons t499 (.cons t495 (.cons t242 (.cons t70 (.cons t769 (.cons t69 (.cons t259 (.cons t427 (.cons t718 (.cons t131 (.cons t126 (.cons t398 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t998 : Satisfied c 0x800008092a080000000002000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t915 (.cons t886 (.cons t901 (.cons t313 (.cons t996 (.cons t986 (.cons t432 (.cons t785 (.cons t755 (.cons t360 (.cons t333 (.cons t185 (.cons t299 (.cons t995 (.cons t994 (.cons t936 (.cons t997 (.cons t341 (.cons t442 (.cons t740 (.cons t277 (.cons t462 (.cons t124 (.cons t122 (.cons t468 (.cons t732 (.cons t851 (.cons t448 (.cons t326 (.cons t87 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t999 : Satisfied c 0x800008092a080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t899 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t313 (.cons t185 (.cons t299 (.cons t871 (.cons t861 (.cons t499 (.cons t495 (.cons t242 (.cons t996 (.cons t986 (.cons t785 (.cons t998 (.cons t511 (.cons t531 (.cons t729 (.cons t741 (.cons t131 (.cons t489 (.cons t181 (.cons t67 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t1000 : Satisfied c 0x8000080928080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t894 (.cons t891 (.cons t888 (.cons t889 (.cons t899 (.cons t901 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t313 (.cons t299 (.cons t861 (.cons t499 (.cons t242 (.cons t217 (.cons t995 (.cons t994 (.cons t936 (.cons t999 (.cons t514 (.cons t874 (.cons t268 (.cons t201 (.cons t107 (.cons t176 (.cons t333 (.cons t360 (.cons t307 (.cons t485 (.cons t126 (.cons t524 (.cons t509 (.cons t566 (.cons t122 (.cons t278 (.cons t720 (.cons t9 (.cons t58 (.cons t627 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1001 : Satisfied c 0x80928080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1000 (.cons t968 (.cons t954 .nil))) (by decide +kernel)
  have t1002 : Satisfied c 0xa08080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t893 (.cons t892 (.cons t897 (.cons t995 (.cons t994 (.cons t975 (.cons t268 (.cons t335 (.cons t121 .nil)))))))))))) (by decide +kernel)
  have t1003 : Satisfied c 0x808080000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t894 (.cons t915 (.cons t888 (.cons t889 (.cons t891 (.cons t893 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t936 (.cons t994 (.cons t995 (.cons t1002 (.cons t217 (.cons t242 (.cons t861 (.cons t871 (.cons t194 (.cons t299 (.cons t313 (.cons t1001 (.cons t162 (.cons t500 (.cons t312 (.cons t246 (.cons t107 (.cons t333 (.cons t360 (.cons t279 (.cons t456 (.cons t130 (.cons t468 (.cons t562 (.cons t645 (.cons t11 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1004 : Satisfied c 0x18040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t894 (.cons t915 (.cons t889 (.cons t893 (.cons t901 (.cons t311 (.cons t876 (.cons t575 (.cons t573 (.cons t515 (.cons t517 (.cons t671 (.cons t673 (.cons t246 (.cons t324 (.cons t972 (.cons t206 (.cons t217 (.cons t861 (.cons t313 (.cons t163 (.cons t107 (.cons t360 (.cons t513 (.cons t519 (.cons t44 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t1005 : Satisfied c 0x400000908000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t893 (.cons t892 (.cons t891 (.cons t897 (.cons t899 (.cons t299 (.cons t871 (.cons t1003 (.cons t311 (.cons t575 (.cons t305 (.cons t936 (.cons t195 (.cons t333 (.cons t334 (.cons t344 (.cons t322 (.cons t130 (.cons t126 (.cons t468 (.cons t307 (.cons t124 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t1006 : Satisfied c 0x28000a800a24a808020028000000280000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t892 (.cons t889 (.cons t891 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t886 (.cons t1004 (.cons t311 (.cons t816 (.cons t575 (.cons t305 (.cons t130 (.cons t126 (.cons t260 (.cons t427 (.cons t274 (.cons t129 (.cons t71 (.cons t827 .nil))))))))))))))))))))))) (by decide +kernel)
  have t1007 : Satisfied c 0x908000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t915 (.cons t892 (.cons t888 (.cons t886 (.cons t889 (.cons t894 (.cons t893 (.cons t901 (.cons t1003 (.cons t311 (.cons t575 (.cons t573 (.cons t936 (.cons t206 (.cons t217 (.cons t242 (.cons t499 (.cons t861 (.cons t871 (.cons t194 (.cons t299 (.cons t185 (.cons t313 (.cons t1005 (.cons t119 (.cons t120 (.cons t222 (.cons t268 (.cons t453 (.cons t464 (.cons t385 (.cons t361 (.cons t544 (.cons t748 (.cons t789 (.cons t863 (.cons t462 (.cons t1006 (.cons t459 (.cons t460 (.cons t45 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1008 : Satisfied c 0x100000004808000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t893 (.cons t889 (.cons t891 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t890 (.cons t1003 (.cons t464 (.cons t453 (.cons t296 (.cons t268 (.cons t223 (.cons t222 (.cons t211 (.cons t311 (.cons t575 (.cons t573 (.cons t305 (.cons t276 (.cons t936 (.cons t239 (.cons t433 (.cons t436 (.cons t459 (.cons t460 (.cons t622 (.cons t625 (.cons t45 (.cons t186 (.cons t263 (.cons t407 (.cons t309 (.cons t124 (.cons t6 (.cons t159 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1009 : Satisfied c 0x80880008000040008010000000000200000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t893 (.cons t891 (.cons t915 (.cons t892 (.cons t311 (.cons t575 (.cons t305 (.cons t264 (.cons t407 (.cons t130 (.cons t120 (.cons t602 .nil)))))))))))))) (by decide +kernel)
  have t1010 : Satisfied c 0x100000008020044008000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t888 (.cons t898 (.cons t901 (.cons t891 (.cons t915 (.cons t892 (.cons t886 (.cons t453 (.cons t391 (.cons t271 (.cons t268 (.cons t211 (.cons t197 (.cons t188 (.cons t311 (.cons t816 (.cons t573 (.cons t552 (.cons t305 (.cons t276 (.cons t304 (.cons t328 (.cons t572 (.cons t863 (.cons t402 (.cons t481 (.cons t1009 (.cons t71 (.cons t343 (.cons t309 (.cons t492 (.cons t24 (.cons t120 (.cons t807 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1011 : Satisfied c 0xa8880088882008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t899 (.cons t891 (.cons t915 (.cons t892 (.cons t889 (.cons t124 (.cons t97 (.cons t408 .nil))))))))) (by decide +kernel)
  have t1012 : Satisfied c 0x100000000808000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t886 (.cons t892 (.cons t891 (.cons t890 (.cons t1003 (.cons t1004 (.cons t311 (.cons t876 (.cons t575 (.cons t936 (.cons t197 (.cons t211 (.cons t223 (.cons t268 (.cons t396 (.cons t464 (.cons t1008 (.cons t1010 (.cons t959 (.cons t1011 (.cons t361 (.cons t535 (.cons t544 (.cons t748 (.cons t789 (.cons t126 (.cons t260 (.cons t866 (.cons t292 (.cons t681 (.cons t129 (.cons t81 (.cons t155 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1013 : Satisfied c 0x808000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t892 (.cons t915 (.cons t891 (.cons t899 (.cons t897 (.cons t889 (.cons t894 (.cons t888 (.cons t893 (.cons t1003 (.cons t311 (.cons t1007 (.cons t1012 (.cons t121 (.cons t208 (.cons t244 (.cons t376 (.cons t436 (.cons t210 (.cons t119 (.cons t177 (.cons t364 (.cons t124 (.cons t120 (.cons t375 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t1014 : Satisfied c 0x200000004802040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t897 (.cons t899 (.cons t891 (.cons t894 (.cons t915 (.cons t889 (.cons t311 (.cons t1013 (.cons t862 (.cons t200 (.cons t376 (.cons t436 (.cons t210 (.cons t124 (.cons t119 (.cons t177 .nil))))))))))))))))) (by decide +kernel)
  have t1015 : Satisfied c 0x210000000000040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t305 (.cons t221 (.cons t297 (.cons t370 (.cons t125 .nil))))))))))) (by decide +kernel)
  have t1016 : Satisfied c 0x1000008800040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t893 (.cons t575 (.cons t305 (.cons t1013 (.cons t873 (.cons t936 (.cons t349 (.cons t506 (.cons t130 .nil)))))))))))) (by decide +kernel)
  have t1017 : Satisfied c 0x20080808882048000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t915 (.cons t891 (.cons t897 (.cons t899 (.cons t1013 (.cons t160 (.cons t311 (.cons t122 (.cons t124 (.cons t198 .nil))))))))))) (by decide +kernel)
  have t1018 : Satisfied c 0x200000000802040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t889 (.cons t1015 (.cons t311 (.cons t1013 (.cons t862 (.cons t1014 (.cons t1016 (.cons t107 (.cons t230 (.cons t245 (.cons t269 (.cons t1017 (.cons t310 .nil)))))))))))))))))) (by decide +kernel)
  have t1019 : Satisfied c 0x801040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t893 (.cons t888 (.cons t889 (.cons t899 (.cons t898 (.cons t901 (.cons t816 (.cons t575 (.cons t552 (.cons t305 (.cons t276 (.cons t1013 (.cons t873 (.cons t812 (.cons t703 (.cons t522 (.cons t507 (.cons t936 (.cons t518 (.cons t537 (.cons t542 (.cons t208 (.cons t114 (.cons t264 (.cons t536 (.cons t543 (.cons t564 (.cons t25 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t1020 : Satisfied c 0x800140000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t888 (.cons t899 (.cons t901 (.cons t889 (.cons t896 (.cons t898 (.cons t886 (.cons t1013 (.cons t1019 (.cons t1018 (.cons t411 (.cons t365 (.cons t403 (.cons t396 (.cons t391 (.cons t296 (.cons t271 (.cons t223 (.cons t211 (.cons t311 (.cons t816 (.cons t573 (.cons t552 (.cons t305 (.cons t276 (.cons t862 (.cons t812 (.cons t703 (.cons t522 (.cons t507 (.cons t264 (.cons t536 (.cons t543 (.cons t672 (.cons t173 (.cons t131 (.cons t794 (.cons t25 (.cons t728 (.cons t525 (.cons t38 (.cons t1011 (.cons t730 .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1021 : Satisfied c 0x100000000006040000000012000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t887 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t682 (.cons t804 (.cons t678 (.cons t391 (.cons t296 (.cons t271 (.cons t246 (.cons t223 (.cons t222 (.cons t188 (.cons t816 (.cons t552 (.cons t276 (.cons t812 (.cons t703 (.cons t728 (.cons t798 (.cons t597 (.cons t651 (.cons t286 (.cons t288 (.cons t88 (.cons t64 (.cons t734 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1022 : Satisfied c 0x100000000002001000000200002000100000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t897 (.cons t899 (.cons t794 (.cons t223 (.cons t601 (.cons t492 (.cons t466 (.cons t115 .nil)))))))))) (by decide +kernel)
  have t1023 : Satisfied c 0x800040000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t889 (.cons t887 (.cons t888 (.cons t893 (.cons t901 (.cons t1013 (.cons t873 (.cons t812 (.cons t936 (.cons t276 (.cons t305 (.cons t552 (.cons t575 (.cons t816 (.cons t1019 (.cons t1018 (.cons t188 (.cons t222 (.cons t223 (.cons t246 (.cons t271 (.cons t296 (.cons t391 (.cons t365 (.cons t1020 (.cons t130 (.cons t678 (.cons t790 (.cons t804 (.cons t830 (.cons t871 (.cons t682 (.cons t1022 (.cons t30 (.cons t711 (.cons t728 (.cons t798 (.cons t597 (.cons t286 (.cons t1021 (.cons t88 (.cons t531 (.cons t729 (.cons t855 (.cons t92 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1024 : Satisfied c 0x802200000000211000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t893 (.cons t889 (.cons t891 (.cons t897 (.cons t888 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t317 (.cons t328 (.cons t827 (.cons t741 (.cons t871 (.cons t957 (.cons t388 (.cons t682 (.cons t521 (.cons t794 (.cons t1023 (.cons t1013 (.cons t936 (.cons t152 (.cons t781 (.cons t212 (.cons t125 (.cons t223 (.cons t115 (.cons t124 (.cons t452 (.cons t361 (.cons t10 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1025 : Satisfied c 0x802200000000201000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t896 (.cons t898 (.cons t901 (.cons t891 (.cons t897 (.cons t899 (.cons t871 (.cons t964 (.cons t960 (.cons t957 (.cons t682 (.cons t1013 (.cons t827 (.cons t328 (.cons t317 (.cons t517 (.cons t1024 (.cons t30 (.cons t686 (.cons t330 (.cons t124 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t1026 : Satisfied c 0x20802020000041222000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t899 (.cons t896 (.cons t898 (.cons t888 (.cons t1013 (.cons t289 (.cons t215 (.cons t675 (.cons t428 (.cons t388 (.cons t682 (.cons t521 (.cons t871 (.cons t794 (.cons t812 (.cons t703 (.cons t523 (.cons t522 (.cons t507 (.cons t235 (.cons t340 (.cons t441 (.cons t692 (.cons t32 (.cons t37 (.cons t479 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t1027 : Satisfied c 0x2008000880220a000000220000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t899 (.cons t915 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t889 (.cons t888 (.cons t898 (.cons t1025 (.cons t871 (.cons t964 (.cons t960 (.cons t957 (.cons t682 (.cons t521 (.cons t794 (.cons t678 (.cons t1013 (.cons t522 (.cons t124 (.cons t400 (.cons t668 (.cons t408 (.cons t1026 (.cons t30 (.cons t146 (.cons t312 (.cons t246 (.cons t556 (.cons t824 (.cons t122 (.cons t125 (.cons t355 (.cons t612 (.cons t742 (.cons t792 (.cons t47 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1028 : Satisfied c 0x20040000006202000000220000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t888 (.cons t889 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t871 (.cons t964 (.cons t960 (.cons t957 (.cons t682 (.cons t862 (.cons t177 (.cons t269 (.cons t686 (.cons t30 (.cons t312 (.cons t246 (.cons t107 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t1029 : Satisfied c 0x20000000006204000000200000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t896 (.cons t901 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t897 (.cons t899 (.cons t871 (.cons t794 (.cons t862 (.cons t310 (.cons t411 (.cons t125 (.cons t707 (.cons t250 (.cons t107 (.cons t455 (.cons t721 (.cons t131 .nil)))))))))))))))))))))) (by decide +kernel)
  have t1030 : Satisfied c 0x20080008802200000000220000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t891 (.cons t899 (.cons t888 (.cons t893 (.cons t897 (.cons t901 (.cons t896 (.cons t898 (.cons t1013 (.cons t1029 (.cons t1025 (.cons t871 (.cons t957 (.cons t682 (.cons t794 (.cons t812 (.cons t703 (.cons t522 (.cons t1027 (.cons t124 (.cons t343 (.cons t581 (.cons t584 (.cons t428 (.cons t125 (.cons t520 (.cons t492 (.cons t37 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t1031 : Satisfied c 0x20000008802200000000220000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t1013 (.cons t1030 (.cons t362 (.cons t1028 .nil))))) (by decide +kernel)
  have t1032 : Satisfied c 0x8802200000000220000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1025 (.cons t871 (.cons t964 (.cons t960 (.cons t957 (.cons t682 (.cons t1013 (.cons t1031 (.cons t321 (.cons t324 (.cons t330 (.cons t29 .nil)))))))))))))))))) (by decide +kernel)
  have t1033 : Satisfied c 0x10000000802200000000210000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t893 (.cons t889 (.cons t896 (.cons t898 (.cons t901 (.cons t897 (.cons t891 (.cons t899 (.cons t288 (.cons t304 (.cons t728 (.cons t719 (.cons t711 (.cons t1025 (.cons t871 (.cons t957 (.cons t388 (.cons t682 (.cons t521 (.cons t794 (.cons t1023 (.cons t1013 (.cons t850 (.cons t812 (.cons t703 (.cons t522 (.cons t936 (.cons t223 (.cons t336 (.cons t430 (.cons t437 (.cons t125 (.cons t752 (.cons t327 (.cons t250 (.cons t37 (.cons t10 (.cons t777 (.cons t224 (.cons t721 (.cons t881 (.cons t118 (.cons t127 (.cons t316 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1034 : Satisfied c 0x200000008802200000000200000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t893 (.cons t896 (.cons t901 (.cons t899 (.cons t891 (.cons t889 (.cons t886 (.cons t894 (.cons t897 (.cons t915 (.cons t1032 (.cons t1033 (.cons t212 (.cons t304 (.cons t1013 (.cons t781 (.cons t711 (.cons t871 (.cons t957 (.cons t521 (.cons t794 (.cons t678 (.cons t650 (.cons t862 (.cons t812 (.cons t523 (.cons t936 (.cons t125 (.cons t799 (.cons t397 (.cons t707 (.cons t250 (.cons t180 (.cons t99 (.cons t568 (.cons t721 (.cons t140 (.cons t119 (.cons t230 (.cons t763 (.cons t245 (.cons t269 (.cons t54 (.cons t122 (.cons t713 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1035 : Satisfied c 0x8802200000000200000000100000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t893 (.cons t896 (.cons t901 (.cons t887 (.cons t886 (.cons t891 (.cons t897 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t888 (.cons t1023 (.cons t1013 (.cons t862 (.cons t812 (.cons t703 (.cons t548 (.cons t678 (.cons t794 (.cons t804 (.cons t871 (.cons t521 (.cons t682 (.cons t957 (.cons t960 (.cons t964 (.cons t1025 (.cons t1032 (.cons t728 (.cons t829 (.cons t304 (.cons t286 (.cons t288 (.cons t212 (.cons t1033 (.cons t1034 (.cons t188 (.cons t246 (.cons t403 (.cons t661 (.cons t597 (.cons t66 (.cons t151 (.cons t688 (.cons t734 (.cons t770 (.cons t692 (.cons t452 (.cons t140 (.cons t88 (.cons t504 (.cons t139 (.cons t786 (.cons t124 (.cons t77 (.cons t675 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1036 : Satisfied c 0x20000000802200000000010004000200000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t889 (.cons t888 (.cons t894 (.cons t915 (.cons t893 (.cons t891 (.cons t900 (.cons t896 (.cons t898 (.cons t901 (.cons t886 (.cons t899 (.cons t204 (.cons t499 (.cons t318 (.cons t711 (.cons t1013 (.cons t445 (.cons t593 (.cons t836 (.cons t818 (.cons t765 (.cons t756 (.cons t578 (.cons t1023 (.cons t862 (.cons t936 (.cons t124 (.cons t175 (.cons t177 (.cons t269 (.cons t362 (.cons t789 (.cons t265 (.cons t607 (.cons t107 (.cons t597 (.cons t676 (.cons t610 (.cons t138 (.cons t8 (.cons t9 (.cons t189 (.cons t662 (.cons t631 (.cons t117 .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1037 : Satisfied c 0x802200000000210004000200000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t893 (.cons t897 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t888 (.cons t593 (.cons t836 (.cons t818 (.cons t1023 (.cons t1013 (.cons t812 (.cons t703 (.cons t522 (.cons t936 (.cons t719 (.cons t728 (.cons t318 (.cons t446 (.cons t499 (.cons t204 (.cons t1036 (.cons t223 (.cons t321 (.cons t330 (.cons t430 (.cons t437 (.cons t125 (.cons t752 (.cons t152 (.cons t629 (.cons t38 (.cons t8 (.cons t401 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1038 : Satisfied c 0x10000000006200000000220000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t893 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t203 (.cons t221 (.cons t223 (.cons t321 (.cons t324 (.cons t330 (.cons t957 (.cons t960 (.cons t125 (.cons t30 (.cons t629 .nil))))))))))))))))))) (by decide +kernel)
  have t1039 : Satisfied c 0x21000000802000000000000004000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t818 (.cons t177 (.cons t638 (.cons t124 .nil))))))))) (by decide +kernel)
  have t1040 : Satisfied c 0x20000000802228800008000000400000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t888 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1023 (.cons t1013 (.cons t936 (.cons t814 (.cons t837 (.cons t614 (.cons t289 (.cons t124 (.cons t362 (.cons t265 (.cons t9 .nil))))))))))))))))))) (by decide +kernel)
  have t1041 : Satisfied c 0x20000400802220000000000004000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t894 (.cons t915 (.cons t893 (.cons t891 (.cons t897 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1039 (.cons t1013 (.cons t445 (.cons t593 (.cons t836 (.cons t818 (.cons t1023 (.cons t862 (.cons t936 (.cons t241 (.cons t245 (.cons t407 (.cons t408 (.cons t563 (.cons t107 (.cons t124 (.cons t309 (.cons t265 (.cons t9 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1042 : Satisfied c 0x20000000a02200000000200004000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t886 (.cons t891 (.cons t897 (.cons t899 (.cons t896 (.cons t890 (.cons t1039 (.cons t1013 (.cons t445 (.cons t593 (.cons t836 (.cons t818 (.cons t590 (.cons t440 (.cons t1023 (.cons t873 (.cons t507 (.cons t957 (.cons t960 (.cons t1040 (.cons t1041 (.cons t127 (.cons t511 (.cons t729 (.cons t736 (.cons t827 (.cons t124 (.cons t494 (.cons t595 (.cons t89 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1043 : Satisfied c 0x8802200000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t893 (.cons t886 (.cons t888 (.cons t889 (.cons t915 (.cons t892 (.cons t891 (.cons t900 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1023 (.cons t1013 (.cons t873 (.cons t862 (.cons t703 (.cons t936 (.cons t1035 (.cons t114 (.cons t440 (.cons t818 (.cons t836 (.cons t593 (.cons t445 (.cons t1037 (.cons t1038 (.cons t1042 (.cons t217 (.cons t242 (.cons t474 (.cons t194 (.cons t313 (.cons t1040 (.cons t1041 (.cons t101 (.cons t265 (.cons t595 (.cons t607 (.cons t462 (.cons t136 (.cons t8 (.cons t443 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1044 : Satisfied c 0x2100000000200004400000000200000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t897 (.cons t899 (.cons t297 (.cons t536 (.cons t141 (.cons t425 (.cons t131 .nil)))))))) (by decide +kernel)
  have t1045 : Satisfied c 0x802100000000220004000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t915 (.cons t899 (.cons t889 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t1013 (.cons t173 (.cons t672 (.cons t349 (.cons t297 (.cons t543 (.cons t536 (.cons t264 (.cons t1023 (.cons t862 (.cons t812 (.cons t836 (.cons t445 (.cons t1044 (.cons t127 (.cons t174 (.cons t245 (.cons t574 (.cons t107 (.cons t131 (.cons t246 (.cons t309 (.cons t794 (.cons t72 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1046 : Satisfied c 0x400802100000000220000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t915 (.cons t899 (.cons t889 (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t1013 (.cons t172 (.cons t672 (.cons t349 (.cons t297 (.cons t543 (.cons t536 (.cons t264 (.cons t862 (.cons t812 (.cons t174 (.cons t245 (.cons t949 (.cons t574 (.cons t107 (.cons t131 (.cons t246 (.cons t309 (.cons t794 (.cons t72 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1047 : Satisfied c 0x800802100000008200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t897 (.cons t888 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1013 (.cons t172 (.cons t173 (.cons t672 (.cons t349 (.cons t297 (.cons t543 (.cons t536 (.cons t291 (.cons t264 (.cons t1023 (.cons t936 (.cons t127 (.cons t614 (.cons t289 (.cons t425 (.cons t124 (.cons t131 (.cons t361 (.cons t362 (.cons t265 (.cons t501 (.cons t583 (.cons t7 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1048 : Satisfied c 0x802100000004020008000000100000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t435 (.cons t698 (.cons t1013 (.cons t172 (.cons t672 (.cons t297 (.cons t218 (.cons t522 (.cons t872 (.cons t428 (.cons t124 (.cons t58 (.cons t292 .nil))))))))))))))))))))))) (by decide +kernel)
  have t1049 : Satisfied c 0x20000000206000000020202020000020202200002000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t897 (.cons t899 (.cons t888 (.cons t889 (.cons t896 (.cons t898 (.cons t812 (.cons t703 (.cons t522 (.cons t131 (.cons t762 (.cons t583 (.cons t37 .nil)))))))))))))) (by decide +kernel)
  have t1050 : Satisfied c 0x8802000000000220000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t886 (.cons t900 (.cons t891 (.cons t915 (.cons t892 (.cons t1013 (.cons t1043 (.cons t173 (.cons t672 (.cons t297 (.cons t564 (.cons t543 (.cons t536 (.cons t264 (.cons t1023 (.cons t862 (.cons t936 (.cons t1045 (.cons t1046 (.cons t1047 (.cons t316 (.cons t451 (.cons t685 (.cons t698 (.cons t828 (.cons t435 (.cons t320 (.cons t772 (.cons t1048 (.cons t1049 (.cons t683 (.cons t588 (.cons t138 (.cons t414 (.cons t533 (.cons t128 (.cons t101 (.cons t306 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1051 : Satisfied c 0x8802000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t898 (.cons t891 (.cons t899 (.cons t886 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t1013 (.cons t812 (.cons t703 (.cons t522 (.cons t1043 (.cons t264 (.cons t536 (.cons t543 (.cons t564 (.cons t297 (.cons t349 (.cons t672 (.cons t173 (.cons t172 (.cons t1050 (.cons t719 (.cons t728 (.cons t318 (.cons t446 (.cons t525 (.cons t1049 (.cons t38 (.cons t124 (.cons t715 (.cons t655 (.cons t642 (.cons t66 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1052 : Satisfied c 0x802102000000110000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t894 (.cons t893 (.cons t896 (.cons t901 (.cons t891 (.cons t897 (.cons t899 (.cons t886 (.cons t1013 (.cons t172 (.cons t349 (.cons t297 (.cons t543 (.cons t536 (.cons t264 (.cons t500 (.cons t419 (.cons t812 (.cons t703 (.cons t728 (.cons t525 (.cons t66 (.cons t124 (.cons t642 .nil)))))))))))))))))))))))))) (by decide +kernel)
  have t1053 : Satisfied c 0x802100000000120000000000001000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t897 (.cons t901 (.cons t891 (.cons t899 (.cons t889 (.cons t886 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t315 (.cons t1013 (.cons t172 (.cons t173 (.cons t672 (.cons t349 (.cons t297 (.cons t543 (.cons t264 (.cons t473 (.cons t434 (.cons t500 (.cons t419 (.cons t718 (.cons t1023 (.cons t812 (.cons t522 (.cons t451 (.cons t581 (.cons t742 (.cons t724 (.cons t71 (.cons t127 (.cons t774 (.cons t814 (.cons t289 (.cons t141 (.cons t56 (.cons t60 (.cons t251 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1054 : Satisfied c 0x802100000000120000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t894 (.cons t897 (.cons t901 (.cons t888 (.cons t893 (.cons t896 (.cons t898 (.cons t1013 (.cons t672 (.cons t349 (.cons t297 (.cons t543 (.cons t536 (.cons t264 (.cons t773 (.cons t473 (.cons t500 (.cons t419 (.cons t883 (.cons t489 (.cons t812 (.cons t703 (.cons t522 (.cons t1053 (.cons t68 (.cons t343 (.cons t714 (.cons t802 (.cons t803 (.cons t91 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1055 : Satisfied c 0x802100000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t888 (.cons t886 (.cons t915 (.cons t893 (.cons t892 (.cons t898 (.cons t1013 (.cons t773 (.cons t473 (.cons t434 (.cons t500 (.cons t489 (.cons t873 (.cons t536 (.cons t297 (.cons t172 (.cons t1054 (.cons t829 (.cons t525 (.cons t1052 (.cons t124 (.cons t343 (.cons t697 (.cons t838 (.cons t55 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t1056 : Satisfied c 0x802001000000110000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t886 (.cons t899 (.cons t915 (.cons t893 (.cons t892 (.cons t898 (.cons t888 (.cons t499 (.cons t304 (.cons t829 (.cons t711 (.cons t153 (.cons t1013 (.cons t773 (.cons t473 (.cons t434 (.cons t500 (.cons t489 (.cons t467 (.cons t873 (.cons t343 (.cons t697 (.cons t362 (.cons t321 (.cons t288 (.cons t545 (.cons t124 (.cons t668 (.cons t838 (.cons t135 (.cons t55 (.cons t688 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1057 : Satisfied c 0x2000888800000000000012000800002000020000802000022000000028000000220 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t894 (.cons t896 (.cons t899 (.cons t499 (.cons t1013 (.cons t780 (.cons t719 (.cons t711 (.cons t1023 (.cons t523 (.cons t135 (.cons t127 (.cons t192 (.cons t352 (.cons t94 .nil)))))))))))))))))) (by decide +kernel)
  have t1058 : Satisfied c 0x80000802800000000110022000800000000002022002000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t899 (.cons t890 (.cons t889 (.cons t886 (.cons t898 (.cons t1056 (.cons t154 (.cons t829 (.cons t728 (.cons t153 (.cons t473 (.cons t419 (.cons t718 (.cons t712 (.cons t702 (.cons t489 (.cons t1023 (.cons t1013 (.cons t862 (.cons t522 (.cons t77 (.cons t75 (.cons t663 (.cons t424 (.cons t47 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t1059 : Satisfied c 0x1080000802800000000110002000800000000002222000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t888 (.cons t1013 (.cons t781 (.cons t728 (.cons t719 (.cons t512 (.cons t773 (.cons t718 (.cons t700 (.cons t489 (.cons t467 (.cons t703 (.cons t680 (.cons t1058 (.cons t618 (.cons t753 (.cons t19 .nil))))))))))))))))))) (by decide +kernel)
  have t1060 : Satisfied c 0x20000008802000000000010000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t897 (.cons t886 (.cons t888 (.cons t889 (.cons t899 (.cons t1051 (.cons t831 (.cons t499 (.cons t304 (.cons t711 (.cons t153 (.cons t434 (.cons t883 (.cons t712 (.cons t702 (.cons t700 (.cons t467 (.cons t338 (.cons t688 (.cons t805 (.cons t809 (.cons t553 (.cons t224 (.cons t699 (.cons t234 (.cons t124 (.cons t642 (.cons t675 (.cons t881 (.cons t408 (.cons t1059 (.cons t135 (.cons t1057 (.cons t366 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1061 : Satisfied c 0x20000082020008000000800200080020008002000000200000000000000000000000 :=
    rup_sound (.cons t886 (.cons t898 (.cons t896 (.cons t892 (.cons t893 (.cons t915 (.cons t55 (.cons t57 (.cons t849 .nil))))))))) (by decide +kernel)
  have t1062 : Satisfied c 0x20000000802008000000000000040000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t899 (.cons t1013 (.cons t838 (.cons t494 (.cons t124 .nil)))))))) (by decide +kernel)
  have t1063 : Satisfied c 0x20040000802000000000110000000020000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t896 (.cons t901 (.cons t894 (.cons t915 (.cons t893 (.cons t888 (.cons t886 (.cons t889 (.cons t891 (.cons t899 (.cons t1013 (.cons t773 (.cons t473 (.cons t829 (.cons t500 (.cons t434 (.cons t304 (.cons t873 (.cons t489 (.cons t1062 (.cons t1061 (.cons t530 (.cons t1056 (.cons t499 (.cons t728 (.cons t153 (.cons t359 (.cons t419 (.cons t1023 (.cons t862 (.cons t812 (.cons t703 (.cons t177 (.cons t269 (.cons t66 (.cons t107 (.cons t682 (.cons t837 (.cons t407 (.cons t320 (.cons t113 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1064 : Satisfied c 0x2000000802000000040110000000020000000000020000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t891 (.cons t899 (.cons t1013 (.cons t289 (.cons t408 (.cons t1056 (.cons t499 (.cons t728 (.cons t153 (.cons t500 (.cons t419 (.cons t1023 (.cons t812 (.cons t703 (.cons t66 (.cons t127 (.cons t142 .nil))))))))))))))))))))))))) (by decide +kernel)
  have t1065 : Satisfied c 0x20000008802000000000010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t889 (.cons t915 (.cons t888 (.cons t894 (.cons t899 (.cons t898 (.cons t304 (.cons t829 (.cons t1013 (.cons t781 (.cons t727 (.cons t512 (.cons t1051 (.cons t773 (.cons t473 (.cons t434 (.cons t500 (.cons t419 (.cons t718 (.cons t712 (.cons t702 (.cons t489 (.cons t1023 (.cons t873 (.cons t862 (.cons t523 (.cons t507 (.cons t1060 (.cons t1062 (.cons t1061 (.cons t530 (.cons t558 (.cons t749 (.cons t799 (.cons t327 (.cons t179 (.cons t1063 (.cons t124 (.cons t675 (.cons t408 (.cons t289 (.cons t1064 (.cons t329 (.cons t463 (.cons t431 (.cons t633 (.cons t1059 (.cons t839 (.cons t794 (.cons t528 (.cons t487 (.cons t301 (.cons t34 (.cons t50 (.cons t190 (.cons t753 (.cons t665 (.cons t73 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1066 : Satisfied c 0x802800000040110002000020000000002020000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t668 (.cons t675 (.cons t1064 (.cons t177 (.cons t633 (.cons t1059 .nil)))))))) (by decide +kernel)
  have t1067 : Satisfied c 0x14000000a02002000000102000000020002000000020000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t891 (.cons t899 (.cons t886 (.cons t1013 (.cons t336 (.cons t500 (.cons t419 (.cons t1023 (.cons t812 (.cons t703 (.cons t320 (.cons t149 (.cons t66 (.cons t127 (.cons t837 .nil))))))))))))))))))))) (by decide +kernel)
  have t1068 : Satisfied c 0x8802000000000010000000020000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t915 (.cons t892 (.cons t889 (.cons t886 (.cons t894 (.cons t893 (.cons t896 (.cons t901 (.cons t890 (.cons t897 (.cons t898 (.cons t1051 (.cons t1065 (.cons t660 (.cons t579 (.cons t559 (.cons t1013 (.cons t437 (.cons t358 (.cons t336 (.cons t232 (.cons t1056 (.cons t154 (.cons t499 (.cons t728 (.cons t367 (.cons t153 (.cons t434 (.cons t290 (.cons t500 (.cons t419 (.cons t834 (.cons t771 (.cons t712 (.cons t702 (.cons t1023 (.cons t862 (.cons t812 (.cons t703 (.cons t522 (.cons t507 (.cons t1066 (.cons t1067 (.cons t120 (.cons t177 (.cons t789 (.cons t494 (.cons t66 (.cons t31 (.cons t629 (.cons t667 (.cons t708 (.cons t86 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1069 : Satisfied c 0x8802000000000010000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t889 (.cons t891 (.cons t899 (.cons t1013 (.cons t1051 (.cons t773 (.cons t712 (.cons t700 (.cons t489 (.cons t467 (.cons t1023 (.cons t703 (.cons t153 (.cons t512 (.cons t711 (.cons t728 (.cons t781 (.cons t499 (.cons t1065 (.cons t336 (.cons t559 (.cons t679 (.cons t579 (.cons t1068 (.cons t778 (.cons t805 (.cons t809 (.cons t224 (.cons t17 (.cons t696 (.cons t680 (.cons t127 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1070 : Satisfied c 0x10000008802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t886 (.cons t915 (.cons t892 (.cons t889 (.cons t894 (.cons t893 (.cons t897 (.cons t901 (.cons t891 (.cons t900 (.cons t1051 (.cons t234 (.cons t699 (.cons t805 (.cons t688 (.cons t338 (.cons t1069 (.cons t434 (.cons t500 (.cons t419 (.cons t834 (.cons t718 (.cons t712 (.cons t489 (.cons t1013 (.cons t862 (.cons t232 (.cons t321 (.cons t336 (.cons t437 (.cons t858 (.cons t652 (.cons t101 (.cons t332 (.cons t779 (.cons t149 (.cons t666 (.cons t63 (.cons t548 (.cons t140 (.cons t707 (.cons t139 (.cons t138 (.cons t795 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1071 : Satisfied c 0x860800aa800020000000008002000110420000008000028000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t894 (.cons t899 (.cons t890 (.cons t891 (.cons t900 (.cons t897 (.cons t898 (.cons t707 (.cons t140 (.cons t725 (.cons t332 (.cons t553 (.cons t677 (.cons t1013 (.cons t568 (.cons t1023 (.cons t862 (.cons t507 (.cons t795 (.cons t191 (.cons t171 (.cons t76 (.cons t138 (.cons t85 (.cons t820 .nil))))))))))))))))))))))))))) (by decide +kernel)
  have t1072 : Satisfied c 0x860808aa80002000000000800200011002000000a000028000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t888 (.cons t915 (.cons t779 (.cons t332 (.cons t553 (.cons t401 (.cons t688 (.cons t1013 (.cons t862 (.cons t523 (.cons t548 (.cons t707 (.cons t1071 (.cons t139 (.cons t561 (.cons t614 (.cons t238 (.cons t416 (.cons t421 (.cons t49 .nil)))))))))))))))))))))) (by decide +kernel)
  have t1073 : Satisfied c 0x82000808802000000000000000000010000000000000020000000000000000000000 :=
    rup_sound (.cons t886 (.cons t915 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t889 (.cons t888 (.cons t891 (.cons t899 (.cons t1070 (.cons t1051 (.cons t234 (.cons t699 (.cons t805 (.cons t338 (.cons t1069 (.cons t1013 (.cons t359 (.cons t473 (.cons t434 (.cons t290 (.cons t500 (.cons t419 (.cons t834 (.cons t718 (.cons t489 (.cons t1023 (.cons t862 (.cons t107 (.cons t320 (.cons t550 (.cons t666 (.cons t1072 (.cons t65 (.cons t317 (.cons t242 (.cons t390 (.cons t127 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1074 : Satisfied c 0x42000008802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t891 (.cons t897 (.cons t915 (.cons t892 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t888 (.cons t1070 (.cons t1051 (.cons t234 (.cons t699 (.cons t553 (.cons t1069 (.cons t1055 (.cons t1013 (.cons t359 (.cons t473 (.cons t419 (.cons t718 (.cons t702 (.cons t1023 (.cons t873 (.cons t862 (.cons t812 (.cons t230 (.cons t310 (.cons t346 (.cons t417 (.cons t422 (.cons t649 (.cons t775 (.cons t124 (.cons t675 (.cons t46 (.cons t77 (.cons t685 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1075 : Satisfied c 0x2000000800200800008120020000810000000000000010000000000000000000000 :=
    rup_sound (.cons t889 (.cons t886 (.cons t915 (.cons t892 (.cons t888 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t272 (.cons t587 (.cons t234 (.cons t699 (.cons t553 (.cons t1013 (.cons t359 (.cons t473 (.cons t419 (.cons t718 (.cons t702 (.cons t1023 (.cons t873 (.cons t862 (.cons t812 (.cons t46 (.cons t484 (.cons t764 (.cons t75 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t1076 : Satisfied c 0x2000008802000000000000000000010000000000000010000000000000000000000 :=
    rup_sound (.cons t886 (.cons t915 (.cons t889 (.cons t888 (.cons t900 (.cons t891 (.cons t899 (.cons t898 (.cons t894 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t1070 (.cons t1013 (.cons t1051 (.cons t359 (.cons t862 (.cons t1074 (.cons t107 (.cons t725 (.cons t666 (.cons t779 (.cons t320 (.cons t332 (.cons t234 (.cons t699 (.cons t553 (.cons t805 (.cons t1069 (.cons t1055 (.cons t434 (.cons t290 (.cons t500 (.cons t419 (.cons t834 (.cons t771 (.cons t718 (.cons t712 (.cons t489 (.cons t703 (.cons t507 (.cons t439 (.cons t690 (.cons t386 (.cons t272 (.cons t1075 (.cons t478 (.cons t675 (.cons t138 (.cons t124 (.cons t84 (.cons t140 (.cons t731 (.cons t67 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1077 : Satisfied c 0x2000008802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t894 (.cons t893 (.cons t889 (.cons t886 (.cons t915 (.cons t892 (.cons t898 (.cons t1070 (.cons t1069 (.cons t1051 (.cons t1055 (.cons t1013 (.cons t359 (.cons t419 (.cons t702 (.cons t873 (.cons t862 (.cons t812 (.cons t1074 (.cons t107 (.cons t332 (.cons t320 (.cons t1076 (.cons t1073 (.cons t800 (.cons t949 (.cons t541 (.cons t216 (.cons t46 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1078 : Satisfied c 0x408802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t899 (.cons t888 (.cons t889 (.cons t890 (.cons t1070 (.cons t1077 (.cons t1039 (.cons t721 (.cons t1051 (.cons t234 (.cons t699 (.cons t1069 (.cons t834 (.cons t1013 (.cons t812 (.cons t523 (.cons t522 (.cons t507 (.cons t408 (.cons t800 (.cons t541 (.cons t124 (.cons t328 (.cons t592 (.cons t275 (.cons t369 (.cons t606 (.cons t3 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1079 : Satisfied c 0x1000820820824800800020020000800000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t899 (.cons t1013 (.cons t308 (.cons t523 (.cons t507 (.cons t592 (.cons t526 (.cons t33 .nil)))))))))) (by decide +kernel)
  have t1080 : Satisfied c 0x4000008802000000000000000000810000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t886 (.cons t899 (.cons t890 (.cons t888 (.cons t725 (.cons t1013 (.cons t320 (.cons t332 (.cons t1078 (.cons t1070 (.cons t1077 (.cons t1039 (.cons t721 (.cons t308 (.cons t1051 (.cons t234 (.cons t699 (.cons t553 (.cons t401 (.cons t1069 (.cons t1055 (.cons t473 (.cons t290 (.cons t500 (.cons t419 (.cons t834 (.cons t812 (.cons t523 (.cons t522 (.cons t507 (.cons t1079 (.cons t1062 (.cons t124 (.cons t1040 (.cons t827 (.cons t628 (.cons t33 (.cons t3 (.cons t484 (.cons t950 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1081 : Satisfied c 0x80000008802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t892 (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t888 (.cons t915 (.cons t890 (.cons t1078 (.cons t1077 (.cons t721 (.cons t1070 (.cons t1051 (.cons t699 (.cons t553 (.cons t401 (.cons t688 (.cons t338 (.cons t434 (.cons t419 (.cons t1023 (.cons t1013 (.cons t862 (.cons t101 (.cons t332 (.cons t779 (.cons t1080 (.cons t171 (.cons t675 (.cons t416 (.cons t139 (.cons t124 (.cons t557 (.cons t576 (.cons t526 (.cons t53 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1082 : Satisfied c 0x8802000000000000000000010000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t888 (.cons t899 (.cons t1069 (.cons t1051 (.cons t290 (.cons t500 (.cons t419 (.cons t1013 (.cons t523 (.cons t507 (.cons t401 (.cons t553 (.cons t699 (.cons t1070 (.cons t1077 (.cons t308 (.cons t1078 (.cons t1081 (.cons t310 (.cons t346 (.cons t422 (.cons t649 (.cons t124 (.cons t675 (.cons t289 (.cons t33 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t1083 : Satisfied c 0x21000808802008800000800000000800000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t886 (.cons t899 (.cons t888 (.cons t915 (.cons t1013 (.cons t463 (.cons t308 (.cons t1051 (.cons t680 (.cons t532 (.cons t329 (.cons t177 (.cons t1082 (.cons t1069 (.cons t773 (.cons t473 (.cons t434 (.cons t290 (.cons t500 (.cons t419 (.cons t718 (.cons t712 (.cons t700 (.cons t489 (.cons t467 (.cons t1023 (.cons t873 (.cons t862 (.cons t703 (.cons t523 (.cons t507 (.cons t1062 (.cons t124 (.cons t1061 (.cons t642 (.cons t668 (.cons t289 (.cons t480 (.cons t633 (.cons t799 (.cons t431 (.cons t596 (.cons t32 (.cons t753 (.cons t649 (.cons t18 (.cons t50 (.cons t301 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1084 : Satisfied c 0x11000888800000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t915 (.cons t892 (.cons t177 (.cons t1013 (.cons t862 (.cons t232 (.cons t149 (.cons t101 .nil)))))))))) (by decide +kernel)
  have t1085 : Satisfied c 0x1000808802008000000000000000800000000000000000000000000000000000000 :=
    rup_sound (.cons t891 (.cons t897 (.cons t899 (.cons t889 (.cons t888 (.cons t890 (.cons t915 (.cons t1051 (.cons t434 (.cons t1084 (.cons t1039 (.cons t1013 (.cons t463 (.cons t329 (.cons t177 (.cons t354 (.cons t523 (.cons t1062 (.cons t124 (.cons t215 (.cons t1083 (.cons t706 (.cons t484 (.cons t238 (.cons t155 (.cons t41 (.cons t110 (.cons t490 .nil)))))))))))))))))))))))))))) (by decide +kernel)
  have t1086 : Satisfied c 0x1000808802000000000000000000800000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t915 (.cons t892 (.cons t889 (.cons t1013 (.cons t463 (.cons t1051 (.cons t329 (.cons t177 (.cons t1069 (.cons t434 (.cons t290 (.cons t500 (.cons t419 (.cons t862 (.cons t1085 (.cons t310 (.cons t369 (.cons t101 (.cons t1079 (.cons t332 .nil)))))))))))))))))))))) (by decide +kernel)
  have t1087 : Satisfied c 0x1000808802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t897 (.cons t899 (.cons t888 (.cons t891 (.cons t892 (.cons t889 (.cons t915 (.cons t1013 (.cons t463 (.cons t1051 (.cons t329 (.cons t177 (.cons t434 (.cons t1023 (.cons t862 (.cons t523 (.cons t936 (.cons t1084 (.cons t1086 (.cons t675 (.cons t124 (.cons t576 (.cons t592 (.cons t310 (.cons t275 (.cons t526 (.cons t101 (.cons t128 (.cons t332 (.cons t416 (.cons t624 (.cons t52 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1088 : Satisfied c 0x1000008802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t897 (.cons t888 (.cons t899 (.cons t890 (.cons t889 (.cons t1082 (.cons t1069 (.cons t1051 (.cons t1055 (.cons t290 (.cons t500 (.cons t419 (.cons t834 (.cons t1013 (.cons t812 (.cons t523 (.cons t522 (.cons t507 (.cons t177 (.cons t329 (.cons t455 (.cons t308 (.cons t463 (.cons t1087 (.cons t408 (.cons t800 (.cons t541 (.cons t336 (.cons t1041 (.cons t124 (.cons t328 (.cons t592 (.cons t275 (.cons t526 (.cons t369 (.cons t606 (.cons t32 (.cons t3 (.cons t327 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1089 : Satisfied c 0x202000420004200000000020000000002000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t894 (.cons t893 (.cons t889 (.cons t915 (.cons t892 (.cons t898 (.cons t873 (.cons t862 (.cons t812 (.cons t245 (.cons t800 (.cons t866 (.cons t541 (.cons t336 (.cons t107 (.cons t332 (.cons t220 (.cons t46 .nil)))))))))))))))))))) (by decide +kernel)
  have t1090 : Satisfied c 0x24000008802000800000000080000800000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t915 (.cons t898 (.cons t888 (.cons t889 (.cons t892 (.cons t891 (.cons t900 (.cons t1013 (.cons t1051 (.cons t702 (.cons t419 (.cons t359 (.cons t1055 (.cons t1069 (.cons t1088 (.cons t1089 (.cons t290 (.cons t1023 (.cons t873 (.cons t862 (.cons t812 (.cons t936 (.cons t320 (.cons t550 (.cons t46 (.cons t484 (.cons t230 (.cons t623 (.cons t624 (.cons t128 (.cons t529 (.cons t275 (.cons t136 (.cons t1040 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1091 : Satisfied c 0x20000008802000800000000080000800000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t894 (.cons t888 (.cons t889 (.cons t892 (.cons t898 (.cons t915 (.cons t1013 (.cons t1051 (.cons t702 (.cons t419 (.cons t359 (.cons t1055 (.cons t1069 (.cons t1088 (.cons t1089 (.cons t873 (.cons t862 (.cons t812 (.cons t1090 (.cons t119 (.cons t230 (.cons t282 (.cons t310 (.cons t269 (.cons t46 (.cons t122 (.cons t546 .nil))))))))))))))))))))))))))))) (by decide +kernel)
  have t1092 : Satisfied c 0x20000008802000800000000000000800000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t894 (.cons t915 (.cons t893 (.cons t891 (.cons t900 (.cons t1088 (.cons t1013 (.cons t1051 (.cons t359 (.cons t434 (.cons t834 (.cons t862 (.cons t1091 (.cons t414 (.cons t801 (.cons t417 (.cons t107 (.cons t666 (.cons t722 (.cons t138 .nil)))))))))))))))))))))) (by decide +kernel)
  have t1093 : Satisfied c 0x4000000000000800000100040000000000000800000000000000000000000800000 :=
    rup_sound (.cons t886 (.cons t889 (.cons t891 (.cons t900 (.cons t434 (.cons t834 (.cons t666 (.cons t722 (.cons t138 .nil))))))))) (by decide +kernel)
  have t1094 : Satisfied c 0x10000808800000800000100040000800000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t915 (.cons t892 (.cons t891 (.cons t900 (.cons t886 (.cons t889 (.cons t890 (.cons t858 (.cons t1013 (.cons t437 (.cons t232 (.cons t434 (.cons t834 (.cons t354 (.cons t862 (.cons t523 (.cons t414 (.cons t747 (.cons t758 (.cons t576 (.cons t554 (.cons t205 (.cons t639 (.cons t1093 (.cons t101 (.cons t789 (.cons t494 (.cons t138 (.cons t578 (.cons t817 (.cons t793 (.cons t40 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1095 : Satisfied c 0x10040000800000800000100080000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t892 (.cons t889 (.cons t890 (.cons t900 (.cons t858 (.cons t1013 (.cons t437 (.cons t232 (.cons t434 (.cons t834 (.cons t1023 (.cons t936 (.cons t789 (.cons t501 (.cons t695 (.cons t505 (.cons t494 (.cons t138 (.cons t842 (.cons t817 (.cons t825 (.cons t510 (.cons t128 (.cons t413 (.cons t810 (.cons t813 (.cons t624 (.cons t258 (.cons t48 .nil))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1096 : Satisfied c 0x8802000800000000000000800000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t915 (.cons t892 (.cons t888 (.cons t886 (.cons t894 (.cons t899 (.cons t898 (.cons t890 (.cons t1013 (.cons t1051 (.cons t702 (.cons t419 (.cons t359 (.cons t1055 (.cons t1069 (.cons t1088 (.cons t1089 (.cons t473 (.cons t434 (.cons t718 (.cons t1023 (.cons t873 (.cons t862 (.cons t812 (.cons t1092 (.cons t232 (.cons t430 (.cons t660 (.cons t1094 (.cons t1095 (.cons t120 (.cons t320 (.cons t46 (.cons t161 (.cons t484 (.cons t710 (.cons t764 (.cons t75 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1097 : Satisfied c 0x880004000400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t915 (.cons t892 (.cons t862 (.cons t361 (.cons t332 (.cons t422 (.cons t120 .nil)))))))))) (by decide +kernel)
  have t1098 : Satisfied c 0x8a000808800000000000100000000400000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t894 (.cons t893 (.cons t891 (.cons t915 (.cons t892 (.cons t1013 (.cons t434 (.cons t1097 (.cons t359 (.cons t862 (.cons t107 (.cons t101 (.cons t708 (.cons t1095 .nil))))))))))))))) (by decide +kernel)
  have t1099 : Satisfied c 0x40000000802000000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t897 (.cons t899 (.cons t1013 (.cons t232 (.cons t310 (.cons t269 (.cons t124 .nil))))))))) (by decide +kernel)
  have t1100 : Satisfied c 0x6000800800004000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t899 (.cons t1013 (.cons t320 (.cons t1023 (.cons t936 (.cons t328 (.cons t592 (.cons t952 (.cons t127 .nil)))))))))))) (by decide +kernel)
  have t1101 : Satisfied c 0x2000800200080000018100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t891 (.cons t899 (.cons t181 (.cons t837 (.cons t127 .nil)))))) (by decide +kernel)
  have t1102 : Satisfied c 0x8802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t888 (.cons t896 (.cons t898 (.cons t901 (.cons t889 (.cons t891 (.cons t899 (.cons t1023 (.cons t1013 (.cons t936 (.cons t1051 (.cons t702 (.cons t419 (.cons t290 (.cons t434 (.cons t359 (.cons t1055 (.cons t1069 (.cons t1088 (.cons t1089 (.cons t1097 (.cons t1096 (.cons t840 (.cons t675 (.cons t325 (.cons t1099 (.cons t1098 (.cons t320 (.cons t416 (.cons t1100 (.cons t954 (.cons t1101 (.cons t8 (.cons t317 (.cons t390 (.cons t127 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1103 : Satisfied c 0x800802000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t892 (.cons t889 (.cons t888 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1055 (.cons t434 (.cons t290 (.cons t1102 (.cons t210 (.cons t860 (.cons t436 (.cons t1013 (.cons t365 (.cons t200 (.cons t1023 (.cons t862 (.cons t936 (.cons t1097 (.cons t120 (.cons t177 (.cons t362 (.cons t265 (.cons t219 (.cons t107 (.cons t372 (.cons t437 (.cons t10 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1104 : Satisfied c 0x400802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t897 (.cons t899 (.cons t1102 (.cons t436 (.cons t1013 (.cons t200 (.cons t186 (.cons t336 (.cons t124 .nil))))))))))) (by decide +kernel)
  have t1105 : Satisfied c 0x80000802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t915 (.cons t892 (.cons t891 (.cons t897 (.cons t899 (.cons t1104 (.cons t1103 (.cons t1102 (.cons t210 (.cons t860 (.cons t436 (.cons t433 (.cons t1013 (.cons t200 (.cons t862 (.cons t936 (.cons t120 (.cons t124 (.cons t977 (.cons t1038 .nil))))))))))))))))))))) (by decide +kernel)
  have t1106 : Satisfied c 0x802000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t888 (.cons t1013 (.cons t862 (.cons t1102 (.cons t365 (.cons t433 (.cons t860 (.cons t210 (.cons t1104 (.cons t1103 (.cons t1105 (.cons t177 (.cons t107 (.cons t297 (.cons t1038 .nil)))))))))))))))))))) (by decide +kernel)
  have t1107 : Satisfied c 0x40000800000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t1106 (.cons t335 (.cons t323 (.cons t268 (.cons t1013 (.cons t862 (.cons t269 (.cons t283 (.cons t107 .nil))))))))))))))) (by decide +kernel)
  have t1108 : Satisfied c 0x40000800800000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t886 (.cons t915 (.cons t893 (.cons t897 (.cons t888 (.cons t889 (.cons t896 (.cons t899 (.cons t898 (.cons t901 (.cons t1107 (.cons t1106 (.cons t335 (.cons t268 (.cons t208 (.cons t542 (.cons t537 (.cons t518 (.cons t1013 (.cons t144 (.cons t812 (.cons t522 (.cons t507 (.cons t230 (.cons t310 (.cons t313 (.cons t122 (.cons t125 (.cons t355 (.cons t227 (.cons t264 (.cons t536 (.cons t543 (.cons t564 (.cons t26 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1109 : Satisfied c 0x800800000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t894 (.cons t891 (.cons t915 (.cons t892 (.cons t889 (.cons t893 (.cons t897 (.cons t896 (.cons t901 (.cons t1107 (.cons t1106 (.cons t335 (.cons t323 (.cons t268 (.cons t542 (.cons t1013 (.cons t862 (.cons t1108 (.cons t107 (.cons t120 (.cons t221 (.cons t248 (.cons t125 .nil)))))))))))))))))))))))) (by decide +kernel)
  have t1110 : Satisfied c 0x400800000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t891 (.cons t894 (.cons t915 (.cons t893 (.cons t1106 (.cons t335 (.cons t323 (.cons t268 (.cons t1013 (.cons t862 (.cons t245 (.cons t336 (.cons t107 .nil))))))))))))))) (by decide +kernel)
  have t1111 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t889 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t886 (.cons t1013 (.cons t522 (.cons t862 (.cons t873 (.cons t1106 (.cons t144 (.cons t518 (.cons t542 (.cons t201 (.cons t335 (.cons t145 (.cons t1107 (.cons t1110 (.cons t1109 (.cons t339 (.cons t489 (.cons t434 (.cons t345 (.cons t120 (.cons t310 (.cons t429 (.cons t346 (.cons t60 (.cons t57 (.cons t838 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1112 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t889 (.cons t207 .nil))) (by decide +kernel)
  have t1113 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t888 (.cons t229 .nil))) (by decide +kernel)
  have t1114 : Satisfied c 0x100000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t888 (.cons t458 .nil))) (by decide +kernel)
  have t1115 : Satisfied c 0x4000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t888 (.cons t461 .nil))) (by decide +kernel)
  have t1116 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t889 (.cons t483 .nil))) (by decide +kernel)
  have t1117 : Satisfied c 0x1000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t886 (.cons t723 .nil))) (by decide +kernel)
  have t1118 : Satisfied c 0x10000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t886 (.cons t811 .nil))) (by decide +kernel)
  have t1119 : Satisfied c 0x400000000000000000000 :=
    rup_sound (.cons t1111 (.cons t886 (.cons t853 .nil))) (by decide +kernel)
  have t1120 : Satisfied c 0x4000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t870 .nil)) (by decide +kernel)
  have t1121 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1111 (.cons t889 (.cons t209 .nil))) (by decide +kernel)
  have t1122 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t892 (.cons t1112 (.cons t893 (.cons t897 (.cons t1114 (.cons t896 (.cons t901 (.cons t886 (.cons t915 (.cons t1121 (.cons t900 (.cons t891 (.cons t1115 (.cons t899 (.cons t888 (.cons t889 (.cons t1111 (.cons t890 (.cons t1119 (.cons t210 (.cons t211 (.cons t230 (.cons t282 (.cons t310 (.cons t313 (.cons t384 (.cons t109 (.cons t125 (.cons t523 (.cons t850 (.cons t245 (.cons t269 (.cons t354 (.cons t387 (.cons t757 (.cons t570 (.cons t643 (.cons t122 (.cons t614 (.cons t691 (.cons t879 (.cons t716 (.cons t410 (.cons t136 (.cons t127 (.cons t835 (.cons t788 (.cons t782 (.cons t440 (.cons t426 (.cons t35 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1123 : Satisfied c 0x100800000000000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t915 (.cons t1122 (.cons t888 (.cons t889 (.cons t886 (.cons t1121 (.cons t892 (.cons t1115 (.cons t891 (.cons t1111 (.cons t314 (.cons t834 (.cons t434 (.cons t359 (.cons t120 (.cons t243 (.cons t361 (.cons t374 (.cons t447 (.cons t789 (.cons t126 (.cons t129 (.cons t540 .nil))))))))))))))))))))))) (by decide +kernel)
  have t1124 : Satisfied c 0x120040004000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t889 (.cons t1111 (.cons t915 (.cons t1114 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t447 (.cons t243 (.cons t175 (.cons t377 (.cons t246 (.cons t222 (.cons t433 (.cons t460 (.cons t539 (.cons t869 (.cons t61 .nil)))))))))))))))))))) (by decide +kernel)
  have t1125 : Satisfied c 0x120040000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t891 (.cons t1121 (.cons t1115 (.cons t1111 (.cons t901 (.cons t1112 (.cons t1113 (.cons t899 (.cons t889 (.cons t915 (.cons t1114 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t377 (.cons t268 (.cons t246 (.cons t222 (.cons t175 (.cons t243 (.cons t361 (.cons t362 (.cons t374 (.cons t447 (.cons t1124 (.cons t126 (.cons t676 (.cons t509 (.cons t261 (.cons t544 (.cons t12 (.cons t14 (.cons t236 (.cons t577 (.cons t499 (.cons t61 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1126 : Satisfied c 0x120000040008008000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t888 (.cons t1111 (.cons t915 (.cons t1121 (.cons t889 (.cons t897 (.cons t899 (.cons t337 (.cons t165 (.cons t1125 (.cons t377 (.cons t314 (.cons t268 (.cons t959 (.cons t122 (.cons t644 (.cons t551 (.cons t355 (.cons t452 (.cons t131 .nil)))))))))))))))))))) (by decide +kernel)
  have t1127 : Satisfied c 0x22800000008000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t894 (.cons t915 (.cons t1121 (.cons t1122 (.cons t892 (.cons t888 (.cons t1111 (.cons t886 (.cons t891 (.cons t1115 (.cons t899 (.cons t119 (.cons t1123 (.cons t314 (.cons t246 (.cons t1125 (.cons t120 (.cons t165 (.cons t194 (.cons t516 (.cons t730 (.cons t1126 (.cons t328 (.cons t486 (.cons t656 (.cons t687 (.cons t481 (.cons t1010 (.cons t96 .nil)))))))))))))))))))))))))))))) (by decide +kernel)
  have t1128 : Satisfied c 0x22800000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t899 (.cons t1115 (.cons t891 (.cons t889 (.cons t886 (.cons t888 (.cons t1120 (.cons t897 (.cons t901 (.cons t898 (.cons t896 (.cons t1113 (.cons t1112 (.cons t1111 (.cons t1114 (.cons t892 (.cons t893 (.cons t1117 (.cons t915 (.cons t1122 (.cons t1121 (.cons t894 (.cons t119 (.cons t222 (.cons t246 (.cons t268 (.cons t314 (.cons t377 (.cons t1123 (.cons t1127 (.cons t850 (.cons t873 (.cons t183 (.cons t184 (.cons t411 (.cons t1097 (.cons t120 (.cons t362 (.cons t374 (.cons t447 (.cons t265 (.cons t501 (.cons t494 (.cons t57 (.cons t822 (.cons t452 (.cons t694 (.cons t10 (.cons t137 (.cons t682 (.cons t837 (.cons t462 (.cons t741 (.cons t113 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1129 : Satisfied c 0x20800000004008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t901 (.cons t888 (.cons t897 (.cons t1112 (.cons t1122 (.cons t1121 (.cons t891 (.cons t1111 (.cons t1114 (.cons t915 (.cons t893 (.cons t892 (.cons t896 (.cons t898 (.cons t889 (.cons t1128 (.cons t177 (.cons t188 (.cons t861 (.cons t125 (.cons t434 (.cons t120 (.cons t496 (.cons t408 (.cons t329 (.cons t500 (.cons t405 (.cons t202 (.cons t522 (.cons t603 (.cons t60 (.cons t58 (.cons t450 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1130 : Satisfied c 0x20800000000008000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t901 (.cons t1114 (.cons t1122 (.cons t889 (.cons t915 (.cons t888 (.cons t891 (.cons t1121 (.cons t893 (.cons t892 (.cons t897 (.cons t1111 (.cons t1112 (.cons t1113 (.cons t896 (.cons t898 (.cons t899 (.cons t1128 (.cons t177 (.cons t188 (.cons t861 (.cons t125 (.cons t434 (.cons t120 (.cons t394 (.cons t545 (.cons t329 (.cons t500 (.cons t305 (.cons t410 (.cons t323 (.cons t1129 (.cons t109 (.cons t164 (.cons t395 (.cons t14 .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1131 : Satisfied c 0x1000400008000000000000000000200000200008000000000000000008000000000 :=
    rup_sound (.cons t1111 (.cons t889 (.cons t886 (.cons t896 (.cons t888 (.cons t1121 (.cons t893 (.cons t891 (.cons t892 (.cons t1120 (.cons t897 (.cons t1114 (.cons t899 (.cons t901 (.cons t1118 (.cons t1112 (.cons t1117 (.cons t394 (.cons t188 (.cons t861 (.cons t125 (.cons t545 (.cons t500 (.cons t834 (.cons t718 (.cons t702 (.cons t405 (.cons t202 (.cons t109 (.cons t399 (.cons t744 (.cons t393 (.cons t106 (.cons t39 (.cons t569 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1132 : Satisfied c 0x20800000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1120 (.cons t890 (.cons t1115 (.cons t1111 (.cons t889 (.cons t888 (.cons t1119 (.cons t898 (.cons t899 (.cons t1116 (.cons t894 (.cons t886 (.cons t892 (.cons t1122 (.cons t1121 (.cons t915 (.cons t891 (.cons t1112 (.cons t901 (.cons t896 (.cons t1114 (.cons t897 (.cons t893 (.cons t1128 (.cons t177 (.cons t188 (.cons t202 (.cons t861 (.cons t125 (.cons t964 (.cons t387 (.cons t718 (.cons t834 (.cons t305 (.cons t434 (.cons t329 (.cons t120 (.cons t408 (.cons t496 (.cons t800 (.cons t1130 (.cons t576 (.cons t592 (.cons t654 (.cons t687 (.cons t797 (.cons t526 (.cons t606 (.cons t74 (.cons t549 (.cons t669 (.cons t804 (.cons t815 (.cons t1131 (.cons t603 (.cons t605 (.cons t354 (.cons t23 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have t1133 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t889 (.cons t888 (.cons t1111 (.cons t891 (.cons t1121 (.cons t892 (.cons t1115 (.cons t195 (.cons t333 (.cons t862 (.cons t418 (.cons t420 (.cons t126 .nil))))))))))))) (by decide +kernel)
  have t1134 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1133 (.cons t1132 .nil)) (by decide +kernel)
  have t1135 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1134 (.cons t889 (.cons t221 .nil))) (by decide +kernel)
  have t1136 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1134 (.cons t889 (.cons t223 .nil))) (by decide +kernel)
  have t1137 : Satisfied c 0x100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons t1134 (.cons t1111 (.cons t392 .nil))) (by decide +kernel)
  have t1138 : Satisfied c 0x0 :=
    rup_sound (.cons t1135 (.cons t1137 (.cons t901 (.cons t896 (.cons t1136 (.cons t1114 (.cons t897 (.cons t893 (.cons t1112 (.cons t125 .nil)))))))))) (by decide +kernel)
  exact empty_unsat t1138

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro c e hedge h128 hpal hav
  obtain ⟨hlo, hhi, he, ht⟩ := hedge
  obtain ⟨h126, hs⟩ := hpal
  rcases (show e = 274 ∨ e = 275 ∨ e = 276 ∨ e = 277 by omega) with rfl | rfl | rfl | rfl
  · exact edge274 hav hs he ht h126 h128
  · exact edge275 hav hs he ht h126 h128
  · exact edge276 hav hs he ht h126 h128
  · exact edge277 hav hs he ht h126 h128
