import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a309121.R1.H2.R1.H2.R1.H2.R1 at j = 670 (cases in [521, 670]). -/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_521 : ∃ p : ℕ, Nat.Prime p ∧ (521 ^ 2 + 3 * 521 - 2) / 2 ≤ p ∧ p ≤ 521 * (521 + 5) / 2 :=
  ⟨136501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, Nat.Prime p ∧ (522 ^ 2 + 3 * 522 - 2) / 2 ≤ p ∧ p ≤ 522 * (522 + 5) / 2 :=
  ⟨137029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, Nat.Prime p ∧ (523 ^ 2 + 3 * 523 - 2) / 2 ≤ p ∧ p ≤ 523 * (523 + 5) / 2 :=
  ⟨137567, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, Nat.Prime p ∧ (524 ^ 2 + 3 * 524 - 2) / 2 ≤ p ∧ p ≤ 524 * (524 + 5) / 2 :=
  ⟨138077, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, Nat.Prime p ∧ (525 ^ 2 + 3 * 525 - 2) / 2 ≤ p ∧ p ≤ 525 * (525 + 5) / 2 :=
  ⟨138599, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, Nat.Prime p ∧ (526 ^ 2 + 3 * 526 - 2) / 2 ≤ p ∧ p ≤ 526 * (526 + 5) / 2 :=
  ⟨139133, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, Nat.Prime p ∧ (527 ^ 2 + 3 * 527 - 2) / 2 ≤ p ∧ p ≤ 527 * (527 + 5) / 2 :=
  ⟨139661, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, Nat.Prime p ∧ (528 ^ 2 + 3 * 528 - 2) / 2 ≤ p ∧ p ≤ 528 * (528 + 5) / 2 :=
  ⟨140191, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, Nat.Prime p ∧ (529 ^ 2 + 3 * 529 - 2) / 2 ≤ p ∧ p ≤ 529 * (529 + 5) / 2 :=
  ⟨140717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, Nat.Prime p ∧ (530 ^ 2 + 3 * 530 - 2) / 2 ≤ p ∧ p ≤ 530 * (530 + 5) / 2 :=
  ⟨141257, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, Nat.Prime p ∧ (531 ^ 2 + 3 * 531 - 2) / 2 ≤ p ∧ p ≤ 531 * (531 + 5) / 2 :=
  ⟨141793, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, Nat.Prime p ∧ (532 ^ 2 + 3 * 532 - 2) / 2 ≤ p ∧ p ≤ 532 * (532 + 5) / 2 :=
  ⟨142319, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, Nat.Prime p ∧ (533 ^ 2 + 3 * 533 - 2) / 2 ≤ p ∧ p ≤ 533 * (533 + 5) / 2 :=
  ⟨142867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, Nat.Prime p ∧ (534 ^ 2 + 3 * 534 - 2) / 2 ≤ p ∧ p ≤ 534 * (534 + 5) / 2 :=
  ⟨143387, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, Nat.Prime p ∧ (535 ^ 2 + 3 * 535 - 2) / 2 ≤ p ∧ p ≤ 535 * (535 + 5) / 2 :=
  ⟨143947, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, Nat.Prime p ∧ (536 ^ 2 + 3 * 536 - 2) / 2 ≤ p ∧ p ≤ 536 * (536 + 5) / 2 :=
  ⟨144451, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, Nat.Prime p ∧ (537 ^ 2 + 3 * 537 - 2) / 2 ≤ p ∧ p ≤ 537 * (537 + 5) / 2 :=
  ⟨145007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, Nat.Prime p ∧ (538 ^ 2 + 3 * 538 - 2) / 2 ≤ p ∧ p ≤ 538 * (538 + 5) / 2 :=
  ⟨145531, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, Nat.Prime p ∧ (539 ^ 2 + 3 * 539 - 2) / 2 ≤ p ∧ p ≤ 539 * (539 + 5) / 2 :=
  ⟨146077, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, Nat.Prime p ∧ (540 ^ 2 + 3 * 540 - 2) / 2 ≤ p ∧ p ≤ 540 * (540 + 5) / 2 :=
  ⟨146609, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, Nat.Prime p ∧ (541 ^ 2 + 3 * 541 - 2) / 2 ≤ p ∧ p ≤ 541 * (541 + 5) / 2 :=
  ⟨147151, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, Nat.Prime p ∧ (542 ^ 2 + 3 * 542 - 2) / 2 ≤ p ∧ p ≤ 542 * (542 + 5) / 2 :=
  ⟨147703, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, Nat.Prime p ∧ (543 ^ 2 + 3 * 543 - 2) / 2 ≤ p ∧ p ≤ 543 * (543 + 5) / 2 :=
  ⟨148243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, Nat.Prime p ∧ (544 ^ 2 + 3 * 544 - 2) / 2 ≤ p ∧ p ≤ 544 * (544 + 5) / 2 :=
  ⟨148783, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, Nat.Prime p ∧ (545 ^ 2 + 3 * 545 - 2) / 2 ≤ p ∧ p ≤ 545 * (545 + 5) / 2 :=
  ⟨149333, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, Nat.Prime p ∧ (546 ^ 2 + 3 * 546 - 2) / 2 ≤ p ∧ p ≤ 546 * (546 + 5) / 2 :=
  ⟨149893, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, Nat.Prime p ∧ (547 ^ 2 + 3 * 547 - 2) / 2 ≤ p ∧ p ≤ 547 * (547 + 5) / 2 :=
  ⟨150427, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, Nat.Prime p ∧ (548 ^ 2 + 3 * 548 - 2) / 2 ≤ p ∧ p ≤ 548 * (548 + 5) / 2 :=
  ⟨150979, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, Nat.Prime p ∧ (549 ^ 2 + 3 * 549 - 2) / 2 ≤ p ∧ p ≤ 549 * (549 + 5) / 2 :=
  ⟨151523, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, Nat.Prime p ∧ (550 ^ 2 + 3 * 550 - 2) / 2 ≤ p ∧ p ≤ 550 * (550 + 5) / 2 :=
  ⟨152077, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, Nat.Prime p ∧ (551 ^ 2 + 3 * 551 - 2) / 2 ≤ p ∧ p ≤ 551 * (551 + 5) / 2 :=
  ⟨152629, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, Nat.Prime p ∧ (552 ^ 2 + 3 * 552 - 2) / 2 ≤ p ∧ p ≤ 552 * (552 + 5) / 2 :=
  ⟨153191, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, Nat.Prime p ∧ (553 ^ 2 + 3 * 553 - 2) / 2 ≤ p ∧ p ≤ 553 * (553 + 5) / 2 :=
  ⟨153733, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, Nat.Prime p ∧ (554 ^ 2 + 3 * 554 - 2) / 2 ≤ p ∧ p ≤ 554 * (554 + 5) / 2 :=
  ⟨154291, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, Nat.Prime p ∧ (555 ^ 2 + 3 * 555 - 2) / 2 ≤ p ∧ p ≤ 555 * (555 + 5) / 2 :=
  ⟨154849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, Nat.Prime p ∧ (556 ^ 2 + 3 * 556 - 2) / 2 ≤ p ∧ p ≤ 556 * (556 + 5) / 2 :=
  ⟨155413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, Nat.Prime p ∧ (557 ^ 2 + 3 * 557 - 2) / 2 ≤ p ∧ p ≤ 557 * (557 + 5) / 2 :=
  ⟨156007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, Nat.Prime p ∧ (558 ^ 2 + 3 * 558 - 2) / 2 ≤ p ∧ p ≤ 558 * (558 + 5) / 2 :=
  ⟨156521, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, Nat.Prime p ∧ (559 ^ 2 + 3 * 559 - 2) / 2 ≤ p ∧ p ≤ 559 * (559 + 5) / 2 :=
  ⟨157081, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, Nat.Prime p ∧ (560 ^ 2 + 3 * 560 - 2) / 2 ≤ p ∧ p ≤ 560 * (560 + 5) / 2 :=
  ⟨157639, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, Nat.Prime p ∧ (561 ^ 2 + 3 * 561 - 2) / 2 ≤ p ∧ p ≤ 561 * (561 + 5) / 2 :=
  ⟨158201, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, Nat.Prime p ∧ (562 ^ 2 + 3 * 562 - 2) / 2 ≤ p ∧ p ≤ 562 * (562 + 5) / 2 :=
  ⟨158771, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, Nat.Prime p ∧ (563 ^ 2 + 3 * 563 - 2) / 2 ≤ p ∧ p ≤ 563 * (563 + 5) / 2 :=
  ⟨159337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, Nat.Prime p ∧ (564 ^ 2 + 3 * 564 - 2) / 2 ≤ p ∧ p ≤ 564 * (564 + 5) / 2 :=
  ⟨159899, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, Nat.Prime p ∧ (565 ^ 2 + 3 * 565 - 2) / 2 ≤ p ∧ p ≤ 565 * (565 + 5) / 2 :=
  ⟨160481, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, Nat.Prime p ∧ (566 ^ 2 + 3 * 566 - 2) / 2 ≤ p ∧ p ≤ 566 * (566 + 5) / 2 :=
  ⟨161033, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, Nat.Prime p ∧ (567 ^ 2 + 3 * 567 - 2) / 2 ≤ p ∧ p ≤ 567 * (567 + 5) / 2 :=
  ⟨161599, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, Nat.Prime p ∧ (568 ^ 2 + 3 * 568 - 2) / 2 ≤ p ∧ p ≤ 568 * (568 + 5) / 2 :=
  ⟨162209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, Nat.Prime p ∧ (569 ^ 2 + 3 * 569 - 2) / 2 ≤ p ∧ p ≤ 569 * (569 + 5) / 2 :=
  ⟨162739, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, Nat.Prime p ∧ (570 ^ 2 + 3 * 570 - 2) / 2 ≤ p ∧ p ≤ 570 * (570 + 5) / 2 :=
  ⟨163307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, Nat.Prime p ∧ (571 ^ 2 + 3 * 571 - 2) / 2 ≤ p ∧ p ≤ 571 * (571 + 5) / 2 :=
  ⟨163883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, Nat.Prime p ∧ (572 ^ 2 + 3 * 572 - 2) / 2 ≤ p ∧ p ≤ 572 * (572 + 5) / 2 :=
  ⟨164449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, Nat.Prime p ∧ (573 ^ 2 + 3 * 573 - 2) / 2 ≤ p ∧ p ≤ 573 * (573 + 5) / 2 :=
  ⟨165037, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, Nat.Prime p ∧ (574 ^ 2 + 3 * 574 - 2) / 2 ≤ p ∧ p ≤ 574 * (574 + 5) / 2 :=
  ⟨165601, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, Nat.Prime p ∧ (575 ^ 2 + 3 * 575 - 2) / 2 ≤ p ∧ p ≤ 575 * (575 + 5) / 2 :=
  ⟨166183, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, Nat.Prime p ∧ (576 ^ 2 + 3 * 576 - 2) / 2 ≤ p ∧ p ≤ 576 * (576 + 5) / 2 :=
  ⟨166781, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, Nat.Prime p ∧ (577 ^ 2 + 3 * 577 - 2) / 2 ≤ p ∧ p ≤ 577 * (577 + 5) / 2 :=
  ⟨167329, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, Nat.Prime p ∧ (578 ^ 2 + 3 * 578 - 2) / 2 ≤ p ∧ p ≤ 578 * (578 + 5) / 2 :=
  ⟨167911, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, Nat.Prime p ∧ (579 ^ 2 + 3 * 579 - 2) / 2 ≤ p ∧ p ≤ 579 * (579 + 5) / 2 :=
  ⟨168491, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, Nat.Prime p ∧ (580 ^ 2 + 3 * 580 - 2) / 2 ≤ p ∧ p ≤ 580 * (580 + 5) / 2 :=
  ⟨169069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, Nat.Prime p ∧ (581 ^ 2 + 3 * 581 - 2) / 2 ≤ p ∧ p ≤ 581 * (581 + 5) / 2 :=
  ⟨169657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, Nat.Prime p ∧ (582 ^ 2 + 3 * 582 - 2) / 2 ≤ p ∧ p ≤ 582 * (582 + 5) / 2 :=
  ⟨170239, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, Nat.Prime p ∧ (583 ^ 2 + 3 * 583 - 2) / 2 ≤ p ∧ p ≤ 583 * (583 + 5) / 2 :=
  ⟨170827, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, Nat.Prime p ∧ (584 ^ 2 + 3 * 584 - 2) / 2 ≤ p ∧ p ≤ 584 * (584 + 5) / 2 :=
  ⟨171403, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, Nat.Prime p ∧ (585 ^ 2 + 3 * 585 - 2) / 2 ≤ p ∧ p ≤ 585 * (585 + 5) / 2 :=
  ⟨172001, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, Nat.Prime p ∧ (586 ^ 2 + 3 * 586 - 2) / 2 ≤ p ∧ p ≤ 586 * (586 + 5) / 2 :=
  ⟨172583, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, Nat.Prime p ∧ (587 ^ 2 + 3 * 587 - 2) / 2 ≤ p ∧ p ≤ 587 * (587 + 5) / 2 :=
  ⟨173177, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, Nat.Prime p ∧ (588 ^ 2 + 3 * 588 - 2) / 2 ≤ p ∧ p ≤ 588 * (588 + 5) / 2 :=
  ⟨173773, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, Nat.Prime p ∧ (589 ^ 2 + 3 * 589 - 2) / 2 ≤ p ∧ p ≤ 589 * (589 + 5) / 2 :=
  ⟨174347, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, Nat.Prime p ∧ (590 ^ 2 + 3 * 590 - 2) / 2 ≤ p ∧ p ≤ 590 * (590 + 5) / 2 :=
  ⟨174943, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, Nat.Prime p ∧ (591 ^ 2 + 3 * 591 - 2) / 2 ≤ p ∧ p ≤ 591 * (591 + 5) / 2 :=
  ⟨175543, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, Nat.Prime p ∧ (592 ^ 2 + 3 * 592 - 2) / 2 ≤ p ∧ p ≤ 592 * (592 + 5) / 2 :=
  ⟨176123, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, Nat.Prime p ∧ (593 ^ 2 + 3 * 593 - 2) / 2 ≤ p ∧ p ≤ 593 * (593 + 5) / 2 :=
  ⟨176713, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, Nat.Prime p ∧ (594 ^ 2 + 3 * 594 - 2) / 2 ≤ p ∧ p ≤ 594 * (594 + 5) / 2 :=
  ⟨177319, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, Nat.Prime p ∧ (595 ^ 2 + 3 * 595 - 2) / 2 ≤ p ∧ p ≤ 595 * (595 + 5) / 2 :=
  ⟨177907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, Nat.Prime p ∧ (596 ^ 2 + 3 * 596 - 2) / 2 ≤ p ∧ p ≤ 596 * (596 + 5) / 2 :=
  ⟨178501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, Nat.Prime p ∧ (597 ^ 2 + 3 * 597 - 2) / 2 ≤ p ∧ p ≤ 597 * (597 + 5) / 2 :=
  ⟨179099, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, Nat.Prime p ∧ (598 ^ 2 + 3 * 598 - 2) / 2 ≤ p ∧ p ≤ 598 * (598 + 5) / 2 :=
  ⟨179717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, Nat.Prime p ∧ (599 ^ 2 + 3 * 599 - 2) / 2 ≤ p ∧ p ≤ 599 * (599 + 5) / 2 :=
  ⟨180307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, Nat.Prime p ∧ (600 ^ 2 + 3 * 600 - 2) / 2 ≤ p ∧ p ≤ 600 * (600 + 5) / 2 :=
  ⟨180907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_601 : ∃ p : ℕ, Nat.Prime p ∧ (601 ^ 2 + 3 * 601 - 2) / 2 ≤ p ∧ p ≤ 601 * (601 + 5) / 2 :=
  ⟨181501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, Nat.Prime p ∧ (602 ^ 2 + 3 * 602 - 2) / 2 ≤ p ∧ p ≤ 602 * (602 + 5) / 2 :=
  ⟨182107, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, Nat.Prime p ∧ (603 ^ 2 + 3 * 603 - 2) / 2 ≤ p ∧ p ≤ 603 * (603 + 5) / 2 :=
  ⟨182711, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, Nat.Prime p ∧ (604 ^ 2 + 3 * 604 - 2) / 2 ≤ p ∧ p ≤ 604 * (604 + 5) / 2 :=
  ⟨183317, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, Nat.Prime p ∧ (605 ^ 2 + 3 * 605 - 2) / 2 ≤ p ∧ p ≤ 605 * (605 + 5) / 2 :=
  ⟨183919, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, Nat.Prime p ∧ (606 ^ 2 + 3 * 606 - 2) / 2 ≤ p ∧ p ≤ 606 * (606 + 5) / 2 :=
  ⟨184553, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, Nat.Prime p ∧ (607 ^ 2 + 3 * 607 - 2) / 2 ≤ p ∧ p ≤ 607 * (607 + 5) / 2 :=
  ⟨185137, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, Nat.Prime p ∧ (608 ^ 2 + 3 * 608 - 2) / 2 ≤ p ∧ p ≤ 608 * (608 + 5) / 2 :=
  ⟨185747, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, Nat.Prime p ∧ (609 ^ 2 + 3 * 609 - 2) / 2 ≤ p ∧ p ≤ 609 * (609 + 5) / 2 :=
  ⟨186377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, Nat.Prime p ∧ (610 ^ 2 + 3 * 610 - 2) / 2 ≤ p ∧ p ≤ 610 * (610 + 5) / 2 :=
  ⟨187003, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, Nat.Prime p ∧ (611 ^ 2 + 3 * 611 - 2) / 2 ≤ p ∧ p ≤ 611 * (611 + 5) / 2 :=
  ⟨187597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, Nat.Prime p ∧ (612 ^ 2 + 3 * 612 - 2) / 2 ≤ p ∧ p ≤ 612 * (612 + 5) / 2 :=
  ⟨188189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, Nat.Prime p ∧ (613 ^ 2 + 3 * 613 - 2) / 2 ≤ p ∧ p ≤ 613 * (613 + 5) / 2 :=
  ⟨188827, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, Nat.Prime p ∧ (614 ^ 2 + 3 * 614 - 2) / 2 ≤ p ∧ p ≤ 614 * (614 + 5) / 2 :=
  ⟨189421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, Nat.Prime p ∧ (615 ^ 2 + 3 * 615 - 2) / 2 ≤ p ∧ p ≤ 615 * (615 + 5) / 2 :=
  ⟨190051, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, Nat.Prime p ∧ (616 ^ 2 + 3 * 616 - 2) / 2 ≤ p ∧ p ≤ 616 * (616 + 5) / 2 :=
  ⟨190657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, Nat.Prime p ∧ (617 ^ 2 + 3 * 617 - 2) / 2 ≤ p ∧ p ≤ 617 * (617 + 5) / 2 :=
  ⟨191281, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, Nat.Prime p ∧ (618 ^ 2 + 3 * 618 - 2) / 2 ≤ p ∧ p ≤ 618 * (618 + 5) / 2 :=
  ⟨191899, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, Nat.Prime p ∧ (619 ^ 2 + 3 * 619 - 2) / 2 ≤ p ∧ p ≤ 619 * (619 + 5) / 2 :=
  ⟨192529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, Nat.Prime p ∧ (620 ^ 2 + 3 * 620 - 2) / 2 ≤ p ∧ p ≤ 620 * (620 + 5) / 2 :=
  ⟨193133, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, Nat.Prime p ∧ (621 ^ 2 + 3 * 621 - 2) / 2 ≤ p ∧ p ≤ 621 * (621 + 5) / 2 :=
  ⟨193751, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, Nat.Prime p ∧ (622 ^ 2 + 3 * 622 - 2) / 2 ≤ p ∧ p ≤ 622 * (622 + 5) / 2 :=
  ⟨194377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, Nat.Prime p ∧ (623 ^ 2 + 3 * 623 - 2) / 2 ≤ p ∧ p ≤ 623 * (623 + 5) / 2 :=
  ⟨195023, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, Nat.Prime p ∧ (624 ^ 2 + 3 * 624 - 2) / 2 ≤ p ∧ p ≤ 624 * (624 + 5) / 2 :=
  ⟨195659, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, Nat.Prime p ∧ (625 ^ 2 + 3 * 625 - 2) / 2 ≤ p ∧ p ≤ 625 * (625 + 5) / 2 :=
  ⟨196271, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, Nat.Prime p ∧ (626 ^ 2 + 3 * 626 - 2) / 2 ≤ p ∧ p ≤ 626 * (626 + 5) / 2 :=
  ⟨196879, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, Nat.Prime p ∧ (627 ^ 2 + 3 * 627 - 2) / 2 ≤ p ∧ p ≤ 627 * (627 + 5) / 2 :=
  ⟨197507, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, Nat.Prime p ∧ (628 ^ 2 + 3 * 628 - 2) / 2 ≤ p ∧ p ≤ 628 * (628 + 5) / 2 :=
  ⟨198139, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, Nat.Prime p ∧ (629 ^ 2 + 3 * 629 - 2) / 2 ≤ p ∧ p ≤ 629 * (629 + 5) / 2 :=
  ⟨198769, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, Nat.Prime p ∧ (630 ^ 2 + 3 * 630 - 2) / 2 ≤ p ∧ p ≤ 630 * (630 + 5) / 2 :=
  ⟨199399, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, Nat.Prime p ∧ (631 ^ 2 + 3 * 631 - 2) / 2 ≤ p ∧ p ≤ 631 * (631 + 5) / 2 :=
  ⟨200029, (lucas_prime 200029 2 [2, 2, 3, 79, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, Nat.Prime p ∧ (632 ^ 2 + 3 * 632 - 2) / 2 ≤ p ∧ p ≤ 632 * (632 + 5) / 2 :=
  ⟨200671, (lucas_prime 200671 3 [2, 3, 5, 6689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, Nat.Prime p ∧ (633 ^ 2 + 3 * 633 - 2) / 2 ≤ p ∧ p ≤ 633 * (633 + 5) / 2 :=
  ⟨201307, (lucas_prime 201307 2 [2, 3, 7, 4793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, Nat.Prime p ∧ (634 ^ 2 + 3 * 634 - 2) / 2 ≤ p ∧ p ≤ 634 * (634 + 5) / 2 :=
  ⟨201937, (lucas_prime 201937 5 [2, 2, 2, 2, 3, 7, 601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, Nat.Prime p ∧ (635 ^ 2 + 3 * 635 - 2) / 2 ≤ p ∧ p ≤ 635 * (635 + 5) / 2 :=
  ⟨202567, (lucas_prime 202567 3 [2, 3, 7, 7, 13, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, Nat.Prime p ∧ (636 ^ 2 + 3 * 636 - 2) / 2 ≤ p ∧ p ≤ 636 * (636 + 5) / 2 :=
  ⟨203207, (lucas_prime 203207 5 [2, 101603] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, Nat.Prime p ∧ (637 ^ 2 + 3 * 637 - 2) / 2 ≤ p ∧ p ≤ 637 * (637 + 5) / 2 :=
  ⟨203843, (lucas_prime 203843 2 [2, 101921] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, Nat.Prime p ∧ (638 ^ 2 + 3 * 638 - 2) / 2 ≤ p ∧ p ≤ 638 * (638 + 5) / 2 :=
  ⟨204481, (lucas_prime 204481 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, Nat.Prime p ∧ (639 ^ 2 + 3 * 639 - 2) / 2 ≤ p ∧ p ≤ 639 * (639 + 5) / 2 :=
  ⟨205129, (lucas_prime 205129 13 [2, 2, 2, 3, 3, 7, 11, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, Nat.Prime p ∧ (640 ^ 2 + 3 * 640 - 2) / 2 ≤ p ∧ p ≤ 640 * (640 + 5) / 2 :=
  ⟨205759, (lucas_prime 205759 11 [2, 3, 3, 7, 23, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, Nat.Prime p ∧ (641 ^ 2 + 3 * 641 - 2) / 2 ≤ p ∧ p ≤ 641 * (641 + 5) / 2 :=
  ⟨206407, (lucas_prime 206407 5 [2, 3, 3, 11467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, Nat.Prime p ∧ (642 ^ 2 + 3 * 642 - 2) / 2 ≤ p ∧ p ≤ 642 * (642 + 5) / 2 :=
  ⟨207061, (lucas_prime 207061 2 [2, 2, 3, 5, 7, 17, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, Nat.Prime p ∧ (643 ^ 2 + 3 * 643 - 2) / 2 ≤ p ∧ p ≤ 643 * (643 + 5) / 2 :=
  ⟨207709, (lucas_prime 207709 2 [2, 2, 3, 19, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, Nat.Prime p ∧ (644 ^ 2 + 3 * 644 - 2) / 2 ≤ p ∧ p ≤ 644 * (644 + 5) / 2 :=
  ⟨208333, (lucas_prime 208333 2 [2, 2, 3, 3, 3, 3, 643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, Nat.Prime p ∧ (645 ^ 2 + 3 * 645 - 2) / 2 ≤ p ∧ p ≤ 645 * (645 + 5) / 2 :=
  ⟨208991, (lucas_prime 208991 17 [2, 5, 20899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, Nat.Prime p ∧ (646 ^ 2 + 3 * 646 - 2) / 2 ≤ p ∧ p ≤ 646 * (646 + 5) / 2 :=
  ⟨209639, (lucas_prime 209639 11 [2, 11, 13, 733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, Nat.Prime p ∧ (647 ^ 2 + 3 * 647 - 2) / 2 ≤ p ∧ p ≤ 647 * (647 + 5) / 2 :=
  ⟨210277, (lucas_prime 210277 2 [2, 2, 3, 3, 3, 3, 11, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, Nat.Prime p ∧ (648 ^ 2 + 3 * 648 - 2) / 2 ≤ p ∧ p ≤ 648 * (648 + 5) / 2 :=
  ⟨210923, (lucas_prime 210923 2 [2, 163, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, Nat.Prime p ∧ (649 ^ 2 + 3 * 649 - 2) / 2 ≤ p ∧ p ≤ 649 * (649 + 5) / 2 :=
  ⟨211573, (lucas_prime 211573 5 [2, 2, 3, 3, 3, 3, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, Nat.Prime p ∧ (650 ^ 2 + 3 * 650 - 2) / 2 ≤ p ∧ p ≤ 650 * (650 + 5) / 2 :=
  ⟨212227, (lucas_prime 212227 2 [2, 3, 7, 31, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_651 : ∃ p : ℕ, Nat.Prime p ∧ (651 ^ 2 + 3 * 651 - 2) / 2 ≤ p ∧ p ≤ 651 * (651 + 5) / 2 :=
  ⟨212881, (lucas_prime 212881 13 [2, 2, 2, 2, 3, 5, 887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, Nat.Prime p ∧ (652 ^ 2 + 3 * 652 - 2) / 2 ≤ p ∧ p ≤ 652 * (652 + 5) / 2 :=
  ⟨213533, (lucas_prime 213533 2 [2, 2, 11, 23, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, Nat.Prime p ∧ (653 ^ 2 + 3 * 653 - 2) / 2 ≤ p ∧ p ≤ 653 * (653 + 5) / 2 :=
  ⟨214189, (lucas_prime 214189 6 [2, 2, 3, 13, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, Nat.Prime p ∧ (654 ^ 2 + 3 * 654 - 2) / 2 ≤ p ∧ p ≤ 654 * (654 + 5) / 2 :=
  ⟨214849, (lucas_prime 214849 17 [2, 2, 2, 2, 2, 2, 3, 3, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, Nat.Prime p ∧ (655 ^ 2 + 3 * 655 - 2) / 2 ≤ p ∧ p ≤ 655 * (655 + 5) / 2 :=
  ⟨215497, (lucas_prime 215497 5 [2, 2, 2, 3, 3, 41, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, Nat.Prime p ∧ (656 ^ 2 + 3 * 656 - 2) / 2 ≤ p ∧ p ≤ 656 * (656 + 5) / 2 :=
  ⟨216157, (lucas_prime 216157 2 [2, 2, 3, 18013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, Nat.Prime p ∧ (657 ^ 2 + 3 * 657 - 2) / 2 ≤ p ∧ p ≤ 657 * (657 + 5) / 2 :=
  ⟨216829, (lucas_prime 216829 2 [2, 2, 3, 3, 19, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, Nat.Prime p ∧ (658 ^ 2 + 3 * 658 - 2) / 2 ≤ p ∧ p ≤ 658 * (658 + 5) / 2 :=
  ⟨217489, (lucas_prime 217489 7 [2, 2, 2, 2, 3, 23, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, Nat.Prime p ∧ (659 ^ 2 + 3 * 659 - 2) / 2 ≤ p ∧ p ≤ 659 * (659 + 5) / 2 :=
  ⟨218131, (lucas_prime 218131 2 [2, 3, 5, 11, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, Nat.Prime p ∧ (660 ^ 2 + 3 * 660 - 2) / 2 ≤ p ∧ p ≤ 660 * (660 + 5) / 2 :=
  ⟨218797, (lucas_prime 218797 5 [2, 2, 3, 18233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, Nat.Prime p ∧ (661 ^ 2 + 3 * 661 - 2) / 2 ≤ p ∧ p ≤ 661 * (661 + 5) / 2 :=
  ⟨219451, (lucas_prime 219451 2 [2, 3, 5, 5, 7, 11, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, Nat.Prime p ∧ (662 ^ 2 + 3 * 662 - 2) / 2 ≤ p ∧ p ≤ 662 * (662 + 5) / 2 :=
  ⟨220123, (lucas_prime 220123 2 [2, 3, 3, 7, 1747] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, Nat.Prime p ∧ (663 ^ 2 + 3 * 663 - 2) / 2 ≤ p ∧ p ≤ 663 * (663 + 5) / 2 :=
  ⟨220783, (lucas_prime 220783 5 [2, 3, 31, 1187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, Nat.Prime p ∧ (664 ^ 2 + 3 * 664 - 2) / 2 ≤ p ∧ p ≤ 664 * (664 + 5) / 2 :=
  ⟨221447, (lucas_prime 221447 5 [2, 263, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, Nat.Prime p ∧ (665 ^ 2 + 3 * 665 - 2) / 2 ≤ p ∧ p ≤ 665 * (665 + 5) / 2 :=
  ⟨222109, (lucas_prime 222109 2 [2, 2, 3, 83, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, Nat.Prime p ∧ (666 ^ 2 + 3 * 666 - 2) / 2 ≤ p ∧ p ≤ 666 * (666 + 5) / 2 :=
  ⟨222779, (lucas_prime 222779 2 [2, 23, 29, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, Nat.Prime p ∧ (667 ^ 2 + 3 * 667 - 2) / 2 ≤ p ∧ p ≤ 667 * (667 + 5) / 2 :=
  ⟨223463, (lucas_prime 223463 5 [2, 111731] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, Nat.Prime p ∧ (668 ^ 2 + 3 * 668 - 2) / 2 ≤ p ∧ p ≤ 668 * (668 + 5) / 2 :=
  ⟨224113, (lucas_prime 224113 10 [2, 2, 2, 2, 3, 7, 23, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, Nat.Prime p ∧ (669 ^ 2 + 3 * 669 - 2) / 2 ≤ p ∧ p ≤ 669 * (669 + 5) / 2 :=
  ⟨224797, (lucas_prime 224797 2 [2, 2, 3, 11, 13, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, Nat.Prime p ∧ (670 ^ 2 + 3 * 670 - 2) / 2 ≤ p ∧ p ≤ 670 * (670 + 5) / 2 :=
  ⟨225457, (lucas_prime 225457 5 [2, 2, 2, 2, 3, 7, 11, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_521_545 (j : ℕ) (hlo : 521 ≤ j) (hhi : j ≤ 545) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
private theorem block_546_570 (j : ℕ) (hlo : 546 ≤ j) (hhi : j ≤ 570) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
private theorem block_571_595 (j : ℕ) (hlo : 571 ≤ j) (hhi : j ≤ 595) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
private theorem block_596_620 (j : ℕ) (hlo : 596 ≤ j) (hhi : j ≤ 620) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
private theorem block_621_645 (j : ℕ) (hlo : 621 ≤ j) (hhi : j ≤ 645) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
private theorem block_646_670 (j : ℕ) (hlo : 646 ≤ j) (hhi : j ≤ 670) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670

private theorem of_range (j : ℕ) (hlo : 521 ≤ j) (hN : j ≤ 670) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 546 with h546 | h546
  · exact block_521_545 j hlo (Nat.lt_succ_iff.mp h546)
  rcases Nat.lt_or_ge j 571 with h571 | h571
  · exact block_546_570 j h546 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge j 596 with h596 | h596
  · exact block_571_595 j h571 (Nat.lt_succ_iff.mp h596)
  rcases Nat.lt_or_ge j 621 with h621 | h621
  · exact block_596_620 j h596 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge j 646 with h646 | h646
  · exact block_621_645 j h621 (Nat.lt_succ_iff.mp h646)
  exact block_646_670 j h646 hN

def H1 : Prop := ∀ j : ℕ, 520 < j → j ≤ 670 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop := ∀ j : ℕ, 670 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hlo hhi
  have hl : 521 ≤ j := by omega
  exact of_range j hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 670
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1
