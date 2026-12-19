import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2

/-! The six shifts on each block cover every odd number in its interior. Blocks overlap
by 64 positions so that all six subtractions stay within the block. -/

-- Bit-sieve lemmas adapted from the merged proofs/Erdos11.erdos_11.variants.finite_bound1.lean
-- Original bit-sieve by @LordMike, Apache-2.0.

namespace EvenPrefix
def width : Nat := 500000
def span : Nat := width + 64
def M (d m : Nat) : Nat := (2^(d*m) - 1) / (2^d - 1)
def good (q : Nat) : Bool :=
  decide (q ≤ 23) || (q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 && q % 11 != 0 &&
    q % 13 != 0 && q % 17 != 0 && q % 19 != 0 && q % 23 != 0)
def offset (base d : Nat) := (d - base % d) % d

def stripe (base d : Nat) : Nat :=
  let r := offset base d
  if r < span then
    (if span ≤ d then 1 else M d ((span - 1) / d + 1)) <<< r
  else 0

def mask (base : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (if good (t+2) then stripe base ((t+2)*(t+2)) else 0) ||| mask base t

def term (S l : Nat) : Nat := (S <<< (2^l)) ||| (2^(2^l) - 1)
def bad (S : Nat) : Nat → Nat
  | 0 => term S 1
  | l+1 => term S (l+2) &&& bad S l
def start (b : Nat) := if b = 0 then 2 else 64

def check (b : Nat) : Bool :=
  ((bad (mask (width*b) 3161) 5 &&& (M 2 (span/2) <<< 1)) >>> start b) == 0

def T (d m : Nat) : Nat := ∑ j ∈ Finset.range m, 2^(d*j)

lemma T_identity (d m : Nat) : T d m * (2^d - 1) + 1 = 2^(d*m) := by
  have hx : 2^d - 1 + 1 = 2^d := Nat.sub_add_cancel Nat.one_le_two_pow
  have h := geom_sum_mul_add (2^d - 1) m
  rw [hx] at h
  have hT : T d m = ∑ i ∈ Finset.range m, (2^d)^i := by
    unfold T
    exact Finset.sum_congr rfl (fun j _ => by rw [← pow_mul])
  rw [hT, pow_mul]
  exact h

lemma two_pow_sub_pos (d : Nat) (hd : 0 < d) : 0 < 2^d - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
lemma T_lt (d m : Nat) (hd : 0 < d) : T d m < 2^(d*m) := by
  have h := T_identity d m
  have h1 := two_pow_sub_pos d hd
  have h2 : T d m ≤ T d m * (2^d - 1) := Nat.le_mul_of_pos_right _ h1
  omega

lemma M_eq_T (d m : Nat) (hd : 0 < d) : M d m = T d m := by
  unfold M
  apply Nat.div_eq_of_eq_mul_left (two_pow_sub_pos d hd)
  have := T_identity d m
  rw [← this, Nat.add_sub_cancel]

lemma T_testBit (d : Nat) (hd : 0 < d) (m : Nat) : ∀ k, d ∣ k → k < d*m → (T d m).testBit k = true := by
  induction m with
  | zero => intro k _ hk; simp at hk
  | succ m ih =>
    intro k hdk hk
    have hsucc : T d (m+1) = 2^(d*m) + T d m := by
      unfold T
      rw [Finset.sum_range_succ, add_comm]
    rw [hsucc]
    by_cases hlt : k < d*m
    · rw [Nat.testBit_two_pow_add_gt hlt]
      exact ih k hdk hlt
    · obtain ⟨c, rfl⟩ := hdk
      have hc1 : m ≤ c := Nat.le_of_mul_le_mul_left (Nat.not_lt.mp hlt) hd
      have hc2 : c < m + 1 := Nat.lt_of_mul_lt_mul_left hk
      have hcm : c = m := by omega
      subst hcm
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (T_lt d c hd)]
      rfl

lemma M_testBit (d m k : Nat) (hd : 0 < d) (hdk : d ∣ k) (hk : k < d*m) : (M d m).testBit k = true := by
  rw [M_eq_T d m hd]
  exact T_testBit d hd m k hdk hk

lemma good_of_prime (p : Nat) (hp : p.Prime) : good p = true := by
  by_cases h : p ≤ 23
  · simp [good, h]
  simp only [good, h, decide_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq]
  repeat' constructor
  all_goals exact fun h0 => absurd (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0)) (by omega)

lemma offset_eq (base d x : Nat) (hd : 0 < d) (hx : d ∣ base+x) :
    offset base d = x % d := by
  have hr := Nat.mod_lt base hd
  have h : base + (d - base % d) ≡ 0 [MOD d] := by
    apply ((Nat.mod_modEq base d).symm.add_right _).trans
    rw [Nat.add_sub_of_le hr.le]
    exact (dvd_refl d).modEq_zero_nat
  exact Nat.ModEq.add_left_cancel' base (h.trans hx.zero_modEq_nat)

lemma stripe_bit (base d x : Nat) (hd : 0 < d) (hx : d ∣ base+x) (hs : x < span) :
    (stripe base d).testBit x = true := by
  have hr := Nat.mod_le x d
  rw [stripe, offset_eq base d x hd hx, if_pos (lt_of_le_of_lt hr hs),
    Nat.testBit_shiftLeft, decide_eq_true hr, Bool.true_and]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hs h), Nat.sub_self]
    decide
  · apply M_testBit _ _ _ hd (Nat.mod_modEq x d).dvd'
    have := Nat.lt_mul_div_succ (span-1) hd
    omega

lemma mask_bit (base x : Nat) (hs : x < span) (t p : Nat) (hp : p.Prime)
    (hd : p*p ∣ base+x) (hle : p ≤ t+1) : (mask base t).testBit x = true := by
  have hp2 := hp.two_le
  induction t with
  | zero => omega
  | succ t ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : p = t+2
    · subst p
      left
      rw [if_pos (good_of_prime _ hp)]
      exact stripe_bit _ _ _ (Nat.mul_pos hp.pos hp.pos) hd hs
    · exact Or.inr (ih (by omega))

lemma term_false (S l n : Nat) (h : (term S l).testBit n = false) :
    2^l ≤ n ∧ S.testBit (n - 2^l) = false := by
  unfold term at h
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  by_cases hl : 2^l ≤ n
  · refine ⟨hl, ?_⟩
    have hl' : ¬ n < 2^l := Nat.not_lt.mpr hl
    simpa [hl, hl'] using h
  · have hl' : n < 2^l := Nat.lt_of_not_le hl
    simp [hl, hl'] at h

lemma bad_false (S : Nat) : ∀ L n, (bad S L).testBit n = false →
    ∃ l, 1 ≤ l ∧ l ≤ L+1 ∧ 2^l ≤ n ∧ S.testBit (n - 2^l) = false := by
  intro L
  induction L with
  | zero =>
    intro n h
    simp only [bad] at h
    obtain ⟨hl, hS⟩ := term_false S 1 n h
    exact ⟨1, by decide, by decide, hl, hS⟩
  | succ L ih =>
    intro n h
    rw [bad, Nat.testBit_and] at h
    rcases Bool.and_eq_false_iff.mp h with h1 | h2
    · obtain ⟨hl, hS⟩ := term_false S (L+2) n h1
      exact ⟨L+2, by omega, by omega, hl, hS⟩
    · obtain ⟨l, hpos, hl, h3, h4⟩ := ih n h2
      exact ⟨l, hpos, by omega, h3, h4⟩

set_option maxRecDepth 20000 in
theorem bench (b : Nat) (hb : b < 20) : check b = true := by
  interval_cases b <;> decide +kernel

theorem main_odd (n : ℕ) (hn : Odd n) (h : n < 10^7) (hn' : 1 < n) :
    ∃ k l : ℕ, 1 ≤ l ∧ Squarefree k ∧ n = k + 2^l := by
  let b := (n - 64) / width
  let base := width * b
  let x := n - base
  have bounds : b < 20 ∧ base + x = n ∧ start b ≤ x ∧ x < span := by
    dsimp [x, base, b, start, width, span]
    split <;> omega
  obtain ⟨hb, hnx, hx, hspan⟩ := bounds
  have hc := bench b hb
  rw [check, beq_iff_eq] at hc
  have hbit := congrArg (fun a => Nat.testBit a (x - start b)) hc
  have hodd : 2 ∣ x-1 := by
    obtain ⟨u, hu⟩ := hn
    dsimp [base,width] at hnx
    exact ⟨u-250000*b, by omega⟩
  have hM := M_testBit 2 (span/2) (x-1) (by decide) hodd
    (by dsimp [span,width] at *; omega)
  have hxpos : 1 ≤ x := by unfold start at hx; split at hx <;> omega
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.zero_testBit, Nat.add_sub_of_le hx, ge_iff_le, decide_eq_true hxpos,
    hM, Bool.and_true] at hbit
  obtain ⟨l, hl, _, he, hS⟩ := bad_false (mask base 3161) 5 x hbit
  have hsq : Squarefree (base + (x - 2^l)) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hpos : 0 < base + (x - 2^l) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      obtain ⟨u, hu⟩ := hn
      rw [pow_succ] at *
      omega
    have hle := Nat.le_of_dvd hpos hd
    have hsub := Nat.sub_le x (2^l)
    have : p ≤ 3162 := by
      have htop : p*p < 10^7 := by omega
      nlinarith
    have hmark := mask_bit base (x-2^l) (hsub.trans_lt hspan) 3161 p hp hd this
    rw [hS] at hmark
    contradiction
  exact ⟨_, l, hl, hsq, by omega⟩

end EvenPrefix

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2.H1 := by
  intro n hn hbound
  by_cases htwo : n = 2
  · subst n
    exact ⟨1, 0, squarefree_one, rfl⟩
  let m := n / 2
  have hnm : n = 2 * m := by dsimp [m]; omega
  have hm : Odd m := ⟨n / 4, by dsimp [m]; omega⟩
  obtain ⟨k, l, hl, hk, heq⟩ := EvenPrefix.main_odd m hm (by omega) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [pow_succ] at heq
  obtain ⟨t, ht⟩ := hm
  have hodd : Odd k := ⟨t - 2^j, by omega⟩
  refine ⟨2 * k, j + 1 + 1, (Nat.squarefree_mul hodd.coprime_two_left).2
    ⟨Nat.prime_two.squarefree, hk⟩, ?_⟩
  rw [pow_succ, pow_succ]
  omega
