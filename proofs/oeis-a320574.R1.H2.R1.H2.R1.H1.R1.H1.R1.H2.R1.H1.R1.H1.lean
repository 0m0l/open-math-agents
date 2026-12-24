import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
For the n = 14 case of @mathceo's symmetric rook reduction, the two exchanged
rows can always be taken to be row zero and a row carrying one of the six
outermost columns. Count only the new distances incident to row zero.

A centrally symmetric placement is a permutation of the seven column pairs,
with one binary choice per row pair. The finite calculation runs over the 7!
unsigned permutations. Its words contain one 340-bit block per orientation:
bits 0 through 338 are squared distances, bit 339 is a carry indicator.
All 128 choices are handled in parallel using only kernel natural arithmetic.
-/

namespace Rook14

private def fill (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fill f n ||| (f n <<< (340 * n))

private def lows := fill (fun _ => 2^339 - 1) 128
private def flags := fill (fun _ => 2^339) 128
private def units := fill (fun _ => 1) 128
private def coord (i : ℕ) := min i (13 - i)
private def high (s i : ℕ) := s.testBit (coord i) ^^ decide (7 ≤ i)
private def sign (i : ℕ) := fill (fun s => (high s i).toNat) 128

private def sq (a b : ℕ) := (a - b + (b - a)) ^ 2

private def height (u : List ℕ) (i : ℕ) : ℕ := u[coord i]?.getD 0

private def oldEdge (u : List ℕ) (i j : ℕ) :=
  let x := height u i
  let y := height u j
  let z := sq i j
  let opp := sign i ^^^ sign j
  ((units ^^^ opp) <<< (z + sq x y)) ||| (opp <<< (z + sq x (13-y)))

private def newEdge (u : List ℕ) (k j : ℕ) :=
  let y := height u j
  let z := j ^ 2
  (if y = k then 0 else (units ^^^ sign j) <<< (z + sq k y)) |||
  (if 13-y = k then 0 else sign j <<< (z + sq k (13-y)))

private def merge (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => merge f n ||| f n

private def old (u : List ℕ) : ℕ :=
  merge (fun i => merge (fun d => oldEdge u i (i+1+d)) (13-2*i)) 7

private def peel (w : ℕ) : ℕ := w &&& (w + lows)

private def score (u : List ℕ) (k : ℕ) :=
  if height u 0 = coord k then 0 else
  let fresh := merge (fun i => newEdge u k (i+1)) 13
  let gain := (fresh ^^^ (fresh &&& old u)) &&& lows
  (peel (peel (peel gain)) + lows) &&& flags

private def check (u : List ℕ) : Bool :=
  let a := score u 0 ||| score u 1
  if a = flags then true else
  let b := a ||| score u 11
  if b = flags then true else
  (b ||| score u 2 ||| score u 12 ||| score u 13) == flags

private def search (xs tail : List ℕ) : ℕ → Bool
  | 0 => check tail
  | n+1 => xs.all fun i => search (xs.erase i) (i :: tail) n
termination_by structural n => n

private def lane (w s : ℕ) := w / 2^(340*s) % 2^340

private theorem lane_bit (w s b : ℕ) (hb : b < 340) :
    (lane w s).testBit b = w.testBit (340*s + b) := by
  simp [lane, Nat.testBit_mod_two_pow, hb, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem lane_lt (w s : ℕ) : lane w s < 2^340 := Nat.mod_lt _ (by decide)

private theorem lane_ext {w s x : ℕ} (hx : x < 2^340)
    (h : ∀ b < 340, w.testBit (340*s+b) = x.testBit b) : lane w s = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 340
  · exact (lane_bit _ _ _ hb).trans (h b hb)
  · have h' : 2^340 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow ((lane_lt w s).trans_le h')).trans
      (Nat.testBit_lt_two_pow (hx.trans_le h')).symm

private theorem lane_or (x y s : ℕ) : lane (x ||| y) s = lane x s ||| lane y s := by
  apply lane_ext (Nat.or_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_or, Nat.testBit_or, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_and (x y s : ℕ) : lane (x &&& y) s = lane x s &&& lane y s := by
  apply lane_ext (Nat.and_lt_two_pow _ (lane_lt y s))
  intro b hb
  rw [Nat.testBit_and, Nat.testBit_and, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_xor (x y s : ℕ) : lane (x ^^^ y) s = lane x s ^^^ lane y s := by
  apply lane_ext (Nat.xor_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_xor, Nat.testBit_xor, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_fill (f : ℕ → ℕ) (hf : ∀ i, f i < 2^340) (n s : ℕ) :
    lane (fill f n) s = if s < n then f s else 0 := by
  induction n with
  | zero => simp [fill, lane]
  | succ n ih =>
    rw [fill, lane_or, ih]
    rcases lt_trichotomy s n with lt | eq | gt
    · have h : lane (f n <<< (340*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Nat.zero_testBit]
        rfl
      simp [lt, Nat.lt_succ_of_lt lt, h]
    · subst n
      have h : lane (f s <<< (340*s)) s = f s := by
        apply lane_ext (hf s)
        intro b hb
        simp [Nat.testBit_shiftLeft]
      simp [h]
    · have h : lane (f n <<< (340*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        have h' : 2^340 ≤ (2:ℕ)^(340*s+b-340*n) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow ((hf n).trans_le h')]
      simp [not_lt_of_ge gt.le, not_le_of_gt gt, h]

private theorem lane_lows (s : ℕ) (hs : s < 128) : lane lows s = 2^339-1 := by
  rw [lows, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_flags (s : ℕ) (hs : s < 128) : lane flags s = 2^339 := by
  rw [flags, lane_fill _ (fun _ => by decide), if_pos hs]

private def Small (w : ℕ) := ∀ s < 128, lane w s < 2^339

private theorem small_lows : Small lows := by
  intro s hs
  rw [lane_lows s hs]; decide

private theorem small_remainder {w : ℕ} (h : Small w) (s : ℕ) (hs : s < 128) :
    2 * (w % 2^(340*s)) < 2^(340*s) := by
  cases s with
  | zero => simp [Nat.mod_one]
  | succ s =>
    have hw := h s (by omega)
    change w / 2^(340*s) % 2^340 < 2^339 at hw
    rw [Nat.mul_succ, pow_add, Nat.mod_mul]
    have hmod := Nat.mod_lt w (show 0 < (2:ℕ)^(340*s) by positivity)
    have hmul := Nat.mul_le_mul_left ((2:ℕ)^(340*s)) (show _ + 1 ≤ 2^339 from hw)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem lane_plus {w s : ℕ} (h : Small w) (hs : s < 128) :
    lane (w + lows) s = lane w s + (2^339-1) := by
  have h₁ := small_remainder h s hs
  have h₂ := small_remainder small_lows s hs
  have hg := h s hs
  change (w+lows) / 2^(340*s) % 2^340 = _
  rw [Nat.add_div (by positivity : 0 < (2:ℕ)^(340*s)), if_neg (by omega), add_zero, Nat.add_mod]
  change (lane w s + lane lows s) % 2^340 = _
  rw [lane_lows s hs, Nat.mod_eq_of_lt (by omega)]

private theorem small_peel {w : ℕ} (h : Small w) : Small (peel w) := by
  intro s hs
  rw [peel, lane_and]
  exact lt_of_le_of_lt Nat.and_le_left (h s hs)

private theorem lost_bit {w s : ℕ} (h : Small w) (hs : s < 128) (hne : lane w s ≠ 0) :
    ∃ b, (lane w s).testBit b = true ∧ (lane (peel w) s).testBit b = false := by
  have hg := h s hs
  by_contra! hall
  have he : lane w s + (2^339-1) = 2^339 + (lane w s - 1) := by omega
  have low : lane w s ≤ lane w s - 1 := by
    apply Nat.le_of_testBit
    intro b hb
    have hb' : b < 339 := by
      by_contra! ht
      rw [Nat.testBit_lt_two_pow (hg.trans_le (Nat.pow_le_pow_right (by decide) ht))] at hb
      contradiction
    have he' := hall b hb
    rw [peel, lane_and, lane_plus h hs, Nat.testBit_and, he] at he'
    have hbit : (2^339 + (lane w s - 1)).testBit b = (lane w s - 1).testBit b := by
      have hm : (2^339 + (lane w s - 1)) % 2^339 = lane w s - 1 := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hm' := congrArg (fun v : ℕ => v.testBit b) hm
      simpa only [Nat.testBit_mod_two_pow, decide_eq_true hb', Bool.true_and] using hm'
    simpa [hbit, hb] using he'
  omega

private theorem peel_sub {w s b : ℕ} (h : (lane (peel w) s).testBit b = true) :
    (lane w s).testBit b = true := by
  rw [peel, lane_and, Nat.testBit_and] at h
  exact (Bool.and_eq_true_iff.mp h).1

private theorem peel_count {w s : ℕ} (h : Small w) (hs : s < 128) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S) (n : ℕ)
    (hne : lane (peel^[n] w) s ≠ 0) : n + 1 ≤ S.card := by
  induction n generalizing w S with
  | zero =>
    obtain ⟨b,hb,_⟩ := lost_bit h hs hne
    exact Finset.card_pos.mpr ⟨b,bits b hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hne
    have hw : lane w s ≠ 0 := by
      intro hz
      apply hne
      have z (j : ℕ) : lane (peel^[j] w) s = 0 := by
        induction j with
        | zero => exact hz
        | succ j hj => rw [Function.iterate_succ_apply', peel, lane_and, hj, Nat.zero_and]
      rw [← Function.iterate_succ_apply]; exact z _
    obtain ⟨b,hb,hb'⟩ := lost_bit h hs hw
    have m := bits b hb
    have he (a : ℕ) (ha : (lane (peel w) s).testBit a = true) : (a : ℤ) ∈ S.erase b := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,bits a (peel_sub ha)⟩
      intro h'
      have : a = b := by omega
      subst a; rw [hb'] at ha; contradiction
    have ih' := ih (small_peel h) (S.erase b) he hne
    have := Finset.card_erase_add_one m
    omega

private theorem flag_count {w s : ℕ} (h : Small w) (hs : s < 128) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S)
    (ok : lane ((peel (peel (peel w)) + lows) &&& flags) s ≠ 0) : 4 ≤ S.card := by
  apply peel_count h hs S bits 3
  change lane (peel (peel (peel w))) s ≠ 0
  intro he
  apply ok
  rw [lane_and, lane_plus (small_peel (small_peel (small_peel h))) hs, he, lane_flags s hs]
  decide

private theorem lane_shift {w s d : ℕ} (h : ∀ i < 128, lane w i ≤ 1) (hs : s < 128)
    (hd : d < 339) : lane (w <<< d) s = lane w s <<< d := by
  have hh : lane w s <<< d < 2^340 := by
    rw [Nat.shiftLeft_eq]
    have hg := Nat.mul_le_mul_right (2^d) (h s hs)
    rw [one_mul] at hg
    exact hg.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply lane_ext hh
  intro b hb
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hd' : d ≤ b
  · rw [decide_eq_true (by omega : 340*s+b ≥ d), decide_eq_true hd',
        Nat.add_sub_assoc hd', lane_bit _ _ _ (by omega)]
  · rw [decide_eq_false (show ¬b ≥ d from hd'), Bool.false_and]
    cases s with
    | zero => simp [show ¬b ≥ d from hd']
    | succ s =>
      have hx : lane w s < 2^(340+b-d) := lt_of_le_of_lt (h s (by omega))
        (one_lt_pow₀ (by decide) (by omega))
      rw [show 340*s.succ+b-d = 340*s+(340+b-d) by omega,
        ← lane_bit w s _ (by omega), Nat.testBit_lt_two_pow hx, Bool.and_false]

private theorem lane_sign (s i : ℕ) (hs : s < 128) : lane (sign i) s = (high s i).toNat := by
  rw [sign, lane_fill _ (fun _ => (Bool.toNat_le _).trans_lt (by decide)), if_pos hs]

private theorem lane_units (s : ℕ) (hs : s < 128) : lane units s = 1 := by
  rw [units, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_mark {w s d : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 128, lane w i = (f i).toNat) (hs : s < 128) (hd : d < 339) (b : ℕ) :
    (lane (w <<< d) s).testBit b = true ↔ f s = true ∧ d = b := by
  rw [lane_shift (fun i hi => (h i hi).le.trans (Bool.toNat_le _)) hs hd, h s hs]
  cases f s <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem lane_neg {w : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 128, lane w i = (f i).toNat) (s : ℕ) (hs : s < 128) :
    lane (units ^^^ w) s = (!f s).toNat := by
  rw [lane_xor, lane_units s hs, h s hs]
  cases f s <;> rfl

private def val (u : List ℕ) (s i : ℕ) := if high s i then 13-height u i else height u i

private theorem sq_bound {i j : ℕ} (hi : i < 14) (hj : j < 14) : sq i j ≤ 169 := by
  exact Nat.pow_le_pow_left (show i - j + (j - i) ≤ 13 by omega) 2

private theorem sq_rev {i j : ℕ} (hi : i < 14) (hj : j < 14) : sq (13-i) (13-j) = sq i j := by
  unfold sq; congr 1; omega

private theorem sq_flip {i j : ℕ} (hi : i < 14) (hj : j < 14) : sq (13-i) j = sq i (13-j) := by
  unfold sq; congr 1; omega

private theorem old_bit {u : List ℕ} {s i j : ℕ} (hs : s < 128)
    (hi : i < 14) (hj : j < 14) (hx : height u i < 14) (hy : height u j < 14) :
    (lane (oldEdge u i j) s).testBit (sq i j + sq (val u s i) (val u s j)) = true := by
  have hop : ∀ a < 128, lane (sign i ^^^ sign j) a = (high a i ^^ high a j).toNat := by
    intro a ha
    rw [lane_xor, lane_sign a _ ha, lane_sign a _ ha]
    cases high a i <;> cases high a j <;> rfl
  have d₁ := sq_bound hi hj
  have d₂ := sq_bound hx hy
  have d₃ := sq_bound hx (show 13-height u j < 14 by omega)
  unfold oldEdge
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true]
  rw [lane_mark (f := fun a => !(high a i ^^ high a j)) (lane_neg (f := fun a => high a i ^^ high a j) hop) hs (by omega),
      lane_mark (f := fun a => high a i ^^ high a j) hop hs (by omega)]
  cases ei : high s i <;> cases ej : high s j <;>
    simp [val, ei, ej, sq_rev hx hy, sq_flip hx hy]

private theorem new_bit {u : List ℕ} {s k j b : ℕ} (hs : s < 128)
    (hk : k < 14) (hj : j < 14) (hy : height u j < 14)
    (ht : (lane (newEdge u k j) s).testBit b = true) :
    val u s j ≠ k ∧ j^2 + sq k (val u s j) = b := by
  have d₁ : j^2 ≤ 169 := Nat.pow_le_pow_left (show j ≤ 13 by omega) 2
  have d₂ := sq_bound hk hy
  have d₃ := sq_bound hk (show 13-height u j < 14 by omega)
  have hsign : ∀ a < 128, lane (sign j) a = (high a j).toNat := fun a ha => lane_sign a j ha
  unfold newEdge at ht
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht|ht
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => !high a j) (lane_neg (f := fun a => high a j) hsign) hs (by omega)] at ht
      have h : high s j = false := by simpa using ht.1
      simpa only [val, h, Bool.false_eq_true, ↓reduceIte] using And.intro (by assumption : height u j ≠ k) ht.2
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => high a j) hsign hs (by omega)] at ht
      simpa only [val, ht.1, ↓reduceIte] using And.intro (by assumption : 13-height u j ≠ k) ht.2

private theorem merge_bit (f : ℕ → ℕ) (n s b : ℕ) :
    (lane (merge f n) s).testBit b = true ↔ ∃ i < n, (lane (f i) s).testBit b = true := by
  induction n with
  | zero => simp [merge, lane]
  | succ n ih =>
    rw [merge, lane_or, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
      · exact .inl ⟨i,lt,h⟩
      · exact .inr h

private theorem sign_code (n : ℕ) (f : ℕ → Bool) :
    ∃ s < 2^n, ∀ i < n, s.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    cases e : f n with
    | false =>
      refine ⟨s,hs.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · exact h i lt
      · exact (Nat.testBit_lt_two_pow hs).trans e.symm
    | true =>
      have hm : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      refine ⟨s ||| 2^n,Nat.or_lt_two_pow (hs.trans hm) hm,fun i hi => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · simp [ne_of_gt lt, h i lt]
      · simp [e]

private theorem decode (p : Equiv.Perm (Fin 14))
    (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i)) :
    ∃ (u : List ℕ) (s : ℕ), u.Perm (List.range 7) ∧ s < 128 ∧
      (∀ i < 14, height u i < 7) ∧ (∀ i : Fin 14, val u s i.val = (p i).val) := by
  let row (i : Fin 7) : Fin 14 := ⟨i,by omega⟩
  let q (i : Fin 7) := coord (p (row i)).val
  have bound (i : Fin 7) : q i < 7 := by unfold q coord; omega
  have inj : Function.Injective q := by
    intro i j hij
    change coord (p (row i)).val = coord (p (row j)).val at hij
    unfold coord at hij
    have e : p (row i) = p (row j) ∨ p (row i) = (p (row j)).rev := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [← hr] at e
    rcases e with e|e <;> replace e := p.injective e <;>
      simp only [Fin.ext_iff, row, Fin.val_rev] at e <;> omega
  let u := List.ofFn q
  have perm_len : u.length = 7 := List.length_ofFn
  have perm : u.Perm (List.range 7) := by
    have nd : u.Nodup := List.nodup_ofFn.mpr inj
    apply List.perm_of_nodup_nodup_toFinset_eq nd List.nodup_range
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
      exact List.mem_toFinset.mpr (List.mem_range.mpr (bound i))
    · rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range, perm_len]
  let f (i : ℕ) := if hi : i < 7 then decide (7 ≤ (p (row ⟨i,hi⟩)).val) else false
  obtain ⟨s,hs,code⟩ := sign_code 7 f
  have read (i : ℕ) (hi : i < 14) : height u i = q ⟨coord i,by unfold coord; omega⟩ := by
    have hc : coord i < u.length := by simp only [u, List.length_ofFn, coord]; omega
    unfold height
    rw [List.getElem?_eq_getElem hc]
    exact List.getElem_ofFn hc
  refine ⟨u,s,perm,hs,fun i hi => (read i hi).trans_lt (bound _),?_⟩
  intro i
  have hi : coord i < 7 := by unfold coord; omega
  let j : Fin 7 := ⟨coord i,hi⟩
  have hs' : s.testBit (coord i) = decide (7 ≤ (p (row j)).val) := by
    rw [code _ hi]
    exact dif_pos hi
  have hu : height u i = coord (p (row j)).val := read _ i.isLt
  unfold val high
  rw [hs', hu]
  by_cases hh : 7 ≤ i.val
  · have he : row j = i.rev := by simp only [row,j,coord,Fin.ext_iff,Fin.val_rev]; omega
    rw [he,hr,Fin.val_rev,decide_eq_true hh]
    unfold coord
    simp; split <;> omega
  · have he : row j = i := by simp only [row,j,coord,Fin.ext_iff]; omega
    rw [he,decide_eq_false hh]
    unfold coord
    by_cases hv : 7 ≤ (p i).val <;> simp [hv] <;> omega

private theorem search_perm {u xs : List ℕ} (h : u.Perm xs) (tail : List ℕ)
    (ok : search xs tail u.length = true) : check (u.reverse ++ tail) = true := by
  induction u generalizing xs tail with
  | nil => simpa [search] using ok
  | cons a u ih =>
    have ha : a ∈ xs := h.mem_iff.mp (by simp)
    have hp : u.Perm (xs.erase a) := (h.trans (List.perm_cons_erase ha)).cons_inv
    rw [List.length_cons, search, List.all_eq_true] at ok
    simpa [List.reverse_cons] using ih hp (a :: tail) (ok a ha)

private theorem search_step {xs tail : List ℕ} {n : ℕ}
    (ok : ∀ i ∈ xs, search (xs.erase i) (i :: tail) n = true) : search xs tail (n+1) = true := by
  rw [search, List.all_eq_true]; exact ok

private def colors (p : Equiv.Perm (Fin 14)) : Finset ℤ :=
  (Finset.univ.filter (fun q : Fin 14 × Fin 14 => q.1 < q.2)).image
    (fun q => ((q.1 : ℤ) - q.2)^2 + ((p q.1 : ℤ) - p q.2)^2)

private theorem sq_int (a b : ℕ) : (sq a b : ℤ) = ((a : ℤ) - b)^2 := by
  unfold sq
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

private theorem left_old {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val)
    (i j : Fin 14) (hij : i < j) (hl : i.val+j.val ≤ 13) :
    (lane (old u) s).testBit (sq i j + sq (p i) (p j)) = true := by
  have hi := hu i i.isLt
  have hj := hu j j.isLt
  unfold old
  apply (merge_bit _ _ _ _).mpr
  refine ⟨i.val, by omega, ?_⟩
  apply (merge_bit _ _ _ _).mpr
  refine ⟨j.val-(i.val+1), by omega, ?_⟩
  rw [show i.val+1+(j.val-(i.val+1)) = j.val by omega, ← hv i, ← hv j]
  exact old_bit hs i.isLt j.isLt (by omega) (by omega)

private theorem covers {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    {b : ℕ} (hb : (b : ℤ) ∈ colors p) : (lane (old u) s).testBit b = true := by
  obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_image.mp hb
  have lt : i < j := (Finset.mem_filter.mp hij).2
  have eq : sq i j + sq (p i) (p j) = b := by
    apply Int.ofNat_injective
    change ((sq i j + sq (p i) (p j) : ℕ) : ℤ) = (b : ℤ)
    rw [Nat.cast_add, sq_int, sq_int]; exact he
  rw [← eq]
  by_cases hl : i.val + j.val ≤ 13
  · exact left_old hs hu hv i j lt hl
  have hrev (a b : Fin 14) : sq b.rev a.rev = sq a b := by
    rw [Fin.val_rev, Fin.val_rev]; unfold sq; congr 1; omega
  have h := left_old hs hu hv j.rev i.rev
    (by simp only [Fin.lt_def, Fin.val_rev]; omega) (by rw [Fin.val_rev, Fin.val_rev]; omega)
  rwa [hr,hr,hrev,hrev] at h

private theorem score_ok {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    (k : ℕ) (hk : k < 14) (win : lane (score u k) s ≠ 0) :
    ∃ y : Fin 14, 0 ≠ y ∧ (∀ i : Fin 14, (i = 0 ∨ i = y) → ¬ (i.rev = 0 ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap 0 y) \ colors p).card := by
  unfold score at win
  split at win
  · simp [lane] at win
  rename_i he
  let y := p.symm ⟨k,hk⟩
  have hy : (p y).val = k := by simp [y]
  have h0 : height u 0 = coord (p 0).val := by
    have b := hu 0 (by decide)
    rw [← hv]
    change height u 0 = coord (val u s 0)
    unfold val coord
    split <;> omega
  have hne : y ≠ 0 := by
    intro e
    rw [e] at hy
    exact he (by rw [h0,hy])
  have hlast : y ≠ (0 : Fin 14).rev := by
    intro e
    rw [e,hr,Fin.val_rev] at hy
    apply he
    rw [h0]; unfold coord; omega
  refine ⟨y,hne.symm,?_,?_⟩
  · have good : ∀ a : Fin 14, a ≠ 0 → a ≠ (0 : Fin 14).rev →
        ∀ i : Fin 14, (i = 0 ∨ i = a) → ¬ (i.rev = 0 ∨ i.rev = a) := by decide
    exact good y hne hlast
  apply flag_count _ hs _ _ win
  · intro r hr'
    rw [lane_and, lane_lows _ hr']
    exact Nat.and_lt_two_pow _ (by decide)
  intro b hb
  rw [lane_and, lane_xor, lane_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and] at hb
  have bit := (Bool.and_eq_true_iff.mp hb).1
  have proj : ∀ a c : Bool, (a ^^ (a && c)) = true → a = true ∧ c = false := by decide
  obtain ⟨new,not_old⟩ := proj _ _ bit
  apply Finset.mem_sdiff.mpr
  refine ⟨?_,fun h => ?_⟩
  · obtain ⟨j,hj,hit⟩ := (merge_bit _ _ _ _).mp new
    have ht := hu (j+1) (by omega)
    obtain ⟨ne,eq⟩ := new_bit hs hk (by omega) (by omega) hit
    let i : Fin 14 := ⟨j+1,by omega⟩
    have hi : 0 < i := by change 0 < j+1; omega
    have hpi : val u s (j+1) = (p i).val := hv i
    rw [hpi] at ne eq
    have ne' : i ≠ y := by intro h; rw [h,hy] at ne; contradiction
    apply Finset.mem_image.mpr
    refine ⟨(0,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hi.ne' ne', hy, Fin.val_zero, Nat.cast_zero]
    rw [← eq]
    simp only [Nat.cast_add, sq_int, Nat.cast_pow, i]
    ring
  · rw [covers hs hu hv hr h] at not_old; contradiction

private theorem pick {u : List ℕ} {s : ℕ} (hs : s < 128) (ok : check u = true) :
    ∃ k < 14, lane (score u k) s ≠ 0 := by
  by_contra! fail
  have hf := lane_flags s hs
  unfold check at ok
  dsimp only at ok
  split at ok
  · rename_i e
    rw [← e, lane_or, fail 0 (by decide), fail 1 (by decide)] at hf
    revert hf; decide
  split at ok
  · rename_i e
    rw [← e, lane_or, lane_or, fail 0 (by decide), fail 1 (by decide), fail 11 (by decide)] at hf
    revert hf; decide
  have e := eq_of_beq ok
  rw [← e] at hf
  simp only [lane_or, fail 0 (by decide), fail 1 (by decide), fail 11 (by decide),
    fail 2 (by decide), fail 12 (by decide), fail 13 (by decide)] at hf
  revert hf; decide

-- Split by the last two rows. Each kernel check processes 5! unsigned
-- permutations. The division keeps the evaluator's live cache bounded.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last0 : search ((List.range 7).erase 0) [0] 6 = true := by
  apply search_step
  intro j hj
  simp [List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last1 : search ((List.range 7).erase 1) [1] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last2 : search ((List.range 7).erase 2) [2] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last3 : search ((List.range 7).erase 3) [3] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last4 : search ((List.range 7).erase 4) [4] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last5 : search ((List.range 7).erase 5) [5] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1800 in
private theorem last6 : search ((List.range 7).erase 6) [6] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

private theorem checked : search (List.range 7) [] 7 = true := by
  apply search_step
  intro i hi
  change i ∈ [0,1,2,3,4,5,6] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact last0
  · exact last1
  · exact last2
  · exact last3
  · exact last4
  · exact last5
  · exact last6

private theorem conclusion (p : Equiv.Perm (Fin 14))
    (hr : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin 14, x ≠ y ∧
      (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap x y) \ colors p).card := by
  have rev (i : Fin 14) : p i.rev = (p i).rev := by
    have h := DFunLike.congr_fun hr i.rev
    simpa [Equiv.Perm.mul_apply] using h.symm
  obtain ⟨u,s,hp,hs,hu,hv⟩ := decode p rev
  have len : u.reverse.length = 7 := by rw [List.length_reverse, hp.length_eq, List.length_range]
  have ok := search_perm ((List.reverse_perm u).trans hp) [] (len.symm ▸ checked)
  rw [List.reverse_reverse, List.append_nil] at ok
  obtain ⟨k,hk,win⟩ := pick hs ok
  exact ⟨0,score_ok hs hu hv rev k hk win⟩

end Rook14

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n he lo hi
  obtain ⟨k,hk⟩ := he
  have hn : n = 14 := by omega
  subst hn
  exact Rook14.conclusion
