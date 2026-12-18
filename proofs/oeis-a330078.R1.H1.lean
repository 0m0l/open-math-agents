import OMAReductions.R_oeis_a330078_R1
import Mathlib

/-!
# Erdos-Nicolas inequality H(n) < d(n) for 5040 < n <= 20000 (oeis-a330078.R1.H1)

Proves `OMA.R_oeis_a330078_R1.H1`: for every `5040 < n ≤ 20000`, `H n < n.divisors.card`.
Certifies sorted divisor lists via bounded trial division up to `isqrt n` (`divsLoop`),
upper-bounds `10000 * H n` in `ℕ` by `pairSum (divs n)` (`∑ (1 + 9999 / (b - a))`),
and verifies `pairSum (divs n) < 10000 * (divs n).length` across `150` kernel blocks.

Source: https://oeis.org/A330078
-/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def divsLoop (n d rem : ℕ) (small large : List ℕ) : List ℕ :=
  match rem with
  | 0 => small.reverse ++ large
  | rem' + 1 =>
    match Nat.blt n (Nat.mul d d) with
    | true => small.reverse ++ large
    | false =>
      match Nat.beq (Nat.mod n d) 0 with
      | true =>
        let q := Nat.div n d
        match Nat.beq d q with
        | true => small.reverse ++ d :: large
        | false => divsLoop n (Nat.add d 1) rem' (d :: small) (q :: large)
      | false => divsLoop n (Nat.add d 1) rem' small large

private def DivInv (n d : ℕ) (small large : List ℕ) : Prop :=
  small.Pairwise (· > ·) ∧
  large.Pairwise (· < ·) ∧
  (∀ x, x ∈ small ↔ x ∣ n ∧ 1 ≤ x ∧ x < d) ∧
  (∀ x, x ∈ large ↔ x ∣ n ∧ n < d * x ∧ x ≤ n) ∧
  (∀ x ∈ large, d ≤ x)

private lemma divsLoop_finish {n d : ℕ} (hn_pos : 0 < n) (hsq : n < d * d)
    {small large : List ℕ} (hinv : DivInv n d small large) :
    (small.reverse ++ large).Pairwise (· < ·) ∧
      (∀ x, x ∈ small.reverse ++ large ↔ x ∈ n.divisors) := by
  rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_reverse.mpr ?_, hl_pw, ?_⟩
    · simpa [gt_iff_lt] using hs_pw
    · intro a ha b hb
      have ha' := (hs_mem a).mp (List.mem_reverse.mp ha)
      have hb' := hl_ge b hb
      omega
  · intro x
    rw [List.mem_append, List.mem_reverse, hs_mem, hl_mem, Nat.mem_divisors]
    constructor
    · rintro (⟨hdvd, _, _⟩ | ⟨hdvd, _, _⟩) <;> exact ⟨hdvd, hn_pos.ne'⟩
    · rintro ⟨hdvd, _⟩
      have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd hn_pos
      have hx_le : x ≤ n := Nat.le_of_dvd hn_pos hdvd
      by_cases hlt : x < d
      · left; exact ⟨hdvd, hx_pos, hlt⟩
      · right; refine ⟨hdvd, ?_, hx_le⟩
        have hle : d ≤ x := by omega
        calc n < d * d := hsq
          _ ≤ d * x := Nat.mul_le_mul_left d hle

private lemma divsLoop_spec :
    ∀ rem n d small large,
      0 < n → n ≤ 20000 → 1 ≤ d → 143 ≤ d + rem → DivInv n d small large →
      (divsLoop n d rem small large).Pairwise (· < ·) ∧
        (∀ x, x ∈ divsLoop n d rem small large ↔ x ∈ n.divisors)
  | 0, n, d, small, large, hn_pos, hn_le, _, hsum, hinv => by
    have hsq : n < d * d := by nlinarith
    simpa [divsLoop] using divsLoop_finish hn_pos hsq hinv
  | rem' + 1, n, d, small, large, hn_pos, hn_le, hd1, hsum, hinv => by
    dsimp [divsLoop]
    cases hgt : Nat.blt n (Nat.mul d d); swap
    · dsimp only
      have hsq : n < d * d := by simpa [nat_mul_eq] using Nat.blt_eq.mp hgt
      exact divsLoop_finish hn_pos hsq hinv
    dsimp only
    have hd_sq : d * d ≤ n := by
      by_contra hlt
      have ht : Nat.blt n (Nat.mul d d) = true := Nat.blt_eq.mpr (by simpa [nat_mul_eq] using (by omega : n < d * d))
      rw [ht] at hgt; contradiction
    cases hdiv : Nat.beq (Nat.mod n d) 0; swap
    · dsimp only
      have hmod0 : n % d = 0 := by simpa [nat_mod_eq] using Nat.eq_of_beq_eq_true hdiv
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      set q := Nat.div n d
      have hq_eq : d * q = n := by simpa [q, nat_div_eq] using Nat.mul_div_cancel' hdvd
      have hqdvd : q ∣ n := ⟨d, by rw [Nat.mul_comm, hq_eq]⟩
      have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqdvd hn_pos
      have hq_le : q ≤ n := Nat.le_of_dvd hn_pos hqdvd
      have hd_le_q : d ≤ q := by nlinarith
      rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
      cases heq : Nat.beq d q; swap
      · dsimp only
        have hdeq : d = q := Nat.eq_of_beq_eq_true heq
        have hn_sq : n = d * d := by rw [← hq_eq, ← hdeq]
        refine ⟨?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨List.pairwise_reverse.mpr (by simpa [gt_iff_lt] using hs_pw), ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hl_pw⟩
            have hy' := (hl_mem y).mp hy
            nlinarith
          · intro a ha b hb
            have ha' := (hs_mem a).mp (List.mem_reverse.mp ha)
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb_l
            · omega
            · have := hl_ge b hb_l; omega
        · intro x
          rw [List.mem_append, List.mem_reverse, List.mem_cons, hs_mem, hl_mem, Nat.mem_divisors]
          constructor
          · rintro (⟨hx, _, _⟩ | rfl | ⟨hx, _, _⟩) <;> exact ⟨‹_›, hn_pos.ne'⟩
          · rintro ⟨hx, _⟩
            have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hx hn_pos
            have hx_le : x ≤ n := Nat.le_of_dvd hn_pos hx
            rcases lt_trichotomy x d with hlt | rfl | hgt_d
            · left; exact ⟨hx, hx_pos, hlt⟩
            · right; left; rfl
            · right; right; exact ⟨hx, by nlinarith, hx_le⟩
      · dsimp only
        have hdlq : d < q := by
          have : d ≠ q := by
            intro h; rw [h] at heq
            have ht : Nat.beq q q = true := Nat.beq_refl q
            rw [ht] at heq; contradiction
          omega
        have hinv' : DivInv n (d + 1) (d :: small) (q :: large) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨fun y hy => ((hs_mem y).mp hy).2.2, hs_pw⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hl_pw⟩
            have hy' := (hl_mem y).mp hy
            nlinarith
          · intro x
            rw [List.mem_cons, hs_mem]
            constructor
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hdvd, hd1, by omega⟩
              · exact ⟨h1, h2, by omega⟩
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.eq_or_lt_of_le (show x ≤ d by omega) with rfl | hxlt
              · left; rfl
              · right; exact ⟨h1, h2, hxlt⟩
          · intro x
            rw [List.mem_cons, hl_mem]
            constructor
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hqdvd, by nlinarith, hq_le⟩
              · exact ⟨h1, by nlinarith, h3⟩
            · rintro ⟨hx, hlt_dx, hx_le⟩
              by_cases hdx : n < d * x
              · right; exact ⟨hx, hdx, hx_le⟩
              · left
                rcases hx with ⟨t, rfl⟩
                have ht_ge : d ≤ t := by
                  by_contra hlt_t
                  apply hdx
                  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos ⟨t, rfl⟩ hn_pos
                  rw [Nat.mul_comm] at *
                  nlinarith
                have ht_le : t ≤ d := by
                  by_contra hgt_t
                  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos ⟨t, rfl⟩ hn_pos
                  nlinarith
                have hteq : t = d := by omega
                subst hteq
                nlinarith
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx_l
            · omega
            · have hxd : d ≤ x := hl_ge x hx_l
              have hx' := (hl_mem x).mp hx_l
              have hxne : x ≠ d := by intro h; subst h; nlinarith
              omega
        simpa [nat_add_eq] using divsLoop_spec rem' n (d + 1) (d :: small) (q :: large) hn_pos hn_le (by omega) (by omega) hinv'
    · dsimp only
      have hndvd : ¬ (d ∣ n) := by
        intro hd
        have ht : Nat.beq (Nat.mod n d) 0 = true := by simpa [nat_mod_eq] using Nat.mod_eq_zero_of_dvd hd
        rw [ht] at hdiv; contradiction
      rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
      have hinv' : DivInv n (d + 1) small large := by
        refine ⟨hs_pw, hl_pw, ?_, ?_, ?_⟩
        · intro x
          rw [hs_mem]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
          · rintro ⟨h1, h2, h3⟩
            have hxne : x ≠ d := by intro h; subst h; exact hndvd h1
            exact ⟨h1, h2, by omega⟩
        · intro x
          rw [hl_mem]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith, h3⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            by_contra hle_dx
            rcases h1 with ⟨t, ht⟩
            have hx_pos : 0 < x := by
              by_contra h0
              have hx0 : x = 0 := by omega
              subst hx0; simp at ht; omega
            have hteq : t = d := by nlinarith
            subst hteq
            exact hndvd ⟨x, by simpa [Nat.mul_comm] using ht⟩
        · intro x hx
          have hxd := hl_ge x hx
          have hxne : x ≠ d := by intro h; rw [h] at hx; exact hndvd ((hl_mem d).mp hx).1
          omega
      simpa [nat_add_eq] using divsLoop_spec rem' n (d + 1) small large hn_pos hn_le (by omega) (by omega) hinv'

private def divsOf (n : ℕ) : List ℕ := divsLoop n 1 142 [] []

private lemma divsOf_spec {n : ℕ} (hn_pos : 0 < n) (hn_le : n ≤ 20000) :
    (divsOf n).Pairwise (· < ·) ∧ (∀ x, x ∈ divsOf n ↔ x ∈ n.divisors) := by
  have hinv0 : DivInv n 1 [] [] := by
    refine ⟨List.Pairwise.nil, List.Pairwise.nil, ?_, ?_, ?_⟩
    · intro x; simp; omega
    · intro x; simp
    · intro x hx; simp at hx
  exact divsLoop_spec 142 n 1 [] [] hn_pos hn_le le_rfl (by omega) hinv0

private def pairsList : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsList xs

private lemma pairsList_mem (l : List ℕ) (hl : l.Pairwise (· < ·)) (a b : ℕ) :
    (a, b) ∈ pairsList l ↔ a ∈ l ∧ b ∈ l ∧ a < b := by
  induction l with
  | nil => simp [pairsList]
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl
    simp only [pairsList, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl, rfl⟩ | hrec)
      · exact ⟨Or.inl rfl, Or.inr hy, hpw.1 y hy⟩
      · rcases (ih hpw.2).mp hrec with ⟨ha, hb, hab⟩
        exact ⟨Or.inr ha, Or.inr hb, hab⟩
    · rintro ⟨ha, hb, hab⟩
      rcases ha with rfl | ha_xs <;> rcases hb with rfl | hb_xs
      · omega
      · left; exact ⟨b, hb_xs, rfl, rfl⟩
      · have := hpw.1 a ha_xs; omega
      · right; exact (ih hpw.2).mpr ⟨ha_xs, hb_xs, hab⟩

private lemma pairsList_nodup (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (pairsList l).Nodup := by
  induction l with
  | nil => simp [pairsList]
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl
    rw [pairsList, List.nodup_append]
    refine ⟨?_, ih hpw.2, ?_⟩
    · exact (List.nodup_map_iff (by intro u v huv; exact (Prod.mk.inj huv).2)).mpr hpw.2.nodup
    · intro p hp1 q hq heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨y, _, rfl⟩
      have hmem := ((pairsList_mem xs hpw.2 x y).mp hq).1
      have := hpw.1 x hmem
      omega

private def pairSumWith (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => Nat.add (Nat.add 1 (Nat.div 9999 (Nat.sub y x))) (pairSumWith x ys)

private lemma pairSumWith_eq (x : ℕ) (l : List ℕ) :
    pairSumWith x l = (l.map (fun y => 1 + 9999 / (y - x))).sum := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp [pairSumWith, nat_div_eq, ih]

private def pairSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (pairSumWith x xs) (pairSum xs)

private lemma pairSum_eq (l : List ℕ) :
    pairSum l = ((pairsList l).map (fun p => 1 + 9999 / (p.2 - p.1))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [pairSum, pairsList, List.map_append, List.sum_append, pairSumWith_eq, ih, List.map_map, Function.comp_def]

private def checkOne (n : ℕ) : Bool :=
  let ds := divsOf n
  Nat.blt (pairSum ds) (Nat.mul 10000 ds.length)

private lemma checkOne_sound {n : ℕ} (hn_lo : 5040 < n) (hn_hi : n ≤ 20000) (h : checkOne n = true) :
    OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ) := by
  have hsp := divsOf_spec (by omega) hn_hi
  have hpw : (divsOf n).Pairwise (· < ·) := hsp.1
  have hnd_ds : (divsOf n).Nodup := hpw.nodup
  have hcard : n.divisors.card = (divsOf n).length := by
    have hfin : n.divisors = (divsOf n).toFinset := by
      ext x; rw [List.mem_toFinset, hsp.2]
    rw [hfin, List.toFinset_card_of_nodup hnd_ds]
  have hblt : pairSum (divsOf n) < 10000 * (divsOf n).length := by
    simpa [checkOne, nat_mul_eq] using Nat.blt_eq.mp h
  have hnd_pairs : (pairsList (divsOf n)).Nodup := pairsList_nodup (divsOf n) hpw
  have hfin_pairs : (n.divisors ×ˢ n.divisors).filter (fun p => p.1 < p.2) = (pairsList (divsOf n)).toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, pairsList_mem (divsOf n) hpw, hsp.2, and_assoc]
  have hnsum : pairSum (divsOf n) =
      ∑ p ∈ (pairsList (divsOf n)).toFinset, (1 + 9999 / (p.2 - p.1)) := by
    rw [pairSum_eq]
    exact (List.sum_toFinset (l := pairsList (divsOf n)) (f := fun p => 1 + 9999 / (p.2 - p.1)) hnd_pairs).symm
  have hsum_cast : (pairSum (divsOf n) : ℚ) =
      ∑ p ∈ (pairsList (divsOf n)).toFinset, ((1 + 9999 / (p.2 - p.1) : ℕ) : ℚ) := by
    rw [hnsum, Nat.cast_sum]
  have hbound : (10000 : ℚ) * OMA.S_oeis_a330078.H n ≤ (pairSum (divsOf n) : ℚ) := by
    dsimp [OMA.S_oeis_a330078.H]
    rw [hfin_pairs, Finset.mul_sum, hsum_cast]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [List.mem_toFinset, pairsList_mem (divsOf n) hpw] at hp
    have hg : 1 ≤ p.2 - p.1 := by omega
    have hdiv_le : 10000 ≤ (1 + 9999 / (p.2 - p.1)) * (p.2 - p.1) := by
      have hdm := Nat.div_add_mod 9999 (p.2 - p.1)
      have hmod_lt := Nat.mod_lt 9999 hg
      nlinarith
    have hdiff_pos : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) := by
      have hlt_q : (p.1 : ℚ) < (p.2 : ℚ) := Nat.cast_lt.mpr hp.2.2
      linarith
    rw [mul_one_div, div_le_iff₀ hdiff_pos]
    have hcast : ((p.2 - p.1 : ℕ) : ℚ) = (p.2 : ℚ) - (p.1 : ℚ) := Nat.cast_sub hp.2.2.le
    rw [← hcast]
    exact_mod_cast hdiv_le
  have hlt_q : (pairSum (divsOf n) : ℚ) < 10000 * ((n.divisors.card : ℕ) : ℚ) := by
    rw [hcard]
    exact_mod_cast hblt
  linarith

private def checkRange (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => checkOne lo && checkRange (lo + 1) len'

private lemma checkRange_sound :
    ∀ len lo, checkRange lo len = true → ∀ n, lo ≤ n → n < lo + len → 5040 < n → n ≤ 20000 →
      OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ)
  | 0, _, _, _, hn1, hn2, _, _ => by omega
  | len' + 1, lo, h, n, hn1, hn2, h5040, h20000 => by
    dsimp [checkRange] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hn1 with rfl | hlt
    · exact checkOne_sound h5040 h20000 h.1
    · exact checkRange_sound len' (lo + 1) h.2 n hlt (by omega) h5040 h20000


set_option maxHeartbeats 200000000 in
private lemma hall : ∀ j, j < 150 → checkRange (5041 + 100 * j) 100 = true := by
  rintro j hj
  interval_cases j <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a330078_R1.H1 := by
  intro n hn1 hn2
  set k := (n - 5041) / 100 with hk
  have hk150 : k < 150 := by
    rw [hk, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 100)]
    omega
  have h := hall k hk150
  refine checkRange_sound 100 (5041 + 100 * k) h n ?_ ?_ hn1 hn2
  · have hd := Nat.div_mul_le_self (n - 5041) 100
    omega
  · have hd := Nat.div_add_mod (n - 5041) 100
    have hm := Nat.mod_lt (n - 5041) (by norm_num : 0 < 100)
    omega
