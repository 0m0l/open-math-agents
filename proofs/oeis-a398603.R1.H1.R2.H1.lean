import OMAReductions.R_oeis_a398603_R1_H1_R2

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 8192 in
section

namespace A398603Lower
open OMA.S_oeis_a398603 OMA.R_oeis_a398603_R1_H1_R2

private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

private def repeatMask (w q a : ℕ) : ℕ :=
  a * ((2^(q*(w/q+1))-1)/(2^q-1))

private def lowBits (w : ℕ) : ℕ := 2^w-1

private def okPrimeMask (w p : ℕ) : ℕ :=
  lowBits w ^^^ (repeatMask w p 1 ^^^ repeatMask w (p*p) 1)

private def allowed (w : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun x p => x &&& okPrimeMask w p) (lowBits w &&& repeatMask w 8 55)

private def runMask (d S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | f+1, n =>
    if n ≤ 1 then S else
    let r := runMask d S f (n/2)
    let t := r &&& (r >>> ((n/2)*d))
    if n%2 == 0 then t else t &&& (S >>> ((n-1)*d))

private def checkRuns (w n stride steps : ℕ) (ps : List ℕ) : Bool :=
  let S := allowed w ps
  (List.range steps).all (fun k => runMask (stride*(k+1)) S 5 n == 0)

private def sievePrimes : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 571, 787, 1303]
private theorem repeatMask_bit {w q a i : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) : (repeatMask w q a).testBit i = a.testBit (i%q) := by
  have hr := Nat.mod_add_div w q
  have hb := Nat.mod_lt w hq
  have hbound : i < q*(w/q+1) := by rw [Nat.mul_succ]; omega
  rw [repeatMask, ← rep_eq hq, rep_bit hq ha hbound]

private theorem lowBits_bit (w i : ℕ) : (lowBits w).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa [lowBits] using h

private theorem multipleBit {w q i : ℕ} (hq : 0 < q) (hi : i < w) :
    (repeatMask w q 1).testBit i = decide (q ∣ i) := by
  have hq' : 1 < 2^q := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hq
  rw [repeatMask_bit hq hq' hi]
  have hbit : (2^0 : ℕ).testBit (i%q) = decide (0 = i%q) := Nat.testBit_two_pow
  simpa only [pow_zero, Nat.dvd_iff_mod_eq_zero, eq_comm] using hbit

private theorem p1Good8 {v : ℕ} (hv : P1 v) : (55 : ℕ).testBit (v%8) = true := by
  obtain ⟨x, y, rfl⟩ := hv
  have htab : ∀ a b : Fin 8, (55 : ℕ).testBit ((a.val^2+b.val^2)%8) = true := by decide
  have h := htab ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩
  change (55 : ℕ).testBit (((x%8)^2+(y%8)^2)%8) = true at h
  rw [Nat.add_mod ((x%8)^2), ← Nat.pow_mod x, ← Nat.pow_mod y, ← Nat.add_mod] at h
  exact h

-- Same quadratic-residue obstruction as `primeSquare` in the imported reduction.
private theorem divSquare {p v : ℕ} (hp : p.Prime) (h3 : p%4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p*p ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, rfl⟩ := hv
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨z, hz⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+z^2, by rw [hu,hz]; ring⟩

private theorem okPrimeBit {w p i : ℕ} (hi : i < w) (hp : p.Prime) (h3 : p%4=3)
    (hs : P1 i) : (okPrimeMask w p).testBit i = true := by
  rw [okPrimeMask, Nat.testBit_xor, Nat.testBit_xor, lowBits_bit,
      multipleBit hp.pos hi, multipleBit (Nat.mul_pos hp.pos hp.pos) hi]
  by_cases hd : p ∣ i
  · have hq := divSquare hp h3 hs hd
    simp [hi, hd, hq]
  · have hn : ¬ p*p ∣ i := fun h => hd ((dvd_mul_right p p).trans h)
    simp [hi, hd, hn]

private theorem foldMaskBit (w i : ℕ) (ps : List ℕ) (S : ℕ)
    (hS : S.testBit i = true) (hps : ∀ p ∈ ps, (okPrimeMask w p).testBit i = true) :
    (ps.foldl (fun x p => x &&& okPrimeMask w p) S).testBit i = true := by
  induction ps generalizing S with
  | nil => exact hS
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [Nat.testBit_and, hS, hps p List.mem_cons_self]
    · exact fun q hq => hps q (List.mem_cons_of_mem _ hq)

private theorem sievePrimeOK : sievePrimes.all (fun p => decide (p.Prime ∧ p%4=3)) = true := by
  decide +kernel

private theorem allowedBit {w i : ℕ} (hi : i < w) (hs : P1 i) :
    (allowed w sievePrimes).testBit i = true := by
  unfold allowed
  apply foldMaskBit
  · rw [Nat.testBit_and, lowBits_bit, repeatMask_bit (by decide) (by decide) hi, p1Good8 hs]
    simp [hi]
  · intro p hp
    have H := of_decide_eq_true (List.all_eq_true.mp sievePrimeOK p hp)
    exact okPrimeBit hi H.1 H.2 hs

private theorem runSound (d S f n a : ℕ) (hpos : 0 < n) (hbound : n ≤ 2^f)
    (hs : ∀ j < n, S.testBit (a+j*d) = true) : (runMask d S f n).testBit a = true := by
  induction f generalizing a n with
  | zero =>
    simpa [runMask] using hs 0 hpos
  | succ f ih =>
    by_cases h : n ≤ 1
    · simpa [runMask,h] using hs 0 hpos
    have hpos' : 0 < n/2 := by omega
    have hbound' : n/2 ≤ 2^f := by rw [pow_succ] at hbound; omega
    have h0 := ih (n/2) a hpos' hbound' fun j hj => hs j (by omega)
    have h1 := ih (n/2) (a+(n/2)*d) hpos' hbound' (fun j hj => by
      rw [show a+(n/2)*d+j*d=a+(n/2+j)*d by ring]
      exact hs _ (by omega))
    have h2 := hs (n-1) (by omega)
    rw [Nat.add_comm a] at h1 h2
    rw [runMask, if_neg h]
    by_cases he : n%2=0
    · simp [he, Nat.testBit_and, Nat.testBit_shiftRight, h0, h1]
    · simp [he, Nat.testBit_and, Nat.testBit_shiftRight, h0, h1, h2]

private theorem forceFour {n a d : ℕ} (hn : 8 ≤ n) (hs : ∀ j < n, P1 (a+j*d)) : 4 ∣ d := by
  have tab : ∀ A D : Fin 8,
      (∀ j : Fin 8, (55 : ℕ).testBit ((A.val+j.val*D.val)%8) = true) → D.val%4=0 := by decide
  have hz := tab ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨d%8, Nat.mod_lt _ (by decide)⟩ (fun j => by
    have hj : j.val < n := j.isLt.trans_le hn
    have h := p1Good8 (hs j.val hj)
    change (55 : ℕ).testBit ((a%8+j.val*(d%8))%8) = true
    rwa [Nat.add_mod (a%8), Nat.mod_mod, Nat.mul_mod j.val (d%8), Nat.mod_mod,
      ← Nat.mul_mod j.val d, ← Nat.add_mod])
  change (d%8)%4=0 at hz
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem forceStride {n a d : ℕ} (hn : 13 ≤ n) (hs : ∀ j < n, P1 (a+j*d)) :
    (if n < 14 then 12 else if n < 22 then 84 else 924) ∣ d := by
  have h4 := forceFour (by omega) hs
  have h3 := forcedDivisor (p:=3) (by decide) (by decide) (by omega : 2*3 ≤ n) hs
  have h12 : 12 ∣ d := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
  by_cases h14 : n < 14
  · simpa [h14] using h12
  have h7 := forcedDivisor (p:=7) (by decide) (by decide) (by omega : 2*7 ≤ n) hs
  have h84 : 84 ∣ d := (by decide : Nat.Coprime 12 7).mul_dvd_of_dvd_of_dvd h12 h7
  by_cases h22 : n < 22
  · simpa [h14,h22] using h84
  have h11 := forcedDivisor (p:=11) (by decide) (by decide) (by omega : 2*11 ≤ n) hs
  have h924 : 924 ∣ d := (by decide : Nat.Coprime 84 11).mul_dvd_of_dvd_of_dvd h84 h11
  simpa [h14,h22] using h924

private theorem excludeBefore {n b stride steps m d : ℕ} (hn : 13 ≤ n) (hN : n ≤ 32)
    (hstride : stride = (if n < 14 then 12 else if n < 22 then 84 else 924))
    (hsteps : b ≤ stride*(steps+1)*(n-1))
    (hchecked : checkRuns b n stride steps sievePrimes = true)
    (hd : 0 < d) (hlen : d*(n-1) ≤ m) (hrep : ∀ i < n, P1 (m-d*i)) : b ≤ m := by
  by_contra! hmb
  let a := m-d*(n-1)
  have hf (j : ℕ) (hj : j < n) : P1 (a+j*d) := by
    have hJ := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    have he : a+j*d = m-d*(n-1-j) := by
      dsimp [a]
      rw [Nat.mul_sub d (n-1) j, Nat.mul_comm j d]
      omega
    rw [he]
    exact hrep _ (by omega)
  have hbits (j : ℕ) (hj : j < n) : (allowed b sievePrimes).testBit (a+j*d) = true := by
    have hJ := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    apply allowedBit _ (hf j hj)
    dsimp [a]
    rw [Nat.mul_comm j d]
    omega
  have hz := runSound d (allowed b sievePrimes) 5 n a (by omega) (by simpa using hN) hbits
  obtain ⟨k,hk⟩ := hstride ▸ forceStride hn hf
  have hkp : 0 < k := by
    by_contra! hp
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  have hku : k ≤ steps := by
    by_contra! hg
    have hm := Nat.mul_le_mul_left stride (show steps+1 ≤ k by omega)
    have hm' := Nat.mul_le_mul_right (n-1) hm
    rw [← hk] at hm'
    omega
  have hindex : k-1 ∈ List.range steps := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp hchecked _ hindex
  have hzero : runMask d (allowed b sievePrimes) 5 n = 0 := by
    have t := beq_iff_eq.mp hh
    rwa [Nat.sub_add_cancel hkp, ← hk] at t
  simp [hzero] at hz

private theorem c13 :
    checkRuns 2225 13 12 15 sievePrimes = true := by decide +kernel
private theorem c14 :
    checkRuns 2309 14 84 2 sievePrimes = true := by decide +kernel
private theorem c15 :
    checkRuns 2393 15 84 2 sievePrimes = true := by decide +kernel
private theorem c16 :
    checkRuns 2477 16 84 1 sievePrimes = true := by decide +kernel
private theorem c17 :
    checkRuns 2561 17 84 1 sievePrimes = true := by decide +kernel
private theorem c18 :
    checkRuns 2645 18 84 1 sievePrimes = true := by decide +kernel
private theorem c19 :
    checkRuns 2729 19 84 1 sievePrimes = true := by decide +kernel
private theorem c20 :
    checkRuns 2813 20 84 1 sievePrimes = true := by decide +kernel
private theorem c21 :
    checkRuns 2897 21 84 1 sievePrimes = true := by decide +kernel
private theorem c22 :
    checkRuns 71633 22 924 3 sievePrimes = true := by decide +kernel
private theorem c23 :
    checkRuns 479581 23 924 23 sievePrimes = true := by decide +kernel
private theorem c24 :
    checkRuns 664445 24 924 31 sievePrimes = true := by decide +kernel
private theorem c25 :
    checkRuns 685697 25 924 30 sievePrimes = true := by decide +kernel
private theorem c26 :
    checkRuns 1141625 26 924 49 sievePrimes = true := by decide +kernel
private theorem c27 :
    checkRuns 1184129 27 924 49 sievePrimes = true := by decide +kernel
private theorem c28 :
    checkRuns 4281133 28 924 171 sievePrimes = true := by decide +kernel
private theorem c29 :
    checkRuns 4344889 29 924 167 sievePrimes = true := by decide +kernel
private theorem c30 :
    checkRuns 4408645 30 924 164 sievePrimes = true := by decide +kernel

end A398603Lower

open A398603Lower in
theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R2.H1 := by
  intro n hn hN
  intro m d hd hlen hrep
  interval_cases n
  · exact excludeBefore (n := 13) (b := 2225) (stride := 12) (steps := 15)
      (by decide) (by decide) rfl (by decide) (c13) hd hlen hrep
  · exact excludeBefore (n := 14) (b := 2309) (stride := 84) (steps := 2)
      (by decide) (by decide) rfl (by decide) (c14) hd hlen hrep
  · exact excludeBefore (n := 15) (b := 2393) (stride := 84) (steps := 2)
      (by decide) (by decide) rfl (by decide) (c15) hd hlen hrep
  · exact excludeBefore (n := 16) (b := 2477) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c16) hd hlen hrep
  · exact excludeBefore (n := 17) (b := 2561) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c17) hd hlen hrep
  · exact excludeBefore (n := 18) (b := 2645) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c18) hd hlen hrep
  · exact excludeBefore (n := 19) (b := 2729) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c19) hd hlen hrep
  · exact excludeBefore (n := 20) (b := 2813) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c20) hd hlen hrep
  · exact excludeBefore (n := 21) (b := 2897) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c21) hd hlen hrep
  · exact excludeBefore (n := 22) (b := 71633) (stride := 924) (steps := 3)
      (by decide) (by decide) rfl (by decide) (c22) hd hlen hrep
  · exact excludeBefore (n := 23) (b := 479581) (stride := 924) (steps := 23)
      (by decide) (by decide) rfl (by decide) (c23) hd hlen hrep
  · exact excludeBefore (n := 24) (b := 664445) (stride := 924) (steps := 31)
      (by decide) (by decide) rfl (by decide) (c24) hd hlen hrep
  · exact excludeBefore (n := 25) (b := 685697) (stride := 924) (steps := 30)
      (by decide) (by decide) rfl (by decide) (c25) hd hlen hrep
  · exact excludeBefore (n := 26) (b := 1141625) (stride := 924) (steps := 49)
      (by decide) (by decide) rfl (by decide) (c26) hd hlen hrep
  · exact excludeBefore (n := 27) (b := 1184129) (stride := 924) (steps := 49)
      (by decide) (by decide) rfl (by decide) (c27) hd hlen hrep
  · exact excludeBefore (n := 28) (b := 4281133) (stride := 924) (steps := 171)
      (by decide) (by decide) rfl (by decide) (c28) hd hlen hrep
  · exact excludeBefore (n := 29) (b := 4344889) (stride := 924) (steps := 167)
      (by decide) (by decide) rfl (by decide) (c29) hd hlen hrep
  · exact excludeBefore (n := 30) (b := 4408645) (stride := 924) (steps := 164)
      (by decide) (by decide) rfl (by decide) (c30) hd hlen hrep

end
end
