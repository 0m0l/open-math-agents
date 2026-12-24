import OMAReductions.R_oeis_a350860_R1_H2_R1

-- Reduction oeis-a350860.R1.H2.R1.H2.R1 of step oeis-a350860.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a350860_R1_H2_R1_H2_R1

-- Each set bit of an iterated OR of shifted masks comes from one of the masks.
private lemma bits (X f : ℕ → ℕ) (P : ℕ → Prop)
    (h : ∀ i m, (X i).testBit m = true → P (m + f i)) (n k : ℕ)
    (hk : (Nat.rec (motive := fun _ => ℕ) 0
      (fun i v => Nat.lor v (Nat.shiftLeft (X i) (f i))) n : ℕ).testBit k = true) : P k := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    change (_ ||| X n <<< f n).testBit k = true at hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · exact ih hk
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hk
      have := h n (k - f n) hk.2
      rwa [Nat.sub_add_cancel hk.1] at this


-- Bit tables for the lane 16*k+r. B marks the squares y^2, R marks y^2+z^2 with z = 64*u+8*i+j,
-- Q joins two residue patterns, D adds x^4, V adds w^4 and e marks the exceptions.
-- C takes a constant mask directly, so the kernel computes that mask only once.
private lemma cover_lane (p q a a' b b' c c' d d' s U Y X X' W W' e r M : ℕ)
    (hh : (p < 2 ∧ q < 2 ∧ a*a%16 + b*b%16 + p + q = r) ∧
      (a'*a'%16 = a*a%16 ∧ b'*b'%16 = b*b%16 ∧ c'*c'%16 = c*c%16 ∧ d'*d'%16 = d*d%16) ∧
      c*c%16 + d*d%16 = a*a%16 + b*b%16 + 16*s)
    (he : ∀ k, e.testBit k = true → ∃ w x y z : ℕ, 81*(16*k+r) = 81*w^4+x^4+y^2+z^2)
    (hc :
      let S := fun (n : ℕ) (X f : ℕ → ℕ) => (Nat.rec (motive := fun _ => ℕ) 0
        (fun i v => Nat.lor v (Nat.shiftLeft (X i) (f i))) n : ℕ)
      let C := fun (n A : ℕ) (f : ℕ → ℕ) => (Nat.rec (motive := fun _ => ℕ) 0
        (fun i v => Nat.lor v (Nat.shiftLeft A (f i))) n : ℕ)
      let B := fun j j' : ℕ =>
        Nat.lor (C Y 1 (fun i => (8*i+j)*(8*i+j)/16)) (C Y 1 (fun i => (8*i+j')*(8*i+j')/16))
      let R := fun A j j' : ℕ => S U (fun u =>
        Nat.lor (C 8 A (fun i => (8*i+j)*(8*u) + (8*i+j)*(8*i+j)/16))
          (C 8 A (fun i => (8*i+j')*(8*u) + (8*i+j')*(8*i+j')/16)))
        (fun u => 256*(u*u))
      let Q := Nat.lor (R (B a a') b b') (Nat.shiftLeft (R (B c c') d d') s)
      let D := fun x : ℕ => C x Q (fun i => Nat.pow (2*i+q) 4/16)
      let F := fun i : ℕ => Nat.pow (2*i+p) 4/16
      let V := Nat.lor (C W (D X) F)
        (Nat.shiftLeft (C W' (D X') (fun i => F (i+W) - F W)) (F W))
      Nat.lor V e % 2^M = 2^M-1)
    {k : ℕ} (hk : k < M) :
    ∃ w x y z : ℕ, 81*(16*k+r) = 81*w^4+x^4+y^2+z^2 := by
  obtain ⟨⟨hp,hq,hr⟩,⟨ha,hb,hc',hd'⟩,hs⟩ := hh
  have sq (i j : ℕ) : (8*i+j)*(8*i+j) = 16*((8*i+j)*(8*i+j)/16) + j*j%16 := by
    have h : (8*i+j)*(8*i+j)%16 = j*j%16 := by
      rw [show (8*i+j)*(8*i+j) = 16*(4*i*i+i*j) + j*j by ring, Nat.mul_add_mod]
    omega
  have fourth (i p : ℕ) (hp : p < 2) : (2*i+p)^4 = 16*(Nat.pow (2*i+p) 4/16) + p := by
    have h : (2*i+p)^4%16 = p := by
      have h16 : (2*i+p)%16%2 = p := by omega
      have hl := Nat.mod_lt (2*i+p) (by decide : 0 < 16)
      rw [Nat.pow_mod]
      generalize (2*i+p)%16 = t at h16 hl
      interval_cases t <;> omega
    change (2*i+p)^4 = 16*((2*i+p)^4/16) + p
    omega
  have one (m : ℕ) (h : (1:ℕ).testBit m = true) : m = 0 := by
    change (2^0:ℕ).testBit m = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h.symm
  extract_lets S C B R Q D F V at hc
  have hS (X f : ℕ → ℕ) (P : ℕ → Prop) (h : ∀ i m, (X i).testBit m = true → P (m + f i))
      (n k : ℕ) (hk : (S n X f).testBit k = true) : P k := bits X f P h n k hk
  have hC (A : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (h : ∀ i m, A.testBit m = true → P (m + f i))
      (n k : ℕ) (hk : (C n A f).testBit k = true) : P k := bits (fun _ => A) f P h n k hk
  clear_value S C
  have hB (j j' : ℕ) (hj : j'*j'%16 = j*j%16) (k : ℕ) (h : (B j j').testBit k = true) :
      ∃ y : ℕ, 16*k + j*j%16 = y^2 := by
    have aux (l t : ℕ) (hl : l*l%16 = j*j%16)
        (ht : (C Y 1 (fun i => (8*i+l)*(8*i+l)/16)).testBit t = true) :
        ∃ y : ℕ, 16*t + j*j%16 = y^2 := by
      refine hC _ _ (fun t => ∃ y : ℕ, 16*t + j*j%16 = y^2) (fun i v hv => ⟨8*i+l, ?_⟩) Y t ht
      have h1 := sq i l
      rw [one v hv, pow_two]
      omega
    change (_ ||| _ : ℕ).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact aux j k rfl h
    · exact aux j' k hj h
  have hR (A t j j' : ℕ) (hA : ∀ k, A.testBit k = true → ∃ y : ℕ, 16*k + t = y^2)
      (hj : j'*j'%16 = j*j%16) (k : ℕ) (h : (R A j j').testBit k = true) :
      ∃ y z : ℕ, 16*k + (t + j*j%16) = y^2 + z^2 := by
    refine hS _ _ (fun k => ∃ y z : ℕ, 16*k + (t + j*j%16) = y^2 + z^2) (fun u m hm => ?_) U k h
    have aux (l v : ℕ) (hl : l*l%16 = j*j%16)
        (ht : (C 8 A (fun i => (8*i+l)*(8*u) + (8*i+l)*(8*i+l)/16)).testBit v = true) :
        ∃ y z : ℕ, 16*(v + 256*(u*u)) + (t + j*j%16) = y^2 + z^2 := by
      refine hC _ _ (fun v => ∃ y z : ℕ, 16*(v + 256*(u*u)) + (t + j*j%16) = y^2 + z^2)
        (fun i m hm => ?_) 8 v ht
      obtain ⟨y,hy⟩ := hA m hm
      refine ⟨y,64*u+(8*i+l), ?_⟩
      have h1 := sq i l
      rw [← hy, show (64*u+(8*i+l))^2 = 4096*(u*u) + 128*((8*i+l)*u) + (8*i+l)*(8*i+l) by ring,
        show (8*i+l)*(8*u) = 8*((8*i+l)*u) by ring]
      omega
    change (_ ||| _ : ℕ).testBit m = true at hm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · exact aux j m rfl hm
    · exact aux j' m hj hm
  have hQ (k : ℕ) (h : Q.testBit k = true) :
      ∃ y z : ℕ, 16*k + (a*a%16 + b*b%16) = y^2 + z^2 := by
    change (_ ||| (_ <<< s) : ℕ).testBit k = true at h
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hk, h⟩
    · exact hR _ _ b b' (hB a a' ha) hb k h
    · obtain ⟨y,z,h1⟩ := hR _ _ d d' (hB c c' hc') hd' (k-s) h
      exact ⟨y,z,by omega⟩
  have hD (x k : ℕ) (h : (D x).testBit k = true) :
      ∃ x y z : ℕ, 16*k + (a*a%16 + b*b%16 + q) = x^4 + y^2 + z^2 := by
    refine hC _ _ (fun k => ∃ x y z : ℕ, 16*k + (a*a%16 + b*b%16 + q) = x^4 + y^2 + z^2)
      (fun i m hm => ?_) x k h
    obtain ⟨y,z,hz⟩ := hQ m hm
    refine ⟨2*i+q,y,z,?_⟩
    have h1 := fourth i q hq
    omega
  have hF (x i m : ℕ) (hm : (D x).testBit m = true) :
      ∃ w x y z : ℕ, 16*(m + F i) + r = w^4 + x^4 + y^2 + z^2 := by
    obtain ⟨x,y,z,hz⟩ := hD x m hm
    refine ⟨2*i+p,x,y,z,?_⟩
    have h1 : (2*i+p)^4 = 16*F i + p := fourth i p hp
    omega
  have hV (k : ℕ) (h : V.testBit k = true) :
      ∃ w x y z : ℕ, 16*k + r = w^4 + x^4 + y^2 + z^2 := by
    change (_ ||| (_ <<< F W) : ℕ).testBit k = true at h
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hk, h⟩
    · exact hC _ _ (fun k => ∃ w x y z : ℕ, 16*k + r = w^4 + x^4 + y^2 + z^2) (hF X) W k h
    · have h1 := hC _ _ (fun k => ∃ w x y z : ℕ, 16*(k + F W) + r = w^4 + x^4 + y^2 + z^2)
        (fun i m hm => ?_) W' (k - F W) h
      · rwa [Nat.sub_add_cancel hk] at h1
      · have h2 : F W ≤ F (i+W) := Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
        rw [Nat.add_assoc, Nat.sub_add_cancel h2]
        exact hF X' (i+W) m hm
  have ht := congrArg (fun v : ℕ => v.testBit k) hc
  change ((V ||| e) % 2^M).testBit k = (2^M-1:ℕ).testBit k at ht
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hk, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · obtain ⟨w,x,y,z,h⟩ := hV k ht
    exact ⟨w,3*x,9*y,9*z,by rw [h]; ring⟩
  · exact he k ht
private lemma bounded (n : ℕ) (hn : n < 268435456) (hr : n%16 ≠ 0) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
  have hk : n / 16 < 16777216 := by omega
  have hl := Nat.mod_lt n (by decide : 0 < 16)
  rw [← Nat.div_add_mod n 16]
  generalize n%16 = r at hr hl
  interval_cases r
  · exact False.elim (hr rfl)
  · refine cover_lane 0 0 0 4 1 7 1 7 0 4 0 72 128 28 47 51 13 0 1 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 0 0 1 7 1 7 3 5 3 5 1 64 128 22 50 48 16 0 2 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 0 1 7 1 7 3 5 3 5 1 60 144 26 47 49 15 0 3 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 0 0 0 4 2 6 2 6 0 4 0 60 144 22 50 49 15 0 4 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 0 0 4 2 6 2 6 0 4 0 64 128 26 48 49 15 0 5 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 1 0 4 2 6 2 6 0 4 0 60 128 28 51 49 15 0 6 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 1 1 7 2 6 2 6 1 7 0 68 128 22 47 48 16
      (2^1 ||| 2^4 ||| 2^32 ||| 2^37) 7 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl
    · exact ⟨1,1,10,41,by decide⟩
    · exact ⟨1,1,38,65,by decide⟩
    · exact ⟨1,1,74,191,by decide⟩
    · exact ⟨1,1,94,199,by decide⟩
  · refine cover_lane 0 0 2 6 2 6 2 6 2 6 0 96 160 22 50 51 13 (2^11 ||| 2^251) 8 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact ⟨0,2,2,122,by decide⟩
    · exact ⟨0,10,10,562,by decide⟩
  · refine cover_lane 0 0 0 4 3 5 3 5 0 4 0 64 128 18 51 46 18 0 9 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 0 0 1 7 3 5 3 5 1 7 0 60 128 20 50 45 19 0 10 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 0 1 7 3 5 3 5 1 7 0 64 144 22 45 48 16 0 11 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 1 1 7 3 5 3 5 1 7 0 64 128 22 49 48 16 (2^2) 12 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst h
    exact ⟨1,1,1,59,by decide⟩
  · refine cover_lane 0 0 2 6 3 5 3 5 2 6 0 64 128 26 51 49 15 0 13 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 0 1 2 6 3 5 3 5 2 6 0 68 128 24 46 50 14 0 14 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp at h
  · refine cover_lane 1 1 2 6 3 5 3 5 2 6 0 72 144 22 43 50 14 (2^4) 15 16777216
      (by decide) (fun k h => ?_) (by decide +kernel) hk
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst h
    exact ⟨1,1,29,74,by decide⟩

open Finset

private lemma fourth_root {b x p : ℕ} (pp : p.Prime) (pm : p % 4 = 3)
    (hx : x < p) (e : x^4 ≡ b [MOD p]) :
    let z := (b : ZMod p)
    let a := z^((p/4+1)^2)
    a^4 = z ∧ x ∈ ({a.val, (-a).val} : Finset ℕ) := by
  let _ : Fact p.Prime := ⟨pp⟩
  intro z a
  have h : z = (x:ZMod p)^4 := by
    rw [← Nat.cast_pow]
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr e).symm
  have f (u : ZMod p) : (u^4)^(p/4+1) = u^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]
  have h2 : a^2 = (x:ZMod p)^2 := by
    change (z^((p/4+1)^2))^2 = _
    rw [h, pow_two (p/4+1),pow_mul, f, ← pow_mul, mul_comm,
      pow_mul, ← pow_mul (x:ZMod p) 2 2, show 2*2 = 4 by decide, f]
  have hv : (x:ZMod p).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  constructor
  · rw [show 4=2*2 by decide, pow_mul,h2,← pow_mul,h]
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hh|hh
    · left; rw [hh,hv]
    · right; rw [hh,neg_neg,hv]

private lemma first_prime (a : ℕ) (h : ¬ ∃ x y : ℕ, a = x^2 + y^2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ a ∧ Odd (padicValNat p a) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, h4, Nat.dvd_of_mem_primeFactors hp,
    Nat.not_even_iff_odd.mp ho⟩

private lemma bad_pair (a : ℕ) (ha : a%4 = 1) (h : ¬ ∃ x y : ℕ, a=x^2+y^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p%4 = 3 ∧ q%4 = 3 ∧ p*q ∣ a ∧
      Odd (padicValNat p a) ∧ Odd (padicValNat q a) := by
  obtain ⟨p,hp,hp4,hpa,hpo⟩ := first_prime a h
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p a
  have hn : a ≠ 0 := by omega
  obtain ⟨b,hb⟩ := (pow_padicValNat_dvd (n := a) (p := p) : p^e ∣ a)
  have hp0 : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hb0 : b ≠ 0 := by intro he; rw [he, mul_zero] at hb; contradiction
  have hbc : ¬ p ∣ b := by
    have hu : padicValNat p (p^e * b) = e := congrArg (padicValNat p) hb.symm
    rw [padicValNat.mul hp0 hb0, padicValNat.pow, padicValNat.self hp.one_lt, mul_one] at hu
    have he : padicValNat p b = 0 := by omega
    exact (padicValNat.eq_zero_iff.mp he).resolve_left hp.ne_one |>.resolve_left hb0
  have hb4 : b%4 = 3 := by
    have he : p^e%4 = 3 := by
      obtain ⟨t, ht⟩ : Odd e := hpo
      rw [ht, pow_succ, pow_mul]
      have hs : p^2 ≡ 1 [MOD 4] := by rw [Nat.ModEq, Nat.pow_mod, hp4]
      exact ((hs.pow t).mul (show p ≡ 3 [MOD 4] from hp4)).trans
        (by simp only [one_pow, one_mul]; exact Nat.ModEq.refl _)
    rw [hb, Nat.mul_mod, he] at ha
    omega
  have hbne : ¬ ∃ x y : ℕ, b = x^2 + y^2 := by
    rintro ⟨x,y,hxy⟩
    have hs (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : z%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases z%4 <;> decide
    rw [hxy, Nat.add_mod] at hb4
    have := hs x
    have := hs y
    omega
  obtain ⟨q,hq,hq4,hqb,hqo⟩ := first_prime b hbne
  have hneq : p ≠ q := by rintro rfl; contradiction
  have hqa : q ∣ a := by rw [hb]; exact dvd_mul_of_dvd_right hqb _
  have ho : Odd (padicValNat q a) := by
    have : Fact q.Prime := ⟨hq⟩
    have hqp : ¬ q ∣ p := (Nat.coprime_primes hq hp).mpr (Ne.symm hneq) |>
      hq.coprime_iff_not_dvd.mp
    rw [hb, padicValNat.mul hp0 hb0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hqp, mul_zero, zero_add]
    exact hqo
  have hdiv := ((Nat.coprime_primes hp hq).mpr hneq).mul_dvd_of_dvd_of_dvd hpa hqa
  rcases lt_or_gt_of_ne hneq with lt | gt
  · exact ⟨p,q,hp,hq,lt,hp4,hq4,hdiv,hpo,ho⟩
  · exact ⟨q,p,hq,hp,gt,hq4,hp4,by rw [mul_comm]; exact hdiv,ho,hpo⟩

private lemma small_obstruction (r : ℕ)
    (res : r%4=1 ∨ r%8=2 ∨ r%16=4 ∨ r%32=8)
    (h : ¬ ∃ a b : ℕ, r=a^2+b^2) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ r ∧ p*p < r := by
  obtain ⟨d,u,hd,hu,hr⟩ : ∃ d u : ℕ, (∃ a b : ℕ, d=a^2+b^2) ∧ u%4=1 ∧ r=d*u := by
    rcases res with h1|h2|h4|h8
    · exact ⟨1,r,⟨1,0,by decide⟩,h1,by omega⟩
    · exact ⟨2,r/2,⟨1,1,by decide⟩,by omega,by omega⟩
    · exact ⟨4,r/4,⟨2,0,by decide⟩,by omega,by omega⟩
    · exact ⟨8,r/8,⟨2,2,by decide⟩,by omega,by omega⟩
  obtain ⟨a,b,hd⟩ := hd
  have notu : ¬ ∃ x y : ℕ, u=x^2+y^2 := by
    rintro ⟨x,y,hxy⟩
    exact h (hr ▸ Nat.sq_add_sq_mul hd hxy)
  obtain ⟨p,q,hp,_,hlt,hpm,_,pq,_⟩ := bad_pair u hu notu
  have dvr : p*q ∣ r := dvd_trans pq (by rw [hr]; exact dvd_mul_left u d)
  exact ⟨p,hp,hpm,dvd_trans (dvd_mul_right p q) dvr,
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
      (Nat.le_of_dvd (by omega) dvr)⟩

private lemma sifted_cover (S : Finset (ℕ × ℕ)) (M H : Finset ℕ)
    (A B : ℕ → Finset (ℕ × ℕ))
    (small : 5 * (∑ p ∈ M, (A p).card) ≤ 2 * S.card)
    (large : 5 * (∑ p ∈ H, (B p).card) < 3 * S.card) :
    ∃ a ∈ S, (∀ p ∈ M, a ∉ A p) ∧ (∀ p ∈ H, a ∉ B p) := by
  by_contra bad
  have sub : S ⊆ M.biUnion A ∪ H.biUnion B := by
    intro a ha
    by_contra h
    rw [Finset.mem_union, not_or] at h
    exact bad ⟨a,ha,fun p hp hpa => h.1 (Finset.mem_biUnion.mpr ⟨p,hp,hpa⟩),
      fun p hp hpa => h.2 (Finset.mem_biUnion.mpr ⟨p,hp,hpa⟩)⟩
  have hc : S.card ≤ (∑ p ∈ M, (A p).card) + ∑ p ∈ H, (B p).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  omega

def H1 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n → (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let M := (Icc 1 K).filter fun p => p.Prime ∧ p%4=3 ∧ K^2 < p^3
    let A := fun p : ℕ => S.filter fun a => p ∣ R a
    5 * (∑ p ∈ M, (A p).card) ≤ 2 * S.card

def H2 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n → (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let H := (Ioc K N.sqrt).filter fun p => p.Prime ∧ p%4=3
    let B := fun p : ℕ => S ∩ (Icc 0 (K/3)).biUnion fun w =>
      let b : ZMod p := ((N - 81*w^4 : ℕ) : ZMod p)
      let v := b^((p/4+1)^2)
      if v^4 = b then ({(w,v.val),(w,(-v).val)} : Finset (ℕ × ℕ)) else ∅
    5 * (∑ p ∈ H, (B p).card) < 3 * S.card

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a350860_R1_H2_R1.H2 := by
  intro h1 h2
  have primitive_large
      {n : ℕ} (hn : 268435456 ≤ n) (hf : ∀ p : ℕ, p.Prime → ¬p^4 ∣ n) :
      ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let M := (Icc 1 K).filter fun p => p.Prime ∧ p%4=3 ∧ K^2 < p^3
    let A := fun p : ℕ => S.filter fun a => p ∣ R a
    let H := (Ioc K N.sqrt).filter fun p => p.Prime ∧ p%4=3
    let B := fun p : ℕ => S ∩ (Icc 0 (K/3)).biUnion fun w =>
      let b : ZMod p := ((N - 81*w^4 : ℕ) : ZMod p)
      let v := b^((p/4+1)^2)
      if v^4 = b then ({(w,v.val),(w,(-v).val)} : Finset (ℕ × ℕ)) else ∅
    obtain ⟨⟨w,x⟩,mem,med,high⟩ :=
      sifted_cover S M H A B (h1 n hn hf) (h2 n hn hf)
    obtain ⟨inbox,_,lt,res,pre⟩ := mem_filter.mp mem
    obtain ⟨hw,hx⟩ := mem_product.mp inbox
    change 81*w^4+x^4 < N at lt
    by_cases h : ∃ y z : ℕ, R (w,x) = y^2+z^2
    · obtain ⟨y,z,h⟩ := h
      change N - 81*w^4 - x^4 = y^2+z^2 at h
      exact ⟨w,x,y,z,by change N = _; omega⟩
    obtain ⟨p,hp,hp4,hpr,hsq⟩ := small_obstruction _ res h
    have pos : 0 < R (w,x) := lt_of_le_of_lt (Nat.zero_le _) hsq
    have cut : K^2 < p^3 := pre p (Nat.mem_primeFactors.mpr ⟨hp,hpr,pos.ne'⟩) hp4
    exfalso
    rcases le_or_gt p K with hpk|hpk
    · apply med p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpk⟩,hp,hp4,cut⟩)
      exact mem_filter.mpr ⟨mem,hpr⟩
    · have pp : p ≤ N.sqrt := Nat.le_sqrt.mpr (hsq.le.trans
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
      apply high p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpk,pp⟩,hp,hp4⟩)
      refine mem_inter.mpr ⟨mem, mem_biUnion.mpr ⟨w,hw,?_⟩⟩
      have eq : x^4 ≡ N - 81*w^4 [MOD p] :=
        (Nat.modEq_iff_dvd' (by omega : x^4 ≤ N - 81*w^4)).mpr hpr
      obtain ⟨ht,he⟩ := fourth_root hp hp4 ((mem_Icc.mp hx).2.trans_lt hpk) eq
      rw [if_pos ht]
      simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and] at he ⊢
      exact he
  have all (n : ℕ) : ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · exact ⟨0,0,0,0,by rw [hn]; decide⟩
      by_cases pure : ∀ p : ℕ, p.Prime → ¬p^4 ∣ n
      · rcases lt_or_ge n 268435456 with small|large
        · exact bounded n small (fun h => pure 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr h))
        · exact primitive_large large pure
      push Not at pure
      obtain ⟨p,hp,m,h⟩ := pure
      have hm : 0 < m := by
        by_contra! he
        have : m=0 := by omega
        rw [this,mul_zero] at h
        contradiction
      obtain ⟨w,x,y,z,eq⟩ := ih m (h ▸ lt_mul_of_one_lt_left hm
        (Nat.one_lt_pow (by decide) hp.one_lt))
      refine ⟨p*w,p*x,p^2*y,p^2*z,?_⟩
      rw [h,show 81*(p^4*m) = p^4*(81*m) by ring,eq]
      ring
  exact fun n _ => all n

end OMA.R_oeis_a350860_R1_H2_R1_H2_R1
