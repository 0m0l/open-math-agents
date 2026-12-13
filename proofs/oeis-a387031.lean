import OMAStatements.S_oeis_a387031
import Mathlib

namespace A387031
open OMA.S_oeis_a387031

/-- Positive primitive solutions of x^2+x*y+y^2 = k^2. -/
def Sol (k : ℕ) (s : ℕ × ℕ) : Prop :=
  0 < s.1 ∧ 0 < s.2 ∧ s.1^2+s.1*s.2+s.2^2 = k^2 ∧ Nat.gcd (Nat.gcd s.1 s.2) k = 1

theorem good_sol {k : ℕ} {s : ℕ × ℕ} (h : Good k s) : Sol k s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, lt_of_lt_of_le h1 h2, h3, h4⟩

theorem sol_kne {k : ℕ} {s : ℕ × ℕ} (h : Sol k s) : k ≠ 0 := by
  rintro rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [zero_pow two_ne_zero] at h3
  linarith [pow_pos h1 2, Nat.zero_le (s.1*s.2), Nat.zero_le (s.2^2)]

/-! Part W: geometry of closed walks -/

theorem normSq_rot (v : Vec) : normSq (rot v) = normSq v := by
  simp only [normSq, rot]; ring

theorem normSq_flip (v : Vec) : normSq (OMA.S_oeis_a387031.flip v) = normSq v := by
  simp only [normSq, OMA.S_oeis_a387031.flip]; ring

theorem normSq_iter (n : ℕ) (v : Vec) : normSq (rot^[n] v) = normSq v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', normSq_rot, ih]

theorem normSq_oriented {u v : Vec} (h : Oriented u v) : normSq v = normSq u := by
  obtain ⟨i, h | h⟩ := h
  · rw [h, normSq_iter]
  · rw [h, normSq_iter, normSq_flip]

theorem step_norm {k : ℕ} {v : Vec} (h : Step k v) : normSq v = (k:ℤ)^2 ∧ 0 < k := by
  obtain ⟨s, hg, ho⟩ := h
  have hk := sol_kne (good_sol hg)
  obtain ⟨h1, h2, h3, h4⟩ := hg
  constructor
  · rw [normSq_oriented ho]
    simp only [normSq, castVec]
    exact_mod_cast h3
  · exact Nat.pos_of_ne_zero hk

theorem congr_of_iter (u : Vec) (n : ℕ) (hn : n < 6) : Congruent u (rot^[n] u) :=
  ⟨u, ⟨⟨0, by norm_num⟩, Or.inl rfl⟩, ⟨⟨n, hn⟩, Or.inl rfl⟩⟩

theorem rot2_eq (a : Vec) : rot^[2] a = (-(a.1+a.2), -a.2+(a.1+a.2)) := rfl

theorem rot3_eq (a : Vec) :
    rot^[3] a = (-(-a.2+(a.1+a.2)), -(a.1+a.2)+(-a.2+(a.1+a.2))) := rfl

theorem rot4_eq (a : Vec) :
    rot^[4] a = (-(-(a.1+a.2)+(-a.2+(a.1+a.2))),
      -(-a.2+(a.1+a.2))+(-(a.1+a.2)+(-a.2+(a.1+a.2)))) := rfl

theorem congr_rot2 (a b : Vec) (h1 : b.1 = -a.1-a.2) (h2 : b.2 = a.1) : Congruent a b := by
  have hb : b = rot^[2] a := by
    rw [rot2_eq]
    exact Prod.ext (show b.1 = -(a.1+a.2) by rw [h1]; ring)
      (show b.2 = -a.2+(a.1+a.2) by rw [h2]; ring)
  rw [hb]; exact congr_of_iter a 2 (by norm_num)

theorem congr_rot4 (a b : Vec) (h1 : b.1 = a.2) (h2 : b.2 = -a.1-a.2) : Congruent a b := by
  have hb : b = rot^[4] a := by
    rw [rot4_eq]
    exact Prod.ext (show b.1 = -(-(a.1+a.2)+(-a.2+(a.1+a.2))) by rw [h1]; ring)
      (show b.2 = -(-a.2+(a.1+a.2))+(-(a.1+a.2)+(-a.2+(a.1+a.2))) by rw [h2]; ring)
  rw [hb]; exact congr_of_iter a 4 (by norm_num)

theorem congr_neg (a b : Vec) (h1 : a.1 + b.1 = 0) (h2 : a.2 + b.2 = 0) : Congruent a b := by
  have hb : b = rot^[3] a := by
    rw [rot3_eq]
    exact Prod.ext (show b.1 = -(-a.2+(a.1+a.2)) by linarith)
      (show b.2 = -(a.1+a.2)+(-a.2+(a.1+a.2)) by linarith)
  rw [hb]; exact congr_of_iter a 3 (by norm_num)

theorem nsq_zero {a b : ℤ} (h : a^2 + a*b + b^2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b^2 = 0 := by nlinarith [sq_nonneg (2*a+b), sq_nonneg b]
  have ha : a^2 = 0 := by nlinarith [sq_nonneg (a+2*b), sq_nonneg a]
  exact ⟨by simpa using ha, by simpa using hb⟩

theorem three_lemma (a b c d N : ℤ) (hP : a^2+a*b+b^2 = N) (hQ : c^2+c*d+d^2 = N)
    (hW : (a+c)^2+(a+c)*(b+d)+(b+d)^2 = N) :
    (c = -a-b ∧ d = a) ∨ (c = b ∧ d = -a-b) := by
  have hR : 2*a*c + a*d + b*c + 2*b*d = -N := by linear_combination hW - hP - hQ
  have key : ((c+a+b)^2 + (c+a+b)*(d-a) + (d-a)^2)
      * ((c-b)^2 + (c-b)*(d+a+b) + (d+a+b)^2) = 0 := by
    linear_combination
      ((a^2+a*b+b^2) + N - (c^2+c*d+d^2) + (2*a*c + a*d + b*c + 2*b*d)) * hP
      + ((c^2+c*d+d^2) + (2*a*c + a*d + b*c + 2*b*d)) * hQ
      + ((2*a*c + a*d + b*c + 2*b*d) + N) * hR
  rcases mul_eq_zero.mp key with h | h
  · obtain ⟨h1, h2⟩ := nsq_zero h
    left; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := nsq_zero h
    right; constructor <;> linarith

theorem gram_lemma (p1 p2 q1 q2 r1 r2 : ℤ)
    (hpq : 2*p1*q1 + p1*q2 + p2*q1 + 2*p2*q2 = 0)
    (hpr : 2*p1*r1 + p1*r2 + p2*r1 + 2*p2*r2 = 0)
    (hqr : 2*q1*r1 + q1*r2 + q2*r1 + 2*q2*r2 = 0) :
    (p1 = 0 ∧ p2 = 0) ∨ (q1 = 0 ∧ q2 = 0) ∨ (r1 = 0 ∧ r2 = 0) := by
  have key : (p1^2+p1*p2+p2^2) * ((q1^2+q1*q2+q2^2) * (r1^2+r1*r2+r2^2)) = 0 := by
    have h4 : 4 * ((p1^2+p1*p2+p2^2) * ((q1^2+q1*q2+q2^2) * (r1^2+r1*r2+r2^2))) = 0 := by
      linear_combination
        ((p1^2+p1*p2+p2^2) * (2*q1*r1 + q1*r2 + q2*r1 + 2*q2*r2)) * hqr
        + ((q1^2+q1*q2+q2^2) * (2*p1*r1 + p1*r2 + p2*r1 + 2*p2*r2)) * hpr
        + ((r1^2+r1*r2+r2^2) * (2*p1*q1 + p1*q2 + p2*q1 + 2*p2*q2)
            - (2*q1*r1 + q1*r2 + q2*r1 + 2*q2*r2) * (2*p1*r1 + p1*r2 + p2*r1 + 2*p2*r2)) * hpq
    linarith
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (nsq_zero h)
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (nsq_zero h))
    · exact Or.inr (Or.inr (nsq_zero h))

theorem four_lemma (a1 a2 b1 b2 c1 c2 N : ℤ)
    (ha : a1^2+a1*a2+a2^2 = N) (hb : b1^2+b1*b2+b2^2 = N) (hc : c1^2+c1*c2+c2^2 = N)
    (hd : (a1+b1+c1)^2+(a1+b1+c1)*(a2+b2+c2)+(a2+b2+c2)^2 = N) :
    (a1+b1 = 0 ∧ a2+b2 = 0) ∨ (a1+c1 = 0 ∧ a2+c2 = 0) ∨ (b1+c1 = 0 ∧ b2+c2 = 0) := by
  apply gram_lemma
  · linear_combination hd - ha - hb - hc + 2*ha
  · linear_combination hd - ha - hb - hc + 2*hb
  · linear_combination hd - ha - hb - hc + 2*hc

theorem walk_len {k : ℕ} (w : List Vec) (hne : w ≠ []) (hs : ∀ v ∈ w, Step k v)
    (hp : w.Pairwise (fun u v => ¬Congruent u v)) (h0 : w.sum = 0) : 5 ≤ w.length := by
  match w, hne, hs, hp, h0 with
  | [], hne, _, _, _ => exact absurd rfl hne
  | [a], _, hs, _, h0 =>
    exfalso
    obtain ⟨hn, hk⟩ := step_norm (hs a (by simp))
    simp only [List.sum_cons, List.sum_nil, add_zero] at h0
    rw [h0] at hn
    have h1 : (k:ℤ)^2 = 0 := by rw [← hn]; simp [normSq]
    have hk' : (0:ℤ) < k := by exact_mod_cast hk
    linarith [pow_pos hk' 2]
  | [a, b], _, hs, hp, h0 =>
    exfalso
    simp only [List.sum_cons, List.sum_nil, add_zero] at h0
    have e1 : a.1 + b.1 = 0 := by
      have := congrArg Prod.fst h0
      simpa only [Prod.fst_add, Prod.fst_zero] using this
    have e2 : a.2 + b.2 = 0 := by
      have := congrArg Prod.snd h0
      simpa only [Prod.snd_add, Prod.snd_zero] using this
    exact (List.pairwise_cons.mp hp).1 b (by simp) (congr_neg a b e1 e2)
  | [a, b, c], _, hs, hp, h0 =>
    exfalso
    simp only [List.sum_cons, List.sum_nil, add_zero] at h0
    have e1 : c.1 = -(a.1 + b.1) := by
      have := congrArg Prod.fst h0
      simp only [Prod.fst_add, Prod.fst_zero] at this
      linarith
    have e2 : c.2 = -(a.2 + b.2) := by
      have := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.snd_zero] at this
      linarith
    have hna : a.1^2+a.1*a.2+a.2^2 = (k:ℤ)^2 := (step_norm (hs a (by simp))).1
    have hnb : b.1^2+b.1*b.2+b.2^2 = (k:ℤ)^2 := (step_norm (hs b (by simp))).1
    have hnc : c.1^2+c.1*c.2+c.2^2 = (k:ℤ)^2 := (step_norm (hs c (by simp))).1
    rw [e1, e2] at hnc
    have hab : ¬Congruent a b := (List.pairwise_cons.mp hp).1 b (by simp)
    rcases three_lemma a.1 a.2 b.1 b.2 _ hna hnb (by linear_combination hnc) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (congr_rot2 a b h1 h2)
    · exact hab (congr_rot4 a b h1 h2)
  | [a, b, c, d], _, hs, hp, h0 =>
    exfalso
    simp only [List.sum_cons, List.sum_nil, add_zero] at h0
    have e1 : d.1 = -(a.1 + b.1 + c.1) := by
      have := congrArg Prod.fst h0
      simp only [Prod.fst_add, Prod.fst_zero] at this
      linarith
    have e2 : d.2 = -(a.2 + b.2 + c.2) := by
      have := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.snd_zero] at this
      linarith
    have hna : a.1^2+a.1*a.2+a.2^2 = (k:ℤ)^2 := (step_norm (hs a (by simp))).1
    have hnb : b.1^2+b.1*b.2+b.2^2 = (k:ℤ)^2 := (step_norm (hs b (by simp))).1
    have hnc : c.1^2+c.1*c.2+c.2^2 = (k:ℤ)^2 := (step_norm (hs c (by simp))).1
    have hnd : d.1^2+d.1*d.2+d.2^2 = (k:ℤ)^2 := (step_norm (hs d (by simp))).1
    rw [e1, e2] at hnd
    obtain ⟨hA, hp1⟩ := List.pairwise_cons.mp hp
    obtain ⟨hB, -⟩ := List.pairwise_cons.mp hp1
    rcases four_lemma a.1 a.2 b.1 b.2 c.1 c.2 _ hna hnb hnc (by linear_combination hnd) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hA b (by simp) (congr_neg a b h1 h2)
    · exact hA c (by simp) (congr_neg a c h1 h2)
    · exact hB c (by simp) (congr_neg b c h1 h2)
  | _ :: _ :: _ :: _ :: _ :: t, _, _, _, _ => simp

/-! Part N: number theory of the solutions -/

theorem sol_not_dvd {k : ℕ} {s : ℕ × ℕ} (h : Sol k s) {p : ℕ} (hp : p.Prime) (hpk : p ∣ k) :
    ¬ p ∣ s.1 ∧ ¬ p ∣ s.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hk2 : p ∣ k^2 := dvd_pow hpk two_ne_zero
  have key : ∀ {x y : ℕ}, p ∣ x → x^2+x*y+y^2 = k^2 → p ∣ y := by
    intro x y hx hxy
    have h5 : p ∣ x^2 + x*y := Dvd.dvd.add (dvd_pow hx two_ne_zero) (Dvd.dvd.mul_right hx y)
    have h6 : p ∣ x^2 + x*y + y^2 := by rw [hxy]; exact hk2
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right h5).mp h6)
  constructor
  · intro hx
    have hy := key hx h3
    have h7 : p ∣ Nat.gcd (Nat.gcd s.1 s.2) k := Nat.dvd_gcd (Nat.dvd_gcd hx hy) hpk
    rw [h4] at h7
    exact hp.one_lt.ne' (Nat.dvd_one.mp h7)
  · intro hy
    have hx := key (x := s.2) (y := s.1) hy (by rw [← h3]; ring)
    have h7 : p ∣ Nat.gcd (Nat.gcd s.1 s.2) k := Nat.dvd_gcd (Nat.dvd_gcd hx hy) hpk
    rw [h4] at h7
    exact hp.one_lt.ne' (Nat.dvd_one.mp h7)

theorem sol_three {k : ℕ} {s : ℕ × ℕ} (h : Sol k s) : ¬ 3 ∣ k := by
  intro h3k
  obtain ⟨hx, hy⟩ := sol_not_dvd h Nat.prime_three h3k
  have e : ((s.1:ℤ))^2 + s.1*s.2 + (s.2:ℤ)^2 = (k:ℤ)^2 := by exact_mod_cast h.2.2.1
  have hk : (3:ℤ) ∣ (k:ℤ) := by exact_mod_cast h3k
  obtain ⟨c, hc⟩ := hk
  rw [hc] at e
  have d1 : (3:ℤ) ∣ ((s.1:ℤ) - s.2)^2 := ⟨3*c^2 - s.1*s.2, by linear_combination e⟩
  obtain ⟨m, hm⟩ := Int.prime_three.dvd_of_dvd_pow d1
  have d3 : (3:ℤ) ∣ (s.1:ℤ) * s.2 := by
    refine ⟨c^2 - m^2, ?_⟩
    have h9 : (3:ℤ) * ((s.1:ℤ) * s.2) = 3 * (3 * (c^2 - m^2)) := by
      linear_combination e - ((s.1:ℤ) - s.2 + 3*m) * hm
    exact mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0) h9
  rcases Int.prime_three.dvd_or_dvd d3 with h5 | h5
  · exact hx (by exact_mod_cast h5)
  · exact hy (by exact_mod_cast h5)

theorem core_lemma {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x y x0 y0 K : ℤ}
    (h : x^2+x*y+y^2 = K^2) (hpK : (p:ℤ) ∣ K) (hpy : ¬ (p:ℤ) ∣ y) (hpy0 : ¬ (p:ℤ) ∣ y0) :
    ¬ ((p:ℤ) ∣ x*y0 - x0*y ∧ (p:ℤ) ∣ x*y0 + x0*y + y*y0) := by
  rintro ⟨hA, hB⟩
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p:ℤ) ∣ y0 * (2*x+y) := by
    have e : y0 * (2*x+y) = (x*y0 - x0*y) + (x*y0 + x0*y + y*y0) := by ring
    rw [e]; exact dvd_add hA hB
  have h2 : (p:ℤ) ∣ 2*x+y := (pp.dvd_or_dvd h1).resolve_left hpy0
  have h3 : (p:ℤ) ∣ 3 * y^2 := by
    have e : 3 * y^2 = 4 * K^2 - (2*x+y)^2 := by linear_combination 4 * h
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (dvd_pow hpK two_ne_zero) 4) (dvd_pow h2 two_ne_zero)
  rcases pp.dvd_or_dvd h3 with h4 | h4
  · have h5 : p ∣ 3 := by exact_mod_cast h4
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h5)
  · exact hpy (pp.dvd_of_dvd_pow h4)

theorem split_lemma {p m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x y x0 y0 K : ℤ}
    (h : x^2+x*y+y^2 = K^2) (h0 : x0^2+x0*y0+y0^2 = K^2) (hpK : (p:ℤ) ∣ K)
    (hpm : (p:ℤ)^m ∣ K^2) (hpy : ¬ (p:ℤ) ∣ y) (hpy0 : ¬ (p:ℤ) ∣ y0) :
    ((p:ℤ) ∣ x*y0 - x0*y → (p:ℤ)^m ∣ x*y0 - x0*y) ∧
    (¬ (p:ℤ) ∣ x*y0 - x0*y → (p:ℤ)^m ∣ x*y0 + x0*y + y*y0) := by
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have e : (x*y0 - x0*y) * (x*y0 + x0*y + y*y0) = K^2 * (y0^2 - y^2) := by
    linear_combination (y0^2) * h - (y^2) * h0
  have d1 : (p:ℤ)^m ∣ (x*y0 - x0*y) * (x*y0 + x0*y + y*y0) := by
    rw [e]; exact Dvd.dvd.mul_right hpm _
  constructor
  · intro hA
    have hB : ¬ (p:ℤ) ∣ x*y0 + x0*y + y*y0 :=
      fun hB => core_lemma (x0 := x0) hp hp3 h hpK hpy hpy0 ⟨hA, hB⟩
    have c : IsCoprime ((p:ℤ)^m) (x*y0 + x0*y + y*y0) :=
      (pp.coprime_iff_not_dvd.mpr hB).pow_left
    exact c.dvd_of_dvd_mul_right d1
  · intro hA
    have c : IsCoprime ((p:ℤ)^m) (x*y0 - x0*y) := (pp.coprime_iff_not_dvd.mpr hA).pow_left
    exact c.dvd_of_dvd_mul_left d1

theorem pp_lemma {p m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x y x' y' x0 y0 K : ℤ}
    (h : x^2+x*y+y^2 = K^2) (h' : x'^2+x'*y'+y'^2 = K^2) (h0 : x0^2+x0*y0+y0^2 = K^2)
    (hpK : (p:ℤ) ∣ K) (hpm : (p:ℤ)^m ∣ K^2)
    (hpy : ¬ (p:ℤ) ∣ y) (hpy' : ¬ (p:ℤ) ∣ y') (hpy0 : ¬ (p:ℤ) ∣ y0)
    (hiff : (p:ℤ) ∣ x*y0 - x0*y ↔ (p:ℤ) ∣ x'*y0 - x0*y') :
    (p:ℤ)^m ∣ x*y' - x'*y := by
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨s1, s2⟩ := split_lemma (m := m) hp hp3 h h0 hpK hpm hpy hpy0
  obtain ⟨t1, t2⟩ := split_lemma (m := m) hp hp3 h' h0 hpK hpm hpy' hpy0
  have key : (p:ℤ)^m ∣ y0 * (x*y' - x'*y) := by
    by_cases hA : (p:ℤ) ∣ x*y0 - x0*y
    · have e : y0 * (x*y' - x'*y) = y' * (x*y0 - x0*y) - y * (x'*y0 - x0*y') := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left (s1 hA) _) (Dvd.dvd.mul_left (t1 (hiff.mp hA)) _)
    · have e : y0 * (x*y' - x'*y)
          = y' * (x*y0 + x0*y + y*y0) - y * (x'*y0 + x0*y' + y'*y0) := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left (s2 hA) _)
        (Dvd.dvd.mul_left (t2 (fun h9 => hA (hiff.mpr h9))) _)
  have c : IsCoprime ((p:ℤ)^m) y0 := (pp.coprime_iff_not_dvd.mpr hpy0).pow_left
  exact c.dvd_of_dvd_mul_left key

theorem sol_inj {k : ℕ} {s s' s0 : ℕ × ℕ} (hs : Sol k s) (hs' : Sol k s') (hs0 : Sol k s0)
    (hiff : ∀ p ∈ k.primeFactors,
      ((p:ℤ) ∣ (s.1:ℤ)*s0.2 - s0.1*s.2 ↔ (p:ℤ) ∣ (s'.1:ℤ)*s0.2 - s0.1*s'.2)) : s = s' := by
  have e : ((s.1:ℤ))^2 + s.1*s.2 + (s.2:ℤ)^2 = (k:ℤ)^2 := by exact_mod_cast hs.2.2.1
  have e' : ((s'.1:ℤ))^2 + s'.1*s'.2 + (s'.2:ℤ)^2 = (k:ℤ)^2 := by exact_mod_cast hs'.2.2.1
  have e0 : ((s0.1:ℤ))^2 + s0.1*s0.2 + (s0.2:ℤ)^2 = (k:ℤ)^2 := by exact_mod_cast hs0.2.2.1
  have x1 : (0:ℤ) < s.1 := by exact_mod_cast hs.1
  have y1 : (0:ℤ) < s.2 := by exact_mod_cast hs.2.1
  have x1' : (0:ℤ) < s'.1 := by exact_mod_cast hs'.1
  have y1' : (0:ℤ) < s'.2 := by exact_mod_cast hs'.2.1
  have hk0 : k ≠ 0 := sol_kne hs
  have hdvd : k^2 ∣ ((s.1:ℤ)*s'.2 - s'.1*s.2).natAbs := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p m hp hpm
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p hm.ne') hpm)
    have hp3 : p ≠ 3 := by rintro rfl; exact sol_three hs hpk
    have hpK : (p:ℤ) ∣ (k:ℤ) := Int.natCast_dvd_natCast.mpr hpk
    have hpmK : (p:ℤ)^m ∣ (k:ℤ)^2 := by exact_mod_cast hpm
    have ny := (sol_not_dvd hs hp hpk).2
    have ny' := (sol_not_dvd hs' hp hpk).2
    have ny0 := (sol_not_dvd hs0 hp hpk).2
    have h9 := pp_lemma (m := m) hp hp3 e e' e0 hpK hpmK (by exact_mod_cast ny)
      (by exact_mod_cast ny') (by exact_mod_cast ny0)
      (hiff p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk0⟩))
    exact Int.natCast_dvd.mp (by exact_mod_cast h9)
  have hlt : ((s.1:ℤ)*s'.2 - s'.1*s.2).natAbs < k^2 := by
    have h1 : |(s.1:ℤ)*s'.2 - s'.1*s.2| < (k:ℤ)^2 := by
      rw [abs_lt]
      constructor
      · nlinarith [sq_nonneg ((s'.1:ℤ) - s.2), mul_pos x1' y1', mul_pos y1' y1',
          mul_pos x1 x1, mul_pos x1 y1, mul_pos x1 y1']
      · nlinarith [sq_nonneg ((s.1:ℤ) - s'.2), mul_pos x1 y1, mul_pos y1 y1,
          mul_pos x1' y1', mul_pos x1' x1', mul_pos x1' y1]
    have h2 : (((s.1:ℤ)*s'.2 - s'.1*s.2).natAbs : ℤ) < ((k^2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; exact_mod_cast h1
    exact_mod_cast h2
  have hD : (s.1:ℤ)*s'.2 - s'.1*s.2 = 0 :=
    Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  have hy : (s'.2:ℤ) = s.2 := by
    have h1 : ((s'.2:ℤ) - s.2) * ((k:ℤ)^2 * ((s'.2:ℤ) + s.2)) = 0 := by
      linear_combination (-(s'.2:ℤ)^2) * e + ((s.2:ℤ)^2) * e'
        + ((s.1:ℤ)*s'.2 + s'.1*s.2 + s.2*s'.2) * hD
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exfalso
      have hkpos : (0:ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have h3 := mul_pos (pow_pos hkpos 2) (add_pos y1' y1)
      rw [h2] at h3
      exact lt_irrefl _ h3
  have hx : (s'.1:ℤ) = s.1 := by
    have h1 : (s.2:ℤ) * ((s.1:ℤ) - s'.1) = 0 := by linear_combination hD - (s.1:ℤ) * hy
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · linarith
  exact Prod.ext (by exact_mod_cast hx.symm) (by exact_mod_cast hy.symm)

theorem sol_count {k : ℕ} (F : Finset (ℕ × ℕ)) (hF : ∀ s ∈ F, Sol k s) :
    F.card ≤ 2 ^ k.primeFactors.card := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  · rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn
      (fun s => k.primeFactors.filter (fun p => (p:ℤ) ∣ (s.1:ℤ)*s0.2 - s0.1*s.2)) ?_ ?_
    · intro s _
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    · intro s hs s' hs' heq
      refine sol_inj (hF s (Finset.mem_coe.mp hs)) (hF s' (Finset.mem_coe.mp hs'))
        (hF s0 hs0) ?_
      intro p hp
      have h9 := Finset.ext_iff.mp heq p
      simp only [Finset.mem_filter, hp, true_and] at h9
      exact h9

theorem good_lt {k : ℕ} {s : ℕ × ℕ} (h : Good k s) : s.1 < s.2 := by
  have hsol := good_sol h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases Nat.lt_or_ge s.1 s.2 with hlt | hge
  · exact hlt
  · exfalso
    have heq : s.1 = s.2 := le_antisymm h2 hge
    apply sol_three hsol
    have h5 : 3 ∣ k^2 := ⟨s.1^2, by rw [← h3, ← heq]; ring⟩
    exact Nat.prime_three.dvd_of_dvd_pow h5

theorem good_count {k : ℕ} (G : Finset (ℕ × ℕ)) (hG : ∀ s ∈ G, Good k s) :
    2 * G.card ≤ 2 ^ k.primeFactors.card := by
  classical
  have hdisj : Disjoint G (G.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
    have h1 := good_lt (hG _ hs)
    have h2 := good_lt (hG t ht)
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hcard : (G ∪ G.image Prod.swap).card = 2 * G.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective]
    ring
  rw [← hcard]
  apply sol_count
  intro s hs
  rcases Finset.mem_union.mp hs with h | h
  · exact good_sol (hG s h)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1, h2, h3, h4⟩ := hG t ht
    refine ⟨lt_of_lt_of_le h1 h2, h1, ?_, ?_⟩
    · simp only [Prod.fst_swap, Prod.snd_swap]; rw [← h3]; ring
    · simp only [Prod.fst_swap, Prod.snd_swap]; rw [Nat.gcd_comm t.2 t.1]; exact h4

theorem walk_goods {k : ℕ} (w : List Vec) (hs : ∀ v ∈ w, Step k v)
    (hp : w.Pairwise (fun u v => ¬Congruent u v)) :
    ∃ G : Finset (ℕ × ℕ), (∀ s ∈ G, Good k s) ∧ G.card = w.length := by
  classical
  have hs' : ∀ v ∈ w, ∃ s, Good k s ∧ Oriented (castVec s) v := hs
  choose! g hg using hs'
  have hnd : (w.map g).Nodup := by
    refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem ?_ hp
    intro a b ha hb hab heq
    exact hab ⟨castVec (g a), (hg a ha).2, by rw [heq]; exact (hg b hb).2⟩
  refine ⟨(w.map g).toFinset, ?_, ?_⟩
  · intro s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact (hg v hv).1
  · rw [List.toFinset_card_of_nodup hnd, List.length_map]

theorem sol_mod6 {k : ℕ} {s : ℕ × ℕ} (h : Sol k s) {p : ℕ} (hp : p.Prime) (hpk : p ∣ k) :
    p % 6 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by rintro rfl; exact sol_three h hpk
  obtain ⟨hx, hy⟩ := sol_not_dvd h hp hpk
  have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
  have e : ((s.1 : ZMod p))^2 + s.1*s.2 + (s.2 : ZMod p)^2 = 0 := by
    have h9 := congrArg (Nat.cast : ℕ → ZMod p) h.2.2.1
    push_cast at h9
    linear_combination h9 + (k : ZMod p) * hk0
  have hy0 : (s.2 : ZMod p) ≠ 0 := fun h0 => hy ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  obtain ⟨t, htb⟩ : ∃ t : ZMod p, t * (s.2 : ZMod p) = s.1 :=
    ⟨(s.1 : ZMod p) / (s.2 : ZMod p), by field_simp⟩
  have ht2 : t^2 + t + 1 = 0 := by
    have h8 : (t^2 + t + 1) * (s.2 : ZMod p)^2 = 0 := by
      have h7 : (t^2+t+1) * (s.2:ZMod p)^2
          = (t * s.2)^2 + (t * s.2) * s.2 + (s.2:ZMod p)^2 := by ring
      rw [h7, htb]; exact e
    exact (mul_eq_zero.mp h8).resolve_right (pow_ne_zero 2 hy0)
  have ht3 : t^3 = 1 := by linear_combination (t - 1) * ht2
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1] at ht2
    have h3 : ((3:ℕ) : ZMod p) = 0 := by push_cast; linear_combination ht2
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h3))
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at ht3; simp at ht3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf t = 3 := orderOf_eq_prime ht3 ht1
  have hdvd : 3 ∣ p - 1 := by rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one ht0
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; omega
  · have h5 := hp.two_le; omega

end A387031

theorem OMA.solution : type_of% @OMA.S_oeis_a387031.main := by
  intro k hw
  obtain ⟨w, hne, hs, hp, h0⟩ := hw
  have hlen := A387031.walk_len w hne hs hp h0
  obtain ⟨G, hG, hcard⟩ := A387031.walk_goods w hs hp
  have hcount := A387031.good_count G hG
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil w hne
  obtain ⟨s, hgood, -⟩ := hs v hv
  have hsol : A387031.Sol k s := A387031.good_sol hgood
  constructor
  · by_contra hlt
    have h3 : k.primeFactors.card ≤ 3 := by omega
    have h8 : 2 ^ k.primeFactors.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
    omega
  · intro p hp
    exact A387031.sol_mod6 hsol (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
