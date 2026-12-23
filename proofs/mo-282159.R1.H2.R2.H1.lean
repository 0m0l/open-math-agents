import OMAReductions.R_mo_282159_R1_H2_R2

-- Credit: @a458312
-- Source: Ilya Bogdanov, MathOverflow 282159, and the dyadic question in
-- https://github.com/lefttosolve2/open-math-agents/pull/141139.
-- At scale B monitor j*z(j)/B^2. The two quarter corrections
-- cancel modulo 32. The midpoint changes the residue a to a+4a^2.
-- The values at 4B, 5B, 6B are respectively 4, 1, 2 modulo 8.
-- At 7B and 8B one gets 31 and 16 modulo 32, restarting the proof
-- at scale 2B. A separate entrance calculation covers the first scales.

/-!
Square increments in the Bogdanov recurrence. The scaled residue of
`j * z j` modulo 32 times a square is constant off the quarter points.
-/

namespace SquareIncrements

def Scale (b : ℕ) : Prop := ∃ k : ℕ, b = 2^k

def Run (z : ℕ → ℕ) (n b : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n →
    (j+1)*z (j+1) ≡ j*z j + z j ^ 2 [MOD b^2 * 32]

def Mark (z : ℕ → ℕ) (b j q a : ℕ) : Prop :=
  j * z j ≡ b^2 * a [MOD b^2 * q]

variable {z : ℕ → ℕ} {n b j q a c : ℕ}

theorem Scale.pos (h : Scale b) : 0 < b := by
  obtain ⟨k, rfl⟩ := h
  exact pow_pos (by decide) _

theorem Scale.twice (h : Scale b) : Scale (2*b) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k+1, by rw [pow_succ, Nat.mul_comm]⟩

theorem Mark.dvd (h : Mark z b j q a) : b^2 ∣ j*z j :=
  ((Nat.ModEq.dvd_iff h (dvd_mul_right _ _))).mpr (dvd_mul_right _ _)

theorem Mark.weaken {p : ℕ} (h : Mark z b j q a) (hp : p ∣ q)
    (ac : a ≡ c [MOD p]) : Mark z b j p c :=
  (Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left _ hp) h).trans (ac.mul_left' _)

lemma times_square {x d : ℕ} (hb : 0 < b) (h : x ≡ b*d [MOD b*q]) :
    x^2 ≡ b^2 * d^2 [MOD b^2 * q] := by
  have div : b ∣ x := (h.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := div
  rw [hw] at h ⊢
  have eq : w ≡ d [MOD q] := by
    exact Nat.ModEq.mul_left_cancel' hb.ne' h
  rw [mul_pow]
  exact (eq.pow 2).mul_left' _

lemma four_gap (hb : Scale b) (jpos : 0 < j) (gap : ¬ b ∣ 4*j)
    (multiple : b^2 ∣ j*z j) : 8*b ∣ z j := by
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨r, o, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd jpos.ne'
  have small : r+2 < k := by
    by_contra! h
    apply gap
    refine (pow_dvd_pow 2 h).trans ?_
    rw [pow_add]
    exact ⟨o, by ring⟩
  have div : 2^r * (8*2^k) ∣ (2^r * o) * z (2^r * o) := by
    apply dvd_trans _ multiple
    rw [show (8:ℕ)=2^3 by decide, ← pow_add, ← pow_add, ← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  rw [mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < (2:ℕ)) _)] at div
  have cop : Nat.Coprime (8*2^k) o := by
    rw [show (8:ℕ)=2^3 by decide, ← pow_add]
    exact odd.coprime_two_left.pow_left _
  exact cop.dvd_of_dvd_mul_left div

lemma still (hb : Scale b) (run : Run z n b) (jpos : 0 < j) (lt : j < n)
    (gap : ¬ b ∣ 4*j) (h : Mark z b j 32 a) : Mark z b (j+1) 32 a := by
  obtain ⟨w, hw⟩ := four_gap hb jpos gap h.dvd
  have hz : z j ^ 2 ≡ 0 [MOD b^2 * 32] := by
    rw [Nat.modEq_zero_iff_dvd, hw]
    exact ⟨2*w^2, by ring⟩
  exact (run j jpos lt).trans (by simpa only [Nat.add_zero] using (Nat.ModEq.add h hz))

lemma past (hb : Scale b) (run : Run z n b) {l r : ℕ}
    (lp : 0 < l) (lr : l ≤ r) (rn : r ≤ n)
    (gap : ∀ i, l ≤ i → i < r → ¬ b ∣ 4*i)
    (hi : Mark z b l 32 a) : Mark z b r 32 a := by
  induction r, lr using Nat.le_induction with
  | base => exact hi
  | succ r hr ih =>
    exact still hb run (by omega) rn (gap r hr (by omega)) (ih (by omega)
      (fun i il ir => gap i il (by omega)))

lemma odd_square_eight {o : ℕ} (odd : Odd o) : o^2 ≡ 1 [MOD 8] := by
  have h : o%2 = 1 := Nat.odd_iff.mp odd
  let t := o%8
  have ht : t < 8 := Nat.mod_lt _ (by decide)
  have he : t%2=1 := by unfold t; omega
  have ai : t^2 % 8 = 1 := by interval_cases t <;> omega
  change o^2 % 8 = 1
  rw [Nat.pow_mod]
  exact ai

lemma crossing (hb : Scale b) (run : Run z n b) (jpos : 0 < j) (lt : j < n)
    {p o : ℕ} (ph : p = 2 ∨ p = 4) (oh : Odd o) (slot : p*j=b*o)
    (h : Mark z b j 32 a) : Mark z b (j+1) 32 (a+(p*a)^2) := by
  have prod := Nat.ModEq.mul_left p h
  rw [← mul_assoc, slot, mul_assoc, show p*(b^2*a) = b*(b*(p*a)) by ring,
    show b^2*32 = b*(b*32) by ring] at prod
  have hu : o*z j ≡ b*(p*a) [MOD b*32] := Nat.ModEq.mul_left_cancel' hb.pos.ne' prod
  have hh := times_square hb.pos hu
  rw [mul_pow] at hh
  have base : (p*a)^2 ≡ o^2 * (p*a)^2 [MOD 32] := by
    have d := (odd_square_eight oh).symm.mul_right' 4
    have e : 4 ≡ o^2*4 [MOD 32] := by simpa using d
    rcases ph with rfl | rfl
    · simpa only [mul_pow, show (2:ℕ)^2=4 by decide, mul_assoc] using (e.mul_right (a^2))
    · convert e.mul_right (4*a^2) using 1 <;> ring
  have h2 := hh.trans (base.mul_left' (b^2))
  rw [show b^2*(o^2*(p*a)^2)=o^2*(b^2*(p*a)^2) by ring] at h2
  have cop : Nat.Coprime (b^2*32) (o^2) := by
    obtain ⟨k, rfl⟩ := hb
    rw [show (32:ℕ)=2^5 by decide, ← pow_mul, ← pow_add]
    exact (oh.coprime_two_left.pow_left _).pow_right _
  have hx := Nat.ModEq.cancel_left_of_coprime cop h2
  unfold Mark
  rw [mul_add (b^2)]
  exact (run j jpos lt).trans (Nat.ModEq.add h hx)

end SquareIncrements


namespace SquareIncrements

variable {z : ℕ → ℕ} {n b j q a s : ℕ}

lemma quarter (hb : Scale b) (run : Run z n b) {c : ℕ}
    (bc : b = 4*c) (cs : c ∣ s) (stop : s+c ≤ n) (start : Mark z b (s+1) 32 a) :
    Mark z b (s+c) 32 a := by
  have := hb.pos
  refine past hb run (by omega) (by omega) stop ?_ start
  intro i lo hi d
  rw [bc, Nat.mul_dvd_mul_iff_left (by decide : 0 < (4:ℕ))] at d
  have := Nat.le_of_dvd (show 0 < i-s by omega) (Nat.dvd_sub d cs)
  omega

lemma collapse (a : ℕ) :
    let u := a + (4*a)^2
    let w := u + (2*u)^2
    w + (4*w)^2 ≡ a + (2*a)^2 [MOD 32] := by
  intro u w
  have h8 : u ≡ a [MOD 8] := by
    unfold u
    rw [mul_pow]
    unfold Nat.ModEq
    omega
  have h2 : w ≡ a [MOD 2] := by
    unfold w
    rw [mul_pow]
    unfold Nat.ModEq at *
    omega
  have he : (2*u)^2 ≡ (2*a)^2 [MOD 32] := by
    rw [mul_pow, mul_pow]
    exact (h8.pow 2).mul_left' 4
  have hf : (4*w)^2 ≡ (4*a)^2 [MOD 32] := by
    rw [mul_pow, mul_pow]
    exact (h2.pow 2).mul_left' 16
  refine ((Nat.ModEq.add (Nat.ModEq.add Nat.ModEq.rfl he) hf)).trans ?_
  unfold u
  rw [mul_pow (4:ℕ)]
  unfold Nat.ModEq
  omega

lemma full_window (hb : Scale b) (run : Run z n b) (big : 2 ≤ b) (bs : b ∣ s)
    (stop : s+b ≤ n) (start : Mark z b (s+1) 32 a) :
    Mark z b (s+b) 32 (a+(2*a)^2) := by
  obtain ⟨l, hl⟩ := bs
  by_cases small : b = 2
  · have cr := crossing hb run (j:=s+1) (by omega) (by omega) (p:=2) (o:=2*l+1)
      (.inl rfl) ⟨l, rfl⟩ (by rw [hl,small]) start
    rwa [small] at cr ⊢
  obtain ⟨c, bc⟩ : ∃ c : ℕ, b = 4*c := by
    obtain ⟨k, hk⟩ := hb
    have ke : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hk <;> omega
    rw [hk]
    exact pow_dvd_pow 2 ke
  have self : c ∣ s := by rw [hl, bc]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have s1 := quarter hb run bc self (by omega) start
  have t1 := crossing hb run (by omega : 0 < s+c) (by omega) (p:=4) (o:=4*l+1)
    (.inr rfl) ⟨2*l, by omega⟩ (by rw [hl,bc]; ring) s1
  have s2 := quarter hb run bc (dvd_add self (dvd_refl _)) (by omega) t1
  have t2 := crossing hb run (by omega : 0 < s+c+c) (by omega) (p:=2) (o:=2*l+1)
    (.inl rfl) ⟨l,rfl⟩ (by rw [hl,bc]; ring) s2
  have s3 := quarter hb run bc (dvd_add (dvd_add self (dvd_refl _)) (dvd_refl _)) (by omega) t2
  have t3 := crossing hb run (by omega : 0 < s+c+c+c) (by omega) (p:=4) (o:=4*l+3)
    (.inr rfl) ⟨2*l+1, by omega⟩ (by rw [hl,bc]; ring) s3
  have s4 := quarter hb run bc (dvd_add (dvd_add (dvd_add self (dvd_refl _))
    (dvd_refl _)) (dvd_refl _)) (by omega) t3
  rw [show s+c+c+c+c=s+b by omega] at s4
  exact s4.weaken (dvd_refl _) (collapse a)

lemma window (hb : Scale b) (run : Run z n b) (big : 2 ≤ b) (bs : b ∣ s)
    (stop : s+b ≤ n) (start : Mark z b (s+1) q a) (hq : q ∣ 32) {d : ℕ}
    (finish : a+(2*a)^2 ≡ d [MOD q]) : Mark z b (s+b) q d := by
  obtain ⟨u, hu⟩ := start.dvd
  have h32 : Mark z b (s+1) 32 u := by unfold Mark; rw [hu]
  unfold Mark at start
  rw [hu] at start
  have hm := Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hb.pos.ne') start
  exact (full_window hb run big bs stop h32).weaken hq
    ((hm.add ((hm.mul_left 2).pow 2)).trans finish)

end SquareIncrements


namespace SquareIncrements

variable {z : ℕ → ℕ} {n b q a s : ℕ}

/-- Calculation at an endpoint. Divide the linear relation by the
2-part of the index and check the new residue on the 32 possible units
and non-units. -/
lemma boundary {c g o r l p d : ℕ} (hb : Scale b) (run : Run z n b) (stop : c*b < n)
    (start : Mark z b (c*b) q a) (hc : 0 < c)
    (hg : 0 < g) (ho : Odd o) (cg : c = g*o) (ag : a = g*r) (qg : q = g*l)
    (hl : l ∣ 32) (hp : p ∣ 32)
    (test : ∀ i : Fin 32, (o*i.val)%l = r%l → (c*i.val+i.val^2)%p = d%p) :
    Mark z b (c*b+1) p d := by
  unfold Mark at start
  rw [show c*b*z (c*b) = b*(c*z (c*b)) by ring, show b^2 * a=b*(b*a) by ring,
      show b^2*q=b*(b*q) by ring] at start
  have eq := Nat.ModEq.mul_left_cancel' hb.pos.ne' start
  rw [show c*z (c*b) = g*(o*z (c*b)) by rw [← mul_assoc, ← cg],
    show b*a=g*(b*r) by rw [ag]; ring,
    show b*q=g*(b*l) by rw [qg]; ring] at eq
  have linear := Nat.ModEq.mul_left_cancel' hg.ne' eq
  have div : b ∣ o * z (c*b) := (linear.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  have cop : Nat.Coprime b o := by
    obtain ⟨k, rfl⟩ := hb
    exact ho.coprime_two_left.pow_left _
  obtain ⟨u, hu⟩ := cop.dvd_of_dvd_mul_left div
  rw [hu, mul_left_comm] at linear
  have tr := Nat.ModEq.mul_left_cancel' hb.pos.ne' linear
  have small : u ≡ u%32 [MOD 32] := by simp [Nat.ModEq]
  have ok := ((small.symm.of_dvd hl).mul_left o).trans tr
  have tgt : c*(u%32) + (u%32)^2 ≡ d [MOD p] :=
    test ⟨u%32,Nat.mod_lt _ (by decide)⟩ ok
  have val := small.of_dvd hp
  have res := ((val.mul_left c).add (val.pow 2)).trans tgt
  have step := (run _ (mul_pos hc hb.pos) stop).of_dvd (Nat.mul_dvd_mul_left _ hp)
  rw [hu, show c*b*(b*u)+(b*u)^2=b^2*(c*u+u^2) by ring] at step
  exact step.trans (res.mul_left' _)

lemma next1 (hb : Scale b) (run : Run z n b) (stop : b < n)
    (h : Mark z b b 8 5) : Mark z b (b+1) 8 6 := by
  simpa only [one_mul] using boundary (c:=1) (a:=5) (q:=8) (g:=1) (o:=1) (r:=5)
    (l:=8) (p:=8) (d:=6) hb run (by simpa using stop) (by simpa using h) (by decide)
    (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next2 (hb : Scale b) (run : Run z n b) (stop : 2*b < n)
    (h : Mark z b (2*b) 8 6) : Mark z b (2*b+1) 8 7 :=
  boundary (g:=2) (o:=1) (r:=3) (l:=4) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next3 (hb : Scale b) (run : Run z n b) (stop : 3*b < n)
    (h : Mark z b (3*b) 8 3) : Mark z b (3*b+1) 8 4 :=
  boundary (g:=1) (o:=3) (r:=3) (l:=8) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next4 (hb : Scale b) (run : Run z n b) (stop : 4*b < n)
    (h : Mark z b (4*b) 8 4) : Mark z b (4*b+1) 8 5 :=
  boundary (g:=4) (o:=1) (r:=1) (l:=2) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next5 (hb : Scale b) (run : Run z n b) (stop : 5*b < n)
    (h : Mark z b (5*b) 8 1) : Mark z b (5*b+1) 8 2 :=
  boundary (g:=1) (o:=5) (r:=1) (l:=8) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next6 (hb : Scale b) (run : Run z n b) (stop : 6*b < n)
    (h : Mark z b (6*b) 8 2) : Mark z b (6*b+1) 32 27 :=
  boundary (g:=2) (o:=3) (r:=1) (l:=4) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma next7 (hb : Scale b) (run : Run z n b) (stop : 7*b < n)
    (h : Mark z b (7*b) 32 31) : Mark z b (7*b+1) 32 16 :=
  boundary (g:=1) (o:=7) (r:=31) (l:=32) hb run stop h (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

lemma move {k p d : ℕ} (hb : Scale b) (run : Run z n b) (big : 2 ≤ b) (stop : p*b ≤ n)
    (start : Mark z b (k*b+1) q a) (hpk : p=k+1) (hq : q ∣ 32)
    (test : a+(2*a)^2 ≡ d [MOD q]) : Mark z b (p*b) q d := by
  rw [hpk, add_mul, one_mul] at stop ⊢
  exact window hb run big (dvd_mul_left _ _) stop start hq test

lemma reset (h : Mark z b (8*b) 32 16) : Mark z (2*b) (4*(2*b)) 8 4 := by
  unfold Mark
  rw [show 4*(2*b)=8*b by ring, show (2*b)^2*8=b^2*32 by ring,
    show (2*b)^2*4=b^2*16 by ring]
  exact h

lemma double_block (hb : Scale b) (run : Run z n b) (big : 2 ≤ b) (stop : 8*b ≤ n)
    (h : Mark z b (4*b) 8 4) : Mark z (2*b) (4*(2*b)) 8 4 := by
  have s4 := next4 hb run (by omega) h
  have t5 := move (p:=5) (d:=1) hb run big (by omega) s4 rfl (by decide) (by decide)
  have s5 := next5 hb run (by omega) t5
  have t6 := move (p:=6) (d:=2) hb run big (by omega) s5 rfl (by decide) (by decide)
  have s6 := next6 hb run (by omega) t6
  have t7 := move (p:=7) (d:=31) hb run big (by omega) s6 rfl (by decide) (by decide)
  have s7 := next7 hb run (by omega) t7
  exact reset (move hb run big stop s7 rfl (by decide) (by decide))

end SquareIncrements


namespace SquareIncrements

variable {z : ℕ → ℕ} {n b j q a k d o e s : ℕ}

lemma inside (hb : Scale b) (run : Run z n b) (aligned : b ∣ s)
    (hd : d ∣ 32) (start : b^2*d ∣ (s+1)*z (s+1))
    (lo : s < j) (hi : j ≤ s+b) (stop : j ≤ n) : b^2*d ∣ j*z j := by
  induction j, lo using Nat.le_induction with
  | base => exact start
  | succ j hs ih =>
    have prev := ih (by omega) (by omega)
    have gap : ¬ b ∣ j := by
      intro div
      have sub := Nat.dvd_sub div aligned
      have := Nat.le_of_dvd (show 0 < j-s by omega) sub
      omega
    have div : b*d ∣ z j := by
      by_cases ze : z j = 0
      · simp [ze]
      obtain ⟨k, rfl⟩ := hb
      have jp : j ≠ 0 := by omega
      obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show d ∣ 2^5 from hd)
      rw [Nat.prime_two.pow_dvd_iff_le_factorization jp] at gap
      rw [← pow_mul, ← pow_add, Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero jp ze),
        Nat.factorization_mul jp ze, Finsupp.add_apply] at prev
      rw [← pow_add, Nat.prime_two.pow_dvd_iff_le_factorization ze]
      omega
    have div2 : b^2*d ∣ z j ^ 2 := by
      have h := pow_dvd_pow_of_dvd div 2
      rw [mul_pow] at h
      exact (Nat.mul_dvd_mul_left _ (dvd_pow_self d (by decide : 2 ≠ 0))).trans h
    exact ((run j (by omega) stop).dvd_iff (Nat.mul_dvd_mul_left _ hd)).mpr
      (Nat.dvd_add prev div2)

lemma right_edge (hb : Scale b) (big : 2 ≤ b) (lo : k*b < n) (hi : n ≤ k*b+b)
    (het : 2^e ∣ n+1) : 2^e ∣ (k+1)*b := by
  obtain ⟨r, hr⟩ := hb
  by_cases small : e ≤ r
  · exact dvd_mul_of_dvd_right (hr ▸ pow_dvd_pow 2 small) _
  have db : b ∣ n+1 := by rw [hr]; exact (pow_dvd_pow 2 (by omega : r ≤ e)).trans het
  have two := Nat.dvd_sub db (dvd_mul_left b k)
  have dp : 0 < n+1-k*b := by omega
  have bound := Nat.le_of_dvd dp two
  obtain ⟨u, hu⟩ := two
  have eq : u = 1 := by
    by_contra! h
    rcases Nat.lt_or_gt_of_ne h with hl | hg
    · have : u=0 := by omega
      simp [this] at hu
      omega
    · have := Nat.mul_le_mul_left b (by omega : 2 ≤ u)
      omega
  rw [eq, mul_one] at hu
  rw [add_mul,one_mul,show k*b+b=n+1 by omega]
  exact het

lemma protect (hb : Scale b) (big : 2 ≤ b) (run : Run z n b)
    (lo : k*b < n) (hi : n ≤ k*b+b) (het : 2^e ∣ n+1)
    (mark : Mark z b (k*b+1) q a)
    (split : k+1=d*o) (odd : Odd o) (ha : d ∣ a) (hq : d ∣ q) (hd : d ∣ 32) :
    2^(e+1) ∣ n*z n := by
  have sub : b^2*d ∣ (k*b+1)*z (k*b+1) :=
    ((Nat.ModEq.dvd_iff mark (Nat.mul_dvd_mul_left _ hq))).mpr
      (Nat.mul_dvd_mul_left _ ha)
  have bound := inside hb run (dvd_mul_left _ _) hd sub lo hi le_rfl
  have edge := right_edge hb big lo hi het
  rw [split, mul_right_comm] at edge
  have stop := (odd.coprime_two_left.pow_left _).dvd_of_dvd_mul_right edge
  have two : 2 ∣ b := by
    obtain ⟨r,rfl⟩ := hb
    exact dvd_pow_self 2 (by intro h; simp [h] at big)
  rw [pow_succ]
  refine (Nat.mul_dvd_mul stop two).trans ?_
  rwa [show d*b*b=b^2*d by ring]

end SquareIncrements


namespace SquareIncrements

variable {z : ℕ → ℕ} {n b e : ℕ}

lemma tail (hb : Scale b) (run : Run z n b) (big : 2 ≤ b) (lo : 4*b < n)
    (hi : n ≤ 8*b) (het : 2^e ∣ n+1)
    (h : Mark z b (4*b) 8 4) : 2^(e+1) ∣ n*z n := by
  have s4 := next4 hb run lo h
  by_cases a : n ≤ 5*b
  · exact protect (d:=1) (o:=5) hb big run lo (by omega) het s4 rfl (by decide)
      (by decide) (by decide) (by decide)
  have t5 := move (p:=5) (d:=1) hb run big (by omega) s4 rfl (by decide) (by decide)
  have s5 := next5 hb run (by omega) t5
  by_cases c : n ≤ 6*b
  · exact protect (d:=2) (o:=3) hb big run (by omega : 5*b < n) (by omega) het s5 rfl
      (by decide) (by decide) (by decide) (by decide)
  have t6 := move (p:=6) (d:=2) hb run big (by omega) s5 rfl (by decide) (by decide)
  have s6 := next6 hb run (by omega) t6
  by_cases d : n ≤ 7*b
  · exact protect (d:=1) (o:=7) hb big run (by omega : 6*b < n) (by omega) het s6 rfl
      (by decide) (by decide) (by decide) (by decide)
  have t7 := move (p:=7) (d:=31) hb run big (by omega) s6 rfl (by decide) (by decide)
  have s7 := next7 hb run (by omega) t7
  exact protect (d:=8) (o:=1) hb big run (by omega : 7*b < n) (by omega) het s7 rfl
    (by decide) (by decide) (by decide) (by decide)

lemma sustain (runs : ∀ c, Scale c → c ≤ n → Run z n c) (het : 2^e ∣ n+1)
    (hb : Scale b) (big : 2 ≤ b) (lo : 4*b < n)
    (h : Mark z b (4*b) 8 4) (cap : ℕ) (bound : n ≤ 4*b+cap) : 2^(e+1) ∣ n*z n := by
  induction cap generalizing b with
  | zero => omega
  | succ cap ih =>
    have run := runs b hb (by omega)
    by_cases small : n ≤ 8*b
    · exact tail hb run big lo small het h
    · exact ih hb.twice (by omega) (by omega) (double_block hb run big (by omega) h) (by omega)

lemma entrance (runs : ∀ c, Scale c → c ≤ n → Run z n c) (het : 2^e ∣ n+1)
    (hb : Scale b) (big : 2 ≤ b) (lo : b < n) (h : Mark z b 1 8 1) :
    2^(e+1) ∣ n*z n := by
  have run := runs b hb (by omega)
  have t1 : Mark z b b 8 5 := by
    simpa only [zero_add] using window (s:=0) (a:=1) (q:=8) (d:=5) hb run big
      (dvd_zero _) (by omega) h (by decide) (by decide)
  have s1 := next1 hb run lo t1
  have s1' : Mark z b (1*b+1) 8 6 := by simpa using s1
  by_cases a : n ≤ 2*b
  · exact protect (d:=2) (o:=1) hb big run (by omega : 1*b < n) (by omega) het s1' rfl
      (by decide) (by decide) (by decide) (by decide)
  have t2 := move (p:=2) (d:=6) hb run big (by omega) s1' rfl (by decide) (by decide)
  have s2 := next2 hb run (by omega) t2
  by_cases c : n ≤ 3*b
  · exact protect (d:=1) (o:=3) hb big run (by omega : 2*b < n) (by omega) het s2 rfl
      (by decide) (by decide) (by decide) (by decide)
  have t3 := move (p:=3) (d:=3) hb run big (by omega) s2 rfl (by decide) (by decide)
  have s3 := next3 hb run (by omega) t3
  by_cases d : n ≤ 4*b
  · exact protect (d:=4) (o:=1) hb big run (by omega : 3*b < n) (by omega) het s3 rfl
      (by decide) (by decide) (by decide) (by decide)
  have t4 := move (p:=4) (d:=4) hb run big (by omega) s3 rfl (by decide) (by decide)
  exact sustain runs het hb big (by omega) t4 n (by omega)

lemma small_seed {u : ℕ} (hb : Scale b) (big : 2 ≤ b)
    (hn : 0 < n) (upper : n ≤ b) (het : 2^e ∣ n+1)
    (run : Run z n b) (h : z 1 ≡ (b*u)^2 [MOD b^2 * 32]) :
    2^(e+1) ∣ n*z n := by
  have f : Mark z b (0*b+1) 32 (u^2) := by
    unfold Mark
    rw [mul_pow] at h
    simpa using h
  exact protect (d:=1) (o:=1) hb big run (by omega : 0*b < n) (by omega) het f rfl
    (by decide) (one_dvd _) (by decide) (by decide)

theorem square_bound (n e a : ℕ) (z : ℕ → ℕ) (hn : 0 < n)
    (seed : z 1 ≡ (2*a)^2 [MOD (2^Nat.clog 2 (n+1))^2 * 32])
    (law : ∀ j : ℕ, 0 < j → j < n →
      (j+1)*z (j+1) ≡ j*z j + z j ^ 2 [MOD (2^Nat.clog 2 (n+1))^2 * 32])
    (het : 2^e ∣ n+1) : 2^(e+1) ∣ n*z n := by
  let r := Nat.clog 2 (n+1)
  have top : n+1 ≤ 2^r := Nat.le_pow_clog (by decide) (n+1)
  have sub : ∀ c, Scale c → c ≤ n → c^2*32 ∣ (2^r)^2*32 := by
    rintro c ⟨k, rfl⟩ low
    have le : k ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow 2 le) 2) (dvd_refl 32)
  have runs : ∀ c, Scale c → c ≤ n → Run z n c :=
    fun c sc l j p q => (law j p q).of_dvd (sub c sc l)
  by_cases zero : 2*a=0
  · have H : z 1 ≡ (2^r*0)^2 [MOD (2^r)^2 * 32] := by
      rw [mul_zero, ← zero]; exact seed
    exact small_seed ⟨r,rfl⟩ (by omega) hn (by omega) het law H
  obtain ⟨k, u, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd zero
  have sc : Scale (2^k) := ⟨k, rfl⟩
  have big : 2 ≤ 2^k := by
    by_cases h : k=0
    · rw [h,pow_zero,one_mul] at eq
      rw [Nat.odd_iff] at odd
      omega
    · exact Nat.le_of_dvd sc.pos (dvd_pow_self _ h)
  by_cases large : n ≤ 2^k
  · by_cases large' : 2^r ∣ 2*a
    · obtain ⟨w, hw⟩ := large'
      rw [hw] at seed
      exact small_seed ⟨r,rfl⟩ (by omega) hn (by omega) het law seed
    · have h : n=2^k := by
        by_contra! hne
        have le : r ≤ k := Nat.clog_le_of_le_pow (by omega)
        exact large' ((pow_dvd_pow 2 le).trans ⟨u,eq⟩)
      rw [eq] at seed
      exact small_seed sc big hn large het (runs _ sc h.ge) (seed.of_dvd (sub _ sc h.ge))
  have start : Mark z (2^k) 1 8 1 := by
    have h := seed.of_dvd (sub _ sc (by omega))
    rw [eq, mul_pow] at h
    unfold Mark
    rw [one_mul]
    exact (h.of_dvd (Nat.mul_dvd_mul_left _ (by decide : 8 ∣ 32))).trans
      ((odd_square_eight odd).mul_left' _)
  exact entrance runs het sc big (by omega) start

end SquareIncrements

theorem OMA.solution : OMA.R_mo_282159_R1_H2_R2.H1 := SquareIncrements.square_bound
