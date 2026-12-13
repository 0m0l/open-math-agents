import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H2_R1
/-! Reciprocal mass from disjoint geometric intervals of primes. -/
open Filter Finset Real Chebyshev
namespace PrimeBlocks

noncomputable def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (1 : ℝ) / p

def block (a b : ℕ) := Nat.primesLE (16 ^ b) \ Nat.primesLE (16 ^ a)

lemma step : ∀ᶠ j : ℕ in atTop, 1 / (32 * ((j : ℝ) + 1)) ≤ mass (block j (j+1)) := by
  have L : 0 < log 2 := log_pos (by norm_num)
  have E := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 16 by norm_num)).eventually
    (eventually_primeCounting_le L)
  filter_upwards [E, eventually_ge_atTop 1] with j hj hj1
  let x : ℕ := 16 ^ j
  let y : ℕ := 16 ^ (j+1)
  have ex : 16 ≤ x := by exact le_self_pow₀ (by decide) (by omega)
  have ey : (y : ℝ) = 16 * x := by simp [y,x,pow_succ,mul_comm]
  have lx : log x = j * (4 * log 2) := by
    simp only [x, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
  have ly : log y = (j + (1:ℝ)) * (4 * log 2) := by
    rw [ey, log_mul (by norm_num) (by positivity), lx,
      show (16:ℝ) = 2^4 by norm_num, log_pow]
    push_cast; ring
  have J : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have X : (16:ℝ) ≤ x := by exact_mod_cast ex
  change (Nat.primeCounting ⌊(16:ℝ)^j⌋₊ : ℝ) ≤ _ at hj
  rw [← show (x:ℝ) = 16^j by simp [x], Nat.floor_natCast,
    show (4:ℝ) = 2^2 by norm_num, log_pow, lx] at hj
  push_cast at hj
  have up := (le_div_iff₀ (by positivity)).mp hj
  have lo := (div_le_iff₀ (by rw [ly]; positivity)).mp (pi_ge y)
  have small : log (y + (1:ℝ)) ≤ 5 * log 2 + x := by
    calc
      _ ≤ log (2^5 * (x:ℝ)) := log_le_log (by positivity) (by rw [ey]; linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos (show (0:ℝ) < x by positivity)]
  rw [ly, ey] at lo
  have bound : (x:ℝ) ≤ ((y.primeCounting:ℝ) - x.primeCounting) * (j + (1:ℝ)) := by
    apply le_of_mul_le_mul_right _ L
    have h : (x:ℝ) + 5 * log 2 ≤ 6 * x * log 2 := by
      nlinarith [Real.log_two_gt_d9]
    have u : (x.primeCounting:ℝ) * ((j:ℝ)+1) * (4 * log 2) ≤ 6 * x * log 2 := by
      nlinarith only [up, mul_le_mul_of_nonneg_right J
        (show 0 ≤ (x.primeCounting:ℝ) * (4 * log 2) by positivity)]
    rw [ey] at small
    linarith
  have sub : Nat.primesLE x ⊆ Nat.primesLE y :=
    Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ ∑ _p ∈ block j (j+1), (1:ℝ) / y := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
      change _ ≤ (↑(Nat.primesLE y \ Nat.primesLE x).card : ℝ) / y
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, ey,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ _ := sum_le_sum fun p hp => by
      have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact one_div_le_one_div_of_le (by exact_mod_cast h.2.pos) (by exact_mod_cast h.1)

lemma splitMass {a b : ℕ} (h : a ≤ b) :
    mass (block a b) + mass (Nat.primesLE (16^a)) = mass (Nat.primesLE (16^b)) :=
  sum_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) h))

lemma many {a C n : ℕ} (hn : 0 < n) (hc : 0 < C) (ha : a+n ≤ C*n)
    (hs : ∀ j ≥ a, 1 / (32 * ((j : ℝ) + 1)) ≤ mass (block j (j+1))) :
    1 / (32 * (C:ℝ)) ≤ mass (block a (a+n)) := by
  have aux (i : ℕ) (hi : i ≤ n) :
      (i:ℝ) / (32 * (C*n:ℝ)) ≤ mass (block a (a+i)) := by
    induction i with
    | zero => simp [mass, block]
    | succ i ih =>
      have h := ih (by omega)
      have h' : ((a+i:ℕ):ℝ) + 1 ≤ (C*n:ℝ) := by exact_mod_cast (show a+i+1 ≤ C*n by omega)
      have w := (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 32 * (((a+i:ℕ):ℝ)+1))
        (mul_le_mul_of_nonneg_left h' (by norm_num))).trans (hs (a+i) (by omega))
      rw [Nat.cast_succ, add_div, ← Nat.add_assoc]
      linarith [splitMass (show a ≤ a+i by omega), splitMass (show a+i ≤ a+i+1 by omega),
        splitMass (show a ≤ a+i+1 by omega)]
  convert aux n le_rfl using 1
  field_simp

lemma build (a n C k : ℕ) (hn : 0 < n) (hc : 0 < C) (ha : a+k*n ≤ C*n)
    (hs : ∀ j ≥ a, 1 / (32 * ((j : ℝ) + 1)) ≤ mass (block j (j+1))) :
    ∃ S : Finset ℕ, (1 / (32 * (C:ℝ)))^k ≤ mass S ∧ ∀ d ∈ S,
      d ≠ 0 ∧ d.primeFactorsList.length = k ∧ d.primeFactorsList.Nodup ∧
      ∀ p ∈ d.primeFactorsList, 16^a < p ∧ p ≤ 16^(a+k*n) := by
  induction k with
  | zero => exact ⟨{1}, by simp [mass], by simp; grind [Nat.Prime.ne_one]⟩
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc] at ha
    obtain ⟨S,hS,hf⟩ := ih (by omega)
    let b := a+k*n
    let P := block b (b+n)
    have hp : 1 / (32 * (C:ℝ)) ≤ mass P :=
      many hn hc ha fun j hj => hs j (by dsimp [b] at hj; omega)
    have prop (p : ℕ) (h : p ∈ P) : p.Prime ∧ 16^b < p ∧ p ≤ 16^(b+n) := by
      simp only [P, block, Finset.mem_sdiff, Nat.mem_primesLE] at h
      exact ⟨h.1.2, lt_of_not_ge fun g => h.2 ⟨g,h.1.2⟩, h.1.1⟩
    let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
    have perm (d p : ℕ) (hd : d ∈ S) (h : p ∈ P) :
        (p :: d.primeFactorsList).Perm (d*p).primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · rw [List.prod_cons, Nat.prod_primeFactorsList (hf d hd).1, mul_comm]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (prop _ h).1
        · exact Nat.prime_of_mem_primeFactorsList hr
    have inj : Set.InjOn f ↑(S ×ˢ P) := by
      rintro ⟨d,p⟩ h ⟨e,r⟩ g eq
      obtain ⟨hd,hp'⟩ := mem_product.mp h
      obtain ⟨he,hr⟩ := mem_product.mp g
      change d*p = e*r at eq
      have m := perm d p hd hp'
      rw [eq] at m
      have z := (m.trans (perm e r he hr).symm).mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp z with hpr | hpr
      · change p = r at hpr
        subst r
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right (prop p hp').1.pos eq) rfl
      · exact absurd ((hf e he).2.2.2 p hpr).2 (not_le.mpr (prop p hp').2.1)
    refine ⟨(S ×ˢ P).image f, ?_, ?_⟩
    · rw [pow_succ]
      refine (mul_le_mul hS hp (by positivity) (by unfold mass; positivity)).trans ?_
      unfold mass
      rw [sum_image inj, sum_product, sum_mul]
      exact sum_le_sum fun d _ => by
        rw [mul_sum]
        exact sum_le_sum fun p _ => by simp [f, mul_comm]
    · intro m hm
      obtain ⟨⟨d,p⟩,h,rfl⟩ := mem_image.mp hm
      obtain ⟨hd,hp'⟩ := mem_product.mp h
      obtain ⟨hd0,hl,hnd,hr⟩ := hf d hd
      obtain ⟨pr,pl,pu⟩ := prop p hp'
      have pm := perm d p hd hp'
      dsimp only [f]
      rw [← pm.length_eq, ← pm.nodup_iff, Nat.succ_mul, ← add_assoc]
      refine ⟨mul_ne_zero hd0 pr.ne_zero, by simp [hl], List.nodup_cons.mpr
        ⟨fun h => (not_le.mpr pl) (hr p h).2, hnd⟩, ?_⟩
      intro r h
      rcases List.mem_cons.mp (pm.mem_iff.mpr h) with rfl | h
      · exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a _)) pl, pu⟩
      · exact ⟨(hr r h).1, (hr r h).2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma result (k A : ℕ) (hk : 6 ≤ k) (hA : 3 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      c ≤ ∑ d ∈ (Icc (t+1) (t^2)).filter (fun d =>
        d.primeFactorsList.length = k ∧ d.primeFactorsList.Nodup ∧
        ∀ p ∈ d.primeFactorsList, p < t ∧ t^(A+1) < p^(k*A) ∧ p^(k*A) < t^(A+2)),
        (1:ℝ)/d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 step
  let C := 2*k*(A+2)
  let B := 16^(2*k*(k*A))
  have K : 0 < k := by omega
  have U : 0 < A := by omega
  have hc : 0 < C := by unfold C; positivity
  have hb : 1 < B := one_lt_pow₀ (by decide) (by positivity)
  refine ⟨(1 / (32 * (C:ℝ)))^k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (B^(N+2*(A+1)+1))] with t ht
  let n := Nat.log B t
  have hn : N+2*(A+1)+1 ≤ n := Nat.le_log_of_pow_le hb ht
  have np : 0 < n := by omega
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have tl : 16^(2*k*(k*A)*n) ≤ t := by
    rw [pow_mul]; exact Nat.pow_log_le_self B tp.ne'
  have tu : t < 16^(2*k*(k*A)*(n+1)) := by
    rw [pow_mul]; exact Nat.lt_pow_succ_log_self hb t
  let a := 2*k*(A+1)*(n+1)
  have al : n ≤ a := by
    unfold a
    exact le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ (by positivity))
  have au : a+k*n < C*n := by
    unfold a C
    nlinarith only [Nat.mul_lt_mul_of_pos_left (show 2*(A+1) < n by omega) K]
  obtain ⟨S,hs,hf⟩ := build a n C k np hc au.le (fun j hj => hN j (by omega))
  refine hs.trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
  intro d hd
  obtain ⟨hd0,hl,hnd,hr⟩ := hf d hd
  have dl := List.pow_card_le_prod d.primeFactorsList (16^a) (fun p h => (hr p h).1.le)
  have du := List.prod_le_pow_card d.primeFactorsList (16^(a+k*n)) (fun p h => (hr p h).2)
  rw [Nat.prod_primeFactorsList hd0, hl, ← pow_mul] at dl du
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, hl, hnd, ?_⟩
  · apply Nat.succ_le_of_lt
    refine tu.trans_le (le_trans (Nat.pow_le_pow_right (by decide) ?_) dl)
    unfold a
    nlinarith only [show 0 ≤ 2*k*k*(n+1) by positivity]
  · refine du.trans ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k au.le)).trans ?_)
    have g := Nat.pow_le_pow_left tl 2
    rw [← pow_mul] at g
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) g
    unfold C
    nlinarith only [Nat.mul_le_mul_left (2*k*k*n) (show A+2 ≤ A*2 by omega)]
  · intro p hp
    obtain ⟨pl,pu⟩ := hr p hp
    have pc := pu.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 16) au)
    refine ⟨pc.trans_le (le_trans (Nat.pow_le_pow_right (by decide) ?_) tl), ?_, ?_⟩
    · unfold C
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (by nlinarith))
    · refine (Nat.pow_lt_pow_left tu (by omega : A+1 ≠ 0)).trans_le ?_
      rw [← pow_mul, show 2*k*(k*A)*(n+1)*(A+1) = a*(k*A) by unfold a; ring, pow_mul]
      exact Nat.pow_le_pow_left pl.le _
    · refine (Nat.pow_lt_pow_left pc (by positivity : k*A ≠ 0)).trans_le ?_
      rw [← pow_mul, show C*n*(k*A) = 2*k*(k*A)*n*(A+2) by unfold C; ring, pow_mul]
      exact Nat.pow_le_pow_left tl _

end PrimeBlocks

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H2_R1.H1 := by
  intro q hq
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  exact PrimeBlocks.result (2*q) (100*(2^q-2)) (by omega) (by omega)
