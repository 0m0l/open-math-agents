import OMAReductions.R_OeisA100800_conjecture_R1







namespace OeisA100800
open Nat Function

theorem sum_low_digit (d h : ℕ) (hd : d < 10) : sumDigits (d + 10*h) = d + sumDigits h := by
  by_cases H : d ≠ 0 ∨ h ≠ 0
  · rw [sumDigits, digits_add 10 (by decide) d h hd H]; rfl
  · push Not at H; simp [H.1,H.2]

theorem sum_block (e h r : ℕ) (hr : r < 10^e) :
    sumDigits (r + 10^e * h) = sumDigits r + sumDigits h := by
  induction e generalizing r with
  | zero => simp_all [sumDigits]
  | succ e ih =>
    have h1 := sum_low_digit (r%10) (r/10 + 10^e*h) (by omega)
    have h2 := sum_low_digit (r%10) (r/10) (by omega)
    rw [mod_add_div] at h2
    rw [pow_succ] at hr
    rw [pow_succ', mul_assoc, show r + 10*(10^e*h) = r%10 + 10*(r/10 + 10^e*h) by omega, h1, ih _ (by omega)]
    omega

theorem sd_le (k x : ℕ) (hx : x < 10^k) : sumDigits x ≤ 9*k := by
  induction k generalizing x with
  | zero => simp_all [sumDigits]
  | succ k ih =>
    rw [pow_succ] at hx
    have := sum_low_digit (x%10) (x/10) (by omega)
    rw [mod_add_div] at this
    have := ih (x/10) (by omega)
    omega

theorem nine_sum (t m : ℕ) : sumDigits (10^t-1+10^t*m) = 9*t + sumDigits m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := Nat.one_le_pow t 10 (by norm_num)
    rw [show 10^(t+1)-1+10^(t+1)*m = 9+10*(10^t-1+10^t*m) by rw [pow_succ, mul_assoc, mul_left_comm]; omega, sum_low_digit _ _ (by norm_num), ih]; ring

theorem first_slice {A K x : ℕ} (h3 : ¬3∣x) (hx : x < A) (hA : A ≤ 10^K) :
    ∃ j r, f^[j+1] x = r+A ∧ r ≤ 9*K := by
  have : x % 3 = sumDigits x % 3 := modEq_three_digits_sum x
  have := sd_le K x (by omega)
  by_cases h : x + sumDigits x < A
  · obtain ⟨j, r, h1⟩ := first_slice (x := x + sumDigits x) (by omega) h hA
    exact ⟨j+1, r, h1⟩
  · exact ⟨0, _, (Nat.sub_add_cancel (not_lt.1 h)).symm, by omega⟩
  termination_by A - x

theorem reach (b H r : ℕ) (hH : 0 < H) : ∃ z, (r < 10^b + 9*(H+b) → z < 9*(H+b)) ∧
    ∀ p, sumDigits p = 9*H → ∃ j, f^[j] (r + 10^b*p) = z + 10^b + 10^b*p := by
  by_cases hr : r < 10^b
  · obtain ⟨z, hz, F⟩ := reach b H (r + 9*H + sumDigits r) hH
    refine ⟨z, fun _ => hz ?_, fun p hp => ?_⟩
    · have := sd_le b r hr; omega
    · obtain ⟨j, hj⟩ := F p hp
      refine ⟨j+1, ?_⟩
      rw [iterate_succ_apply, f, sum_block _ _ _ hr, hp]
      convert hj using 2
      omega
  · exact ⟨r - 10^b, by omega, fun p _ => ⟨0, by rw [Nat.sub_add_cancel (not_lt.1 hr)]; rfl⟩⟩
  termination_by 10^b - r

theorem phase_exists {n : ℕ} (hn : 0<n) (h3 : ¬3∣n) (c u : ℕ) : ∃ t<n, c ≡ u+9*t [MOD n] := by
  have := NeZero.of_pos hn
  have h := ZMod.coe_mul_inv_eq_one 9 ((prime_three.coprime_iff_not_dvd.2 h3).pow_left 2)
  refine ⟨((c-u)*(9:ZMod n)⁻¹).val, ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff ..).1 ?_⟩
  push_cast [ZMod.natCast_zmod_val] at h ⊢
  linear_combination -(c-u:ZMod n) * h

def cap (n k s : ℕ) : ℕ := s + (s-n*k)*k

theorem shrink {α : Type*} {S : Finset α} {n k s : ℕ} (hn : 0<n) (hc : S.card ≤ cap n k (s+1))
    (pick : α → ℕ) (hp : ∀ w, pick w<n) : ∃ t<n, (S.filter (fun w => pick w ≠ t)).card ≤ cap n k s := by
  by_cases h : S.card ≤ cap n k s
  · exact ⟨0,hn,(Finset.card_filter_le ..).trans h⟩
  obtain ⟨d,hd,hprod⟩ : ∃ d, cap n k (s+1) ≤ cap n k s + d + 1 ∧ d*n ≤ cap n k s := by
    by_cases hs : s<n*k
    · refine ⟨0,?_,by simp⟩
      simp [cap, Nat.sub_eq_zero_of_le (by omega : s+1 ≤ n*k), Nat.sub_eq_zero_of_le hs.le]
    · refine ⟨k,?_,?_⟩
      · rw [cap, cap, show s+1-n*k = (s-n*k)+1 by omega, add_mul]; omega
      · unfold cap; rw [mul_comm k n]; omega
  obtain ⟨t,ht,hf⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun a _ => Finset.mem_range.2 (hp a))
    (show (Finset.range n).card * d < S.card by rw [Finset.card_range, mul_comm]; omega)
  have := Finset.card_filter_add_card_filter_not (s:=S) (fun w => pick w = t)
  exact ⟨t, Finset.mem_range.1 ht, by simp only [ne_eq]; omega⟩

def lowGap (b t : ℕ) := 10^b * (10^t-1)
def prefixUp (t q : ℕ) := 10^t-1+10^t*(10^1*q)
theorem shift_sum (e m : ℕ) : sumDigits (10^e*m) = sumDigits m := by simpa [sumDigits] using sum_block e m 0 (by positivity)

theorem prefix_after (t q : ℕ) : sumDigits (prefixUp t q+1) = sumDigits q + 1 := by
  have := Nat.one_le_pow t 10 (by norm_num)
  rw [prefixUp, show 10^t-1+10^t*(10^1*q)+1 = 10^t*(1+10*q) by rw [pow_one, mul_add]; omega, shift_sum, sum_low_digit 1 q (by norm_num), add_comm]

theorem origin_eq (b t q : ℕ) : 10^b * prefixUp t q = lowGap b t + 10^(b+(t+1))*q := by rw [prefixUp, lowGap]; ring

theorem next_offset {b t z : ℕ} (hz : z<10^b) : z+10^b+lowGap b t < 10^(b+(t+1)) := by
  have hh : 0<10^t := by positivity
  have he := Nat.le_mul_of_pos_right (10^b) hh
  dsimp [lowGap]; rw [Nat.mul_sub, mul_one, pow_add, pow_succ, ←mul_assoc]; omega

theorem prefix_short {q t H s : ℕ} (ht : t ≤ H) (hq : q < 10^(H-t+s)) : prefixUp t q < 10^(H+(s+1)) := by
  have := Nat.one_le_pow t 10 (by norm_num)
  have := Nat.mul_le_mul_left (10^t) (show 10*q+10 ≤ 10*10^(H-t+s) by omega)
  rw [show H+(s+1) = t+(H-t+s+1) by omega, pow_add, pow_succ, mul_comm (10^(H-t+s)), prefixUp, pow_one]
  rw [mul_add] at this; omega

theorem cover {n : ℕ} (hn : 0<n) (h3 : ¬3∣n) (k s b H : ℕ) (S : Finset (ℕ × ℕ)) (hc : S.card ≤ cap n k s)
    (hh : n*s<H) (hB : 9*(b+(H+s))<10^b) (hg : ∀ w∈S, w.1 < 10^b) :
    ∃ p, 0<p ∧ sumDigits p = 9*H ∧ p<10^(H+s) ∧
      ∀ w∈S, ∃ j, f^[j] (w.1+10^b*p) ≡ w.2+10^b*p [MOD n] := by
  induction s generalizing b H S with
  | zero =>
    have : 1<10^H := one_lt_pow₀ (by decide) (by omega)
    simp [cap] at hc
    exact ⟨10^H-1,by omega,by simpa [sumDigits] using nine_sum H 0,(by omega : 10^H-1 < 10^H),by simp [hc]⟩
  | succ s ih =>
    rw [mul_succ] at hh
    choose z hz F using fun w : ℕ×ℕ => reach b H w.1 (by omega)
    have zb (w) (hw : w∈S) : z w < 10^b := by have := hz w (by have := hg w hw; omega); omega
    choose pick hpn hpf using fun w : ℕ×ℕ => phase_exists hn h3 (z w+10^b+sumDigits (z w)+9*H+1) w.2
    obtain ⟨t,ht,htc⟩ := shrink hn hc pick hpn
    have htH : t≤H := by omega
    have : 10^b ≤ 10^(b+(t+1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    let move := fun w : ℕ×ℕ => (z w+10^b+lowGap b t, w.2+lowGap b t)
    obtain ⟨q,hq,hqw,hql,allq⟩ := ih (b+(t+1)) (H-t) ((S.filter (fun w => pick w ≠ t)).image move)
      (Finset.card_image_le.trans htc) (by omega) (by omega) (by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
        exact next_offset (zb v (Finset.mem_filter.mp hv).1))
    have hpw : sumDigits (prefixUp t q) = 9*H := by rw [prefixUp, nine_sum, shift_sum, hqw]; omega
    refine ⟨prefixUp t q,?_,hpw,prefix_short htH hql,fun w hw => ?_⟩
    · unfold prefixUp; positivity
    obtain ⟨j,hj⟩ := F w _ hpw
    by_cases hwin : pick w=t
    · refine ⟨j+1, ModEq.add_right_cancel' (9*t) ?_⟩
      rw [iterate_succ_apply', hj, f, show z w+10^b+10^b*prefixUp t q = z w+10^b*(prefixUp t q+1) by ring, sum_block _ _ _ (zb w hw), prefix_after, hqw, mul_add_one]
      convert (hpf w).add_right (10^b*prefixUp t q) using 1 <;> omega
    · obtain ⟨i,hi⟩ := allq _ (Finset.mem_image_of_mem move (Finset.mem_filter.mpr ⟨hw,hwin⟩))
      refine ⟨i+j,?_⟩
      rw [iterate_add_apply,hj,origin_eq]
      simpa only [move,add_assoc] using hi

theorem big_width : ∀ b, 2≤b → 20*b<10^b := Nat.le_induction (by decide) fun i _ ih => by rw [pow_succ]; omega

theorem parameters (n : ℕ) (hn : 0<n) : ∃ k s b H : ℕ, n*s<H ∧ n<10^b ∧ 9*(b+(H+s))<10^b ∧ (9*(b+(H+s))+1)*(n+1) ≤ cap n k s := by
  obtain ⟨m,rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  let n := m+1
  let k := 100*(n+1)^2
  let s := n*k + n*k
  let H := n*s+1
  let b := H+s+n+2
  have large := big_width b (by dsimp [b]; omega)
  refine ⟨k,s,b,H,by dsimp [H,n]; omega,?_,?_,?_⟩
  · dsimp [b,n] at large ⊢; omega
  · dsimp [b] at large ⊢; omega
  · change (9*(b+(H+s))+1)*(n+1) ≤ s+(s-n*k)*k
    rw [show s-n*k = n*k by dsimp [s]; omega]
    dsimp [b,H,s,k,n]
    nlinarith [(m^2).zero_le, (m^3).zero_le, (m^4).zero_le, (m^5).zero_le]

theorem returns (n : ℕ) (hn : 0<n) (h3 : ¬3∣n) : ∃ k, n ∣ f^[k+1] n := by
  obtain ⟨k,s,b,H,hh,hnB,hB,hc⟩ := parameters n hn
  let S := (Finset.range (9*(b+(H+s))+1)) ×ˢ (Finset.range (n+1))
  obtain ⟨p,hp,-,hpl,allp⟩ := cover hn h3 k s b H S (by simpa [S] using hc) hh hB (fun w hw => by simp [S] at hw; omega)
  set A := 10^b*p
  have hnA : n<A := hnB.trans_le (Nat.le_mul_of_pos_right _ hp)
  obtain ⟨j,r,hj,hr⟩ := first_slice (K := b+(H+s)) h3 hnA (by rw [pow_add]; exact Nat.mul_le_mul_left _ hpl.le)
  have hu : n ∣ n-A%n+A := ⟨A/n+1, by have := mod_add_div A n; have := mod_lt A hn; rw [mul_succ]; omega⟩
  obtain ⟨i,hi⟩ := allp (r,n-A%n) (by simp [S]; omega)
  use i+j
  rw [add_assoc, iterate_add_apply, hj]
  exact modEq_zero_iff_dvd.mp (hi.trans (modEq_zero_iff_dvd.mpr hu))

end OeisA100800

theorem OMA.solution : OMA.R_OeisA100800_conjecture_R1.H2 := by
  intro n hn h3
  exact OeisA100800.returns n (by omega) h3
