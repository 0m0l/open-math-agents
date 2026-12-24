import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2

-- Reduction Erdos677.erdos_677.R1.H4.R2.H1.R1 of step Erdos677.erdos_677.R1.H4.R2.H1
-- Credit: @theopavlove

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R1

/- The two blocks surround tq and (t+2)q. Pick y one step away from the
second center. Each of its prime powers divides a lower-block member x,
hence also the small nonzero determinant (t+2)x - ty. This bounds q in
terms of k,t, independently of the actual positions of the blocks. -/

open Finset

/-- Relative gap estimate. Suggested route: cancel the common LCM from the
products. The remaining factors divide (k-1)!, so their ratio, being greater
than one, is at least 1+1/(k-1)!. Compare to (1+(m-n)/n)^k. -/
def H1 : Prop := ∀ n m k : ℕ, 5 ≤ k → n + k ≤ m →
  (∀ p a : ℕ, p.Prime → (n / p^a < (n+k) / p^a ↔ m / p^a < (m+k) / p^a)) →
  n < 2 * k.factorial * (m - n)

/-- Bounded search at each length. Both centers, hence both starts, are
bounded in terms of the length alone. -/
def H2 : Prop := ∀ k t q n m : ℕ, 5 ≤ k → 0 < t → t ≤ 8 * k.factorial + 2 →
  (∃ e : ℕ, q = 2^e) → q ≤ ((t+2)*k+t)^k + 1 → k < 2*q →
  n + k ≤ m → n < t*q → t*q ≤ n+k → m < (t+2)*q → (t+2)*q ≤ m+k →
  (∀ p a : ℕ, p.Prime → (n / p^a < (n+k) / p^a ↔ m / p^a < (m+k) / p^a)) → False

lemma hit {s k d : ℕ} (hd : 0 < d) :
    s / d < (s+k) / d ↔ ∃ x ∈ Ioc s (s+k), d ∣ x := by
  constructor
  · intro h
    exact ⟨(s/d+1)*d, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp (by omega),
      (Nat.le_div_iff_mul_le hd).mp h⟩, dvd_mul_left ..⟩
  · rintro ⟨x,hx,b,rfl⟩
    rw [mem_Ioc, mul_comm d] at hx
    have := (Nat.div_lt_iff_lt_mul hd).mpr hx.1
    have := (Nat.le_div_iff_mul_le hd).mpr hx.2
    omega

lemma mono_hit {s k d c : ℕ} (hd : 0 < d) (hc : 0 < c) (h : d ∣ c)
    (u : s / c < (s+k) / c) : s / d < (s+k) / d := by
  obtain ⟨x,hx,hc'⟩ := (hit hc).mp u
  exact (hit hd).mpr ⟨x,hx,h.trans hc'⟩

lemma center {s k q : ℕ} (hq : 0 < q) (lo : s/q < (s+k)/q)
    (hi : ¬ s/(2*q) < (s+k)/(2*q)) :
    s/(2*q) = (s+k)/(2*q) ∧ s < (2*(s/(2*q))+1)*q ∧ (2*(s/(2*q))+1)*q ≤ s+k := by
  have h : s / (2*q) ≤ (s+k) / (2*q) := Nat.div_le_div_right (Nat.le_add_right s k)
  have eq : s/(2*q) = (s+k)/(2*q) := by omega
  have ed (x : ℕ) : x / (2*q) = x / q / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm 2 q]
  refine ⟨eq, (Nat.div_lt_iff_lt_mul hq).mp ?_, (Nat.le_div_iff_mul_le hq).mp ?_⟩ <;>
    simp only [ed] at eq ⊢ <;> omega

lemma determinant_bound {n m k q t : ℕ} (hk : 5 ≤ k) (ht : 0 < t)
    (hn : n < t*q) (hn' : t*q ≤ n+k) (hm : m < (t+2)*q) (hm' : (t+2)*q ≤ m+k)
    (same : ∀ p a : ℕ, p.Prime → (n / p^a < (n+k) / p^a ↔ m / p^a < (m+k) / p^a)) :
    q ≤ ((t+2)*k+t)^k + 1 := by
  obtain ⟨y,hy,step⟩ : ∃ y ∈ Ioc m (m+k), y+1 = (t+2)*q ∨ y = (t+2)*q+1 := by
    by_cases h : (t+2)*q < m+k
    · exact ⟨_, mem_Ioc.mpr ⟨by omega, h⟩, Or.inr rfl⟩
    · exact ⟨(t+2)*q-1, mem_Ioc.mpr ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  let D := fun x => Nat.dist ((t+2)*x) (t*y)
  have div : y ∣ ∏ x ∈ Ioc n (n+k), D x := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hd
    have pos := pow_pos hp.pos a
    obtain ⟨x,hx,dx⟩ := (hit pos).mp ((same p a hp).mpr ((hit pos).mpr ⟨y,hy,hd⟩))
    have d₁ := dvd_mul_of_dvd_right dx (t+2)
    have d₂ := dvd_mul_of_dvd_right hd t
    exact dvd_trans (show p^a ∣ D x from dvd_add (Nat.dvd_sub d₁ d₂) (Nat.dvd_sub d₂ d₁))
      (Finset.dvd_prod_of_mem D hx)
  have near : t*y + t = (t+2)*(t*q) ∨ t*y = (t+2)*(t*q)+t := by
    rcases step with h | h
    · left; rw [← Nat.mul_succ, Nat.succ_eq_add_one, h]; ring
    · right; rw [h]; ring
  have pos : 0 < ∏ x ∈ Ioc n (n+k), D x := by
    apply Finset.prod_pos
    intro x _
    apply Nat.dist_pos_of_ne
    rcases lt_trichotomy x (t*q) with h | h | h
    · have u := Nat.mul_le_mul_left (t+2) (show x+1 ≤ t*q by omega)
      rw [Nat.mul_succ] at u
      omega
    · subst x; omega
    · have u := Nat.mul_le_mul_left (t+2) (show t*q+1 ≤ x by omega)
      rw [Nat.mul_succ] at u
      omega
  have ub : (∏ x ∈ Ioc n (n+k), D x) ≤ ∏ _x ∈ Ioc n (n+k), ((t+2)*k+t) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro x hx
    rw [mem_Ioc] at hx
    have h₁ := Nat.mul_le_mul_left (t+2) (show x ≤ t*q+k by omega)
    have h₂ := Nat.mul_le_mul_left (t+2) (show t*q ≤ x+k by omega)
    rw [Nat.mul_add] at h₁ h₂
    unfold D Nat.dist
    omega
  rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left] at ub
  have := (Nat.le_of_dvd pos div).trans ub
  have : q ≤ (t+2)*q := Nat.le_mul_of_pos_left q (by omega)
  omega

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R2.H1 := by
  intro gap bounded n m k e hk hdis
  dsimp only
  rw [pow_succ']
  intro hsize ln lm un um hadj
  by_contra bad
  have hq : 0 < 2^e := by positivity
  have same : ∀ p a : ℕ, p.Prime → (n / p^a < (n+k) / p^a ↔ m / p^a < (m+k) / p^a) := by
    intro p a hp
    by_cases h : p = 2
    · subst p
      rcases le_or_gt a e with ha | ha
      · have h := pow_dvd_pow (2 : ℕ) ha
        exact iff_of_true (mono_hit (by positivity) hq h ln) (mono_hit (by positivity) hq h lm)
      · have h := pow_dvd_pow (2 : ℕ) (show e+1 ≤ a by omega)
        rw [pow_succ'] at h
        exact iff_of_false (fun u => un (mono_hit (by positivity) (by positivity) h u))
          (fun u => um (mono_hit (by positivity) (by positivity) h u))
    · by_contra hn
      exact bad ⟨p,a,hp,h,by tauto⟩
  obtain ⟨en,hn,hn'⟩ := center hq ln un
  obtain ⟨_,hm,hm'⟩ := center hq lm um
  let t := 2*(n/(2*2^e))+1
  have et : 2*(m/(2*2^e))+1 = t+2 := by unfold t; omega
  rw [et] at hm hm'
  change n < t*2^e at hn
  change t*2^e ≤ n+k at hn'
  have ht : 0 < t := by unfold t; omega
  have hgap : m-n ≤ 4*2^e := by rw [Nat.add_mul] at hm; omega
  have hbound := (gap n m k hk hdis same).trans_le (Nat.mul_le_mul_left _ hgap)
  have hsmall : t ≤ 8*k.factorial+2 := by
    apply le_of_mul_le_mul_right _ hq
    rw [Nat.add_mul (8*k.factorial) 2 (2^e)]
    rw [show 2*k.factorial*(4*2^e) = 8*k.factorial*2^e by ring] at hbound
    omega
  exact bounded k t (2^e) n m hk ht hsmall ⟨e,rfl⟩
    (determinant_bound hk ht hn hn' hm hm' same) hsize hdis hn hn' hm hm' same

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R1
