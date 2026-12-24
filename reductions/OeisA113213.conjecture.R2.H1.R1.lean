import OMAReductions.R_OeisA113213_conjecture_R2

-- Reduction OeisA113213.conjecture.R2.H1.R1
-- Credit: @Zihanbubu
/-
Sieve the single residue class 2^n + 3 mod 6 up to the cube root of the
upper dyadic endpoint. The survivors are primes or products of two primes.
The second input is an upper bound for an ordered bilinear count, with
the slightly wider factor cutoff p^3 > 2^n. No exclusion of squares is
needed: a square has only one ordered representation, but its Mangoldt
weight is exactly half the logarithm. Both estimates concern individual
integers in the window and do not involve simultaneous primality.
-/
namespace OMA.R_OeisA113213_conjecture_R2_H1_R1
open ArithmeticFunction Filter Finset

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 14*n^2 ≤
    ((Icc (2^n - 6*n^3 : ℕ) (2^n + 6*n^3)).filter fun x =>
      x % 6 = (2^n + 3) % 6 ∧ 2^(n+1) < x.minFac^3).card

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (((Icc 2 (2^(n+1) : ℕ)) ×ˢ (Icc 2 (2^(n+1) : ℕ))).filter fun pq =>
      pq.1.Prime ∧ pq.2.Prime ∧ 2^n < pq.1^3 ∧ 2^n < pq.2^3 ∧
      2^n - 6*n^3 ≤ pq.1*pq.2 ∧ pq.1*pq.2 ≤ 2^n + 6*n^3 ∧
      (pq.1*pq.2) % 6 = (2^n + 3) % 6).card ≤ 13*n^2

lemma rough_composite {x : ℕ} (hx : 2 ≤ x) (h : x < x.minFac^3) (hc : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q = x ∧ x.minFac ≤ p ∧ x.minFac ≤ q := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hl : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hq2 : 2 ≤ q := hp.two_le.trans hl
  refine ⟨p, q, hp, ?_, hpq, le_rfl, hl⟩
  by_contra hq
  have hd : q ∣ x := ⟨p, by rw [mul_comm]; exact hpq.symm⟩
  have hm : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hd)
  have hh : p^2 ≤ q := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hq)
  exact h.not_ge (calc
    p^3 = p*p^2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left _ hh
    _ = x := hpq)

lemma log_lower {n x : ℕ} (hn : 40 ≤ n) (hx : 2^(n-1) ≤ x) :
    2 * (n : ℝ) ≤ 3 * Real.log x := by
  have ht : Real.log ((2 : ℝ)^(n-1)) ≤ Real.log x :=
    Real.log_le_log (by positivity) (by exact_mod_cast hx)
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at ht
  have hlog : (69:ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ)-1 by linarith)]

lemma charge {n x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac^3)
    (hl : 2 * (n : ℝ) ≤ 3 * Real.log x) (B : Finset (ℕ × ℕ))
    (hB : ∀ p q : ℕ, p.Prime → q.Prime → p*q = x → x.minFac ≤ p → x.minFac ≤ q →
      (p,q) ∈ B) :
    2 * (n:ℝ) ≤ 3 * Λ x + n * (B.card : ℝ) := by
  by_cases hp : x.Prime
  · rw [vonMangoldt_apply_prime hp]
    exact hl.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨p,q,hp,hq,e,lp,lq⟩ := rough_composite hx hr hp
  have a := hB p q hp hq e lp lq
  by_cases eq : p = q
  · subst q
    have hd : (1:ℝ) ≤ B.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨_, a⟩)
    have hs : x = p^2 := by rw [sq, e]
    rw [hs, vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0), vonMangoldt_apply_prime hp]
    rw [hs, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  · have b := hB q p hq hp (by rw [mul_comm, e]) lq lp
    have sub : ({(p,q),(q,p)} : Finset (ℕ × ℕ)) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact a
      · exact b
    have ne : (p,q) ≠ (q,p) := by simp [eq]
    have two : 2 ≤ B.card := by simpa [ne] using card_le_card sub
    have hd : (2:ℝ) ≤ B.card := by exact_mod_cast two
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n),
      (vonMangoldt_nonneg (n := x))]

lemma cover {N k : ℕ} (hw : 6*k ≤ N) (S : Finset ℕ)
    (hs : ∀ x ∈ S, N-6*k ≤ x ∧ x ≤ N+6*k ∧ x % 6 = (N+3) % 6) :
    ∑ x ∈ S, Λ x ≤ ∑ j ∈ range k, (Λ (N-(6*j+3)) + Λ (N+(6*j+3))) := by
  let l := fun j : ℕ => N-(6*j+3)
  let r := fun j : ℕ => N+(6*j+3)
  have sub : S ⊆ (range k).image l ∪ (range k).image r := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hs x hx
    by_cases h : x ≤ N
    · exact mem_union_left _ (mem_image.mpr ⟨(N-x)/6, mem_range.mpr (by omega),
        by unfold l; omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(x-N)/6, mem_range.mpr (by omega),
        by unfold r; omega⟩)
  have dis : Disjoint ((range k).image l) ((range k).image r) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    unfold l r at e
    omega
  have il : Set.InjOn l (range k) := by
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    unfold l at e
    omega
  have ir : Set.InjOn r (range k) := by
    intro i _ j _ e
    unfold r at e
    omega
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans_eq ?_
  rw [sum_union dis, sum_image il, sum_image ir, sum_add_distrib]

lemma combine (n : ℕ) (S : Finset ℕ) (B : Finset (ℕ × ℕ))
    (hS : 14*n^2 ≤ S.card) (hB : B.card ≤ 13*n^2)
    (h : ∀ x ∈ S, 2 * (n:ℝ) ≤ 3 * Λ x +
      n * ((B.filter fun pq => pq.1*pq.2 = x).card : ℝ)) :
    5 * (n:ℝ)^3 ≤ ∑ x ∈ S, Λ x := by
  have hf : (∑ x ∈ S, (B.filter fun pq => pq.1*pq.2 = x).card) ≤ 13*n^2 := by
    rw [sum_card_fiberwise_eq_card_filter B S (fun pq => pq.1*pq.2)]
    exact (card_filter_le _ _).trans hB
  have hf' : (∑ x ∈ S, ((B.filter fun pq => pq.1*pq.2 = x).card : ℝ)) ≤ 13*(n:ℝ)^2 :=
    by exact_mod_cast hf
  have hs' : 14*(n:ℝ)^2 ≤ S.card := by exact_mod_cast hS
  have t := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at t
  linarith [mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) n)]

theorem main : H1 → H2 → OMA.R_OeisA113213_conjecture_R2.H1 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold OMA.R_OeisA113213_conjecture_R2.H1
  filter_upwards [h₁, h₂, OMA.R_OeisA113213_conjecture_R2.narrow, eventually_ge_atTop 40]
    with n hS hB hn hn'
  have h3 : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : 2^(n-1)*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have ht : (2:ℕ) ≤ 2^(n-1) := Nat.le_self_pow (by omega) _
  have hu : (2:ℕ)^(n+1) = 2^n*2 := pow_succ _ _
  refine (combine n _ _ hS hB ?_).trans (cover (by omega) _ ?_)
  · intro x hx
    obtain ⟨hx,hm,hr⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have hx' : 2 ≤ x := by omega
    apply charge hx' (by omega) (log_lower hn' (by omega))
    intro p q hp hq e lp lq
    have up : p ≤ x := Nat.le_of_dvd (by omega) ⟨q,e.symm⟩
    have uq : q ≤ x := Nat.le_of_dvd (by omega) ⟨p, by rw [mul_comm,e]⟩
    have hp3 := Nat.pow_le_pow_left lp 3
    have hq3 := Nat.pow_le_pow_left lq 3
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, ?_⟩,
      mem_Icc.mpr ⟨hq.two_le, ?_⟩⟩, hp, hq, ?_, ?_, ?_, ?_, ?_⟩, e⟩
    all_goals try dsimp only
    all_goals omega
  · intro x hx
    obtain ⟨hx,hm,_⟩ := mem_filter.mp hx
    exact ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,hm⟩

end OMA.R_OeisA113213_conjecture_R2_H1_R1
