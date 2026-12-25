import OMAReductions.R_Erdos368_erdos_368_upper_bound_R2_H2_R1

/-! Count squarefree odd products, moving each into the interval by doubling. -/

open Finset

namespace SmoothCount

private lemma pad (X n : ℕ) (hn : 0 < n) (hl : n ≤ X) :
    ∃ e : ℕ, n * 2^e ∈ Ioc X (2*X) := by
  have h : ∃ e : ℕ, X < n * 2^e :=
    ⟨X, (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.le_mul_of_pos_left _ hn)⟩
  refine ⟨Nat.find h, mem_Ioc.mpr ⟨Nat.find_spec h, ?_⟩⟩
  cases he : Nat.find h with
  | zero =>
    have := Nat.find_spec h
    simp [he] at this
    omega
  | succ e =>
    have hh := Nat.find_min h (show e < Nat.find h by omega)
    rw [pow_succ, ← mul_assoc]
    omega

private lemma count (X Y y r : ℕ) (hx : 1 ≤ X) (hy : y ≤ Y) (hY : 2 ≤ Y)
    (hr : y^r ≤ X) :
    ((Nat.primesLE y).erase 2).card.choose r ≤
      ((Ioc X (2*X)).filter fun n : ℕ => n.maxPrimeFac ≤ Y).card := by
  let P := (Nat.primesLE y).erase 2
  let A := P.powersetCard r
  let f (s : Finset ℕ) := ∏ p ∈ s, p
  have info {s : Finset ℕ} (hs : s ∈ A) {p : ℕ} (hp : p ∈ s) :
      p ≠ 2 ∧ p ≤ y ∧ p.Prime := by
    simpa [P, Nat.mem_primesLE] using (mem_powersetCard.mp hs).1 hp
  have aux (s : Finset ℕ) (hs : s ∈ A) : ∃ e : ℕ, f s * 2^e ∈ Ioc X (2*X) := by
    apply pad
    · exact prod_pos fun p hp => (info hs hp).2.2.pos
    · calc
        f s ≤ ∏ _p ∈ s, y := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (info hs hp).2.1
        _ ≤ X := by rw [prod_const, (mem_powersetCard.mp hs).2]; exact hr
  choose! e he using aux
  let g (s : Finset ℕ) := f s * 2^(e s)
  have recover {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : s ∈ A)
      (hd : p ∣ g s) : p = 2 ∨ p ∈ s := by
    rcases hp.dvd_mul.mp hd with h | h
    · obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp (show p ∣ ∏ q ∈ s, q from h)
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq hp (info hs hq).2.2).mp hdq).symm ▸ hq)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have sub {s t : Finset ℕ} (hs : s ∈ A) (ht : t ∈ A) (h : g s = g t) : s ⊆ t := by
    intro p hp
    apply Or.resolve_left (recover (info hs hp).2.2 t ht _) (info hs hp).1
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i => i) hp) _
  rw [← card_powersetCard]
  apply card_le_card_of_injOn g
  · intro s hs
    have hm : g s ∈ Ioc X (2*X) := he s hs
    refine mem_filter.mpr ⟨hm, ?_⟩
    have hp := Nat.prime_maxPrimeFac_of_one_lt _ (hx.trans_lt (mem_Ioc.mp hm).1)
    rcases recover hp s hs Nat.maxPrimeFac_dvd with h | h
    · exact h.le.trans hY
    · exact (info hs h).2.1.trans hy
  · exact fun _ hs _ ht h => Subset.antisymm (sub hs ht h) (sub ht hs h.symm)

private lemma primes (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (h : 20*a*M ≤ 3^a) : M ≤ Nat.primeCounting (3^a) := by
  let n : ℕ := 3^a
  have hn : 1 < n := Nat.one_lt_pow (by omega) (by decide)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp := (div_le_iff₀ (Real.log_pos hn')).mp (Chebyshev.pi_ge n)
  have hl : Real.log n ≤ (a : ℝ)*2 := by
    dsimp [n]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]) (by positivity)
  have hu : Real.log ((n:ℝ)+1) ≤ (a:ℝ)*4 := by
    calc
      _ ≤ Real.log ((n:ℝ)*n) := Real.log_le_log (by positivity) (by
        have : (2:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith)
      _ ≤ _ := by rw [Real.log_mul (by positivity) (by positivity)]; linarith
  change M ≤ n.primeCounting
  by_contra! hh
  have hb : (n.primeCounting : ℝ) < M := by exact_mod_cast hh
  have hc : (20:ℝ)*a*M ≤ n := by exact_mod_cast h
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hd := mul_le_mul hb.le hl (Real.log_pos hn').le (by positivity)
  nlinarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ)<n by positivity)]

private lemma square (d : ℕ) (hd : 4 ≤ d) : d*d ≤ 3^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; nlinarith

private lemma combinations (m r B N : ℕ) (hr : r ≤ N) (hn : 1 ≤ N) (hb : 1 ≤ B)
    (hm : 3*B*N ≤ m+1) : B^r ≤ m.choose r := by
  have h : N*B ≤ m+1-r := by
    have : N ≤ B*N := Nat.le_mul_of_pos_left _ hb
    rw [mul_comm N B]
    rw [mul_assoc] at hm
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  calc
    r.factorial * B^r ≤ N^r * B^r :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hr _))
    _ ≤ (m+1-r)^r := by rw [← mul_pow]; exact Nat.pow_le_pow_left h _
    _ ≤ _ := by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.pow_sub_le_descFactorial _ _

end SmoothCount

open SmoothCount

theorem OMA.solution : OMA.R_Erdos368_erdos_368_upper_bound_R2_H2_R1.H1 := by
  intro j hj
  let c := 8*j+4
  let D := 4 + c*c + 60*c*3^(4*j)
  refine ⟨81^D, ?_⟩
  intro k hk
  let d := Nat.log 81 k
  have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) hk
  have hk1 : 1 ≤ k := le_trans (by exact Nat.one_le_pow _ _ (by decide)) hk
  have hd4 : 4 ≤ d := by unfold D at hd; omega
  have hsq := square d hd4
  have hlow : 3^(4*d) ≤ k := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 81 (by omega)
  have hhigh : k ≤ 3^(4*(d+1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 81) k).le
  let N := k^j
  let a := c*d
  let b := (4*j+3)*d
  let B := 3^b
  let r := N/a
  have ha : 1 ≤ a := by unfold a c; exact Nat.mul_pos (by omega) (by omega)
  have hn : k ≤ N := Nat.le_self_pow (by omega) _
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hrc : c ≤ r := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    calc
      c*a = c*c*d := by unfold a; ring
      _ ≤ d*d := Nat.mul_le_mul_right _ (by unfold D at hd; omega)
      _ ≤ 3^d := hsq
      _ ≤ 3^(4*d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := hlow.trans hn
  have hprime : 3*B*N ≤ Nat.primeCounting (3^a) := by
    apply primes a _ ha (Nat.mul_pos (Nat.mul_pos (by decide) hb) (hk1.trans hn))
    calc
      20*a*(3*B*N) ≤ 20*a*(3*B*(3^(4*(d+1)))^j) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhigh _))
      _ = (60*c*3^(4*j)*d)*3^(b+4*d*j) := by
        unfold a B
        rw [← pow_mul, show 4*(d+1)*j = 4*j+4*d*j by ring, pow_add, pow_add]
        ring
      _ ≤ 3^d * 3^(b+4*d*j) := Nat.mul_le_mul_right _ (le_trans
        (Nat.mul_le_mul_right d (show 60*c*3^(4*j) ≤ d by unfold D at hd; omega)) hsq)
      _ = 3^a := by rw [← pow_add]; congr 1; unfold b a c; ring
  have hy : 3^a ≤ k^(2*j+1) := by
    rw [show a = 4*d*(2*j+1) by unfold a c; ring, pow_mul]
    exact Nat.pow_le_pow_left hlow _
  have hsize : (3^a)^r ≤ 3^(N+1) := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by decide) ((Nat.div_mul_le_self N a).trans (by omega))
  have hcard := SmoothCount.count _ _ _ _ (Nat.one_le_pow _ _ (by decide) : 1 ≤ 3^(N+1)) hy
    (le_trans (show 2 ≤ 3^a from Nat.one_lt_pow (by omega) (by decide)) hy) hsize
  have hchoose : B^r ≤ ((Nat.primesLE (3^a)).erase 2).card.choose r := by
    apply combinations _ _ _ N (Nat.div_le_self _ _) (hk1.trans hn) hb
    rw [← Nat.primesLE_card_eq_primeCounting] at hprime
    have h := pred_card_le_card_erase (s := Nat.primesLE (3^a)) (a := 2)
    omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (hchoose.trans hcard) 2)
  change 3^(N+1) < ((3^b)^r)^2
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hrem : N < (r+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have had : a ≤ r*d := Nat.mul_le_mul_right d hrc
  have hpos : 1 < a := by unfold a c; nlinarith
  rw [show b*(r*2) = r*a + 2*(r*d) by unfold b a c; ring]
  rw [add_mul, one_mul] at hrem
  omega
