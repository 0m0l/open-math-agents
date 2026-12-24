import OMAReductions.R_oeis_a050472_R1

-- Reduction oeis-a050472.R1.H2.R1 of step oeis-a050472.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a050472_R1_H2_R1


open OMA.S_oeis_a050472 Finset

-- Separate pair counts and their correlation. The loss t is allowed in each.
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let A := (Icc 3 (t^6)).filter fun k => (4*k+1).Prime ∧ (3*k+2).Prime
    let B := (Icc 3 (t^6)).filter fun k => (2*k+1).Prime ∧ (12*k+5).Prime
    t^11 ≤ A.card * B.card

def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let A := (Icc 3 (t^6)).filter fun k => (4*k+1).Prime ∧ (3*k+2).Prime
    let B := (Icc 3 (t^6)).filter fun k => (2*k+1).Prime ∧ (12*k+5).Prime
    A.card * B.card ≤ t^7 * (A ∩ B).card

lemma tuple_solution {k : ℕ} (hk : 3 ≤ k)
    (hp : (4*k+1).Prime) (hq : (3*k+2).Prime)
    (hr : (2*k+1).Prime) (hs : (12*k+5).Prime) :
    P (2*((4*k+1)*(3*k+2))) := by
  have eq : 2*((4*k+1)*(3*k+2))+1 = (2*k+1)*(12*k+5) := by ring
  refine ⟨by apply Nat.succ_le_of_lt; positivity, ?_⟩
  have h2 := ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  rw [eq,Nat.totient_mul h2,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr (by omega)),
    Nat.totient_mul ((Nat.coprime_primes hr hs).mpr (by omega)),
    Nat.totient_prime hp,Nat.totient_prime hq,Nat.totient_prime hr,Nat.totient_prime hs,
    Nat.totient_prime Nat.prime_two,show 3*k+2-1 = 3*k+1 by omega,
    show 12*k+5-1 = 12*k+4 by omega]
  simp only [Nat.add_sub_cancel]
  ring

lemma scale (n : ℕ) (hn : 1 ≤ n) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ 0 < t ∧ n ≤ t^4 ∧ t^4 ≤ (T+2)^4*n := by
  have ex : ∃ k : ℕ, n ≤ k^4 := ⟨n, Nat.le_self_pow (by decide) _⟩
  let k := Nat.find ex
  have hk : n ≤ k^4 := Nat.find_spec ex
  have kp : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hk
    omega
  refine ⟨T+k,by omega,by omega,hk.trans (Nat.pow_le_pow_left (by omega) 4),?_⟩
  by_cases e : k = 1
  · rw [e]
    exact (Nat.pow_le_pow_left (by omega : T+1 ≤ T+2) 4).trans (Nat.le_mul_of_pos_right _ hn)
  have less : (k-1)^4 < n := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have ub : T+k ≤ (T+2)*(k-1) := by
    have hh : 1 ≤ k-1 := by omega
    rw [add_mul]
    have := Nat.mul_le_mul_left T hh
    omega
  exact (Nat.pow_le_pow_left ub 4).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ less.le)

theorem main : H1 → H2 → OMA.R_oeis_a050472_R1.H2 := by
  classical
  rintro ⟨U,hU⟩ ⟨V,hV⟩
  let T := max U V
  refine ⟨((50*(T+2)^12 : ℕ) : ℝ), ?_⟩
  intro n hn
  obtain ⟨t,ht,htp,lo,hi⟩ := scale n hn T
  let A := (Icc 3 (t^6)).filter fun k => (4*k+1).Prime ∧ (3*k+2).Prime
  let B := (Icc 3 (t^6)).filter fun k => (2*k+1).Prime ∧ (12*k+5).Prime
  have many : n ≤ (A ∩ B).card := by
    apply lo.trans
    apply le_of_mul_le_mul_left _ (show 0 < t^7 by positivity)
    rw [← pow_add]
    exact (hU t ((le_max_left U V).trans ht)).trans (hV t ((le_max_right U V).trans ht))
  have cnt : (A ∩ B).card ≤ Nat.count P (50*t^12+1) := by
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card_of_injOn (fun k : ℕ => 2*((4*k+1)*(3*k+2)))
    · intro k hk
      obtain ⟨ha,hb⟩ := mem_inter.mp hk
      obtain ⟨hk',hp,hq⟩ := mem_filter.mp ha
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk'
      obtain ⟨_,hr,hs⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), tuple_solution hl hp hq hr hs⟩
      calc
        _ ≤ 2*((5*t^6)*(5*t^6)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = _ := by ring
    · intro k _ l _ h
      by_contra ne
      rcases lt_or_gt_of_ne ne with hl|hl <;> nlinarith [Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)]
  have h := Nat.nth_lt_of_lt_count (p := P) (show n-1 < Nat.count P (50*t^12+1) by omega)
  have hfinal : Nat.nth P (n-1) ≤ 50*(T+2)^12*n^3 := by
    calc
      _ ≤ 50*t^12 := by omega
      _ = 50*(t^4)^3 := by ring
      _ ≤ 50*((T+2)^4*n)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 3)
      _ = _ := by ring
  exact_mod_cast hfinal

end OMA.R_oeis_a050472_R1_H2_R1
