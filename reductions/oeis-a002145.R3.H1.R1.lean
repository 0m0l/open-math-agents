import OMAReductions.R_oeis_a002145_R3
import Mathlib.NumberTheory.Chebyshev

-- Reduction oeis-a002145.R3.H1.R1 of step oeis-a002145.R3.H1
-- Credit: @Gallium71

namespace OMA.R_oeis_a002145_R3_H1_R1

open Finset

/-- The finite range for ordered binary odd-prime counts. -/
def H1 : Prop :=
  ∀ e : ℕ, 32768 ≤ e → e < 2^26 → e % 2 = 0 →
    5*e ≤ 2*(e.log2+1)^2 * ((range (e+1)).filter (fun r =>
      r.Prime ∧ r%2=1 ∧ (e-r).Prime ∧ (e-r)%2=1)).card

/-- The quantitative lower tail for binary odd-prime counts at large inputs. -/
def H2 : Prop :=
  ∀ p : ℕ, 2^26 ≤ p → p%2=1 →
    let L := p.log2+1
    16*L * ((Icc (p/32) p).filter (fun e => e%2=0 ∧
      2*L^2 * ((range (e+1)).filter (fun r =>
        r.Prime ∧ r%2=1 ∧ (e-r).Prime ∧ (e-r)%2=1)).card < 5*e)).card ≤ p

theorem odd_prime_count {n p : ℕ} (hn : n ≤ p) :
    n ≤ (p.log2+1) * (((Nat.primesLE n).filter (fun r => r%2=1)).card + 2) := by
  let L := p.log2+1
  let odds := (Nat.primesLE n).filter (fun r => r%2=1)
  have hL : 0 < L := by dsimp [L]; omega
  by_cases hs : n ≤ 2
  · calc
      n ≤ 2 := hs
      _ ≤ L * (odds.card+2) := by nlinarith only [hL, Nat.zero_le odds.card]
  have hn2 : 1 < n := by omega
  have hp0 : p ≠ 0 := by omega
  have hpow : n+1 ≤ 2^L := by
    have h := (Nat.log2_lt hp0).1 (show p.log2 < L by dsimp [L]; omega)
    omega
  have hpowR : (n:ℝ)+1 ≤ (2:ℝ)^L := by exact_mod_cast hpow
  have hnR : (1:ℝ) < n := by exact_mod_cast hn2
  have hlog : Real.log (n:ℝ) ≤ (L:ℝ) * Real.log 2 := by
    have h := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity : 0 < (n:ℝ)))
      (Set.mem_Ioi.mpr (by positivity : 0 < (2:ℝ)^L)) (by linarith : (n:ℝ) ≤ (2:ℝ)^L)
    simpa only [Real.log_pow] using h
  have hlog1 : Real.log ((n:ℝ)+1) ≤ (L:ℝ) * Real.log 2 := by
    have h := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity : 0 < (n:ℝ)+1))
      (Set.mem_Ioi.mpr (by positivity : 0 < (2:ℝ)^L)) hpowR
    simpa only [Real.log_pow] using h
  have hpi := (div_le_iff₀ (Real.log_pos hnR)).mp (Chebyshev.pi_ge n)
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hprime : n ≤ L * (n.primeCounting+1) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ n.primeCounting by positivity)
    have hex : (n:ℝ) * Real.log 2 ≤ ((L:ℝ)*((n.primeCounting:ℝ)+1)) * Real.log 2 := by
      linarith only [hpi, hmul, hlog1]
    exact_mod_cast (le_of_mul_le_mul_right hex hlog2)
  have hpcount : n.primeCounting ≤ odds.card+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE n ⊆ odds ∪ {2} := by
      intro r hr
      obtain ⟨_, hp⟩ := Nat.mem_primesLE.mp hr
      rcases hp.eq_two_or_odd with h | h
      · exact mem_union.mpr (Or.inr (by simp [h]))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr,h⟩))
    exact (card_le_card hsub).trans (by simpa using card_union_le odds ({2}:Finset ℕ))
  exact hprime.trans (Nat.mul_le_mul_left L (by
    change n.primeCounting+1 ≤ odds.card+2
    omega))

theorem log_budget {p : ℕ} (hp : 1048576 < p) : 8192*(p.log2+1) ≤ p := by
  have hg (k : ℕ) (hk : 20 ≤ k) : 8192*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ']; omega
  have hlog : 20 ≤ p.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  exact (hg _ hlog).trans (Nat.log2_self_le (by omega))

theorem sum_prefix_counts (s : Finset ℕ) (Q : ℕ) :
    (∑ n ∈ range Q, (s.filter (fun r => r ≤ n)).card) = ∑ r ∈ s, (Q-r) := by
  calc
    _ = ∑ n ∈ range Q, ∑ r ∈ s, if r ≤ n then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro n _
      rw [card_filter]
    _ = ∑ r ∈ s, ∑ n ∈ range Q, if r ≤ n then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [← card_filter]
      have h : (range Q).filter (fun n => r ≤ n) = Ico r Q := by
        ext n
        simp [and_comm]
      rw [h, Nat.card_Ico]

theorem twice_sum_range (Q : ℕ) : 2*(∑ n ∈ range Q, n)+Q = Q^2 := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [sum_range_succ]; nlinarith only [ih]

theorem mass_of_prefix {p : ℕ} (hp : 1048576 < p) (good : Finset ℕ) (badCount : ℕ)
    (hbad : 16*(p.log2+1)*badCount ≤ p)
    (hprefix : ∀ n < p-p/32,
      ((Nat.primesLE n).filter (fun r => r%2=1)).card ≤
        (good.filter (fun r => r ≤ n)).card + badCount) :
    26*p^2 ≤ 64*(p.log2+1)*(∑ q ∈ good, (p-q)) := by
  let L := p.log2+1
  let Q := p-p/32
  let W := ∑ q ∈ good, (p-q)
  have hQ : Q ≤ p := Nat.sub_le _ _
  have hQlarge : 31*p ≤ 32*Q := by dsimp [Q]; omega
  have hqsq : 961*p^2 ≤ 1024*Q^2 := by
    have h := Nat.pow_le_pow_left hQlarge 2
    norm_num [mul_pow] at h
    exact h
  have hL := log_budget hp
  have hsum : (∑ n ∈ range Q, n) ≤ L*(W+Q*badCount+2*Q) := by
    calc
      _ ≤ ∑ n ∈ range Q, L*((good.filter (fun r => r ≤ n)).card + badCount + 2) := by
        apply sum_le_sum
        intro n hn
        have hnq := mem_range.mp hn
        refine (odd_prime_count (hnq.le.trans hQ)).trans (Nat.mul_le_mul_left _ ?_)
        have := hprefix n hnq
        omega
      _ = L*((∑ n ∈ range Q, (good.filter (fun r => r ≤ n)).card)+Q*badCount+2*Q) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
        simp [Nat.mul_comm]
      _ ≤ L*(W+Q*badCount+2*Q) := by
        rw [sum_prefix_counts]
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        change (∑ r ∈ good, (Q-r)) ≤ ∑ r ∈ good, (p-r)
        exact sum_le_sum fun i _ => Nat.sub_le_sub_right hQ i
  have hcost1 : 16*(L*Q*badCount) ≤ p^2 := by
    calc
      _ = Q*(16*L*badCount) := by ring
      _ ≤ Q*p := Nat.mul_le_mul_left _ hbad
      _ ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_right p hQ
  have hcost2 : 8192*(L*Q) ≤ p^2 := by
    calc
      _ = (8192*L)*Q := by ring
      _ ≤ p*Q := Nat.mul_le_mul_right Q hL
      _ ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_left p hQ
  have hpcompare : 65536*p ≤ p^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right p (by omega : 65536 ≤ p)
  change 26*p^2 ≤ 64*L*W
  nlinarith only [twice_sum_range Q, hsum, hqsq, hcost1, hcost2, hQ, hpcompare, Nat.zero_le (p^2)]

theorem count_transfer (p : ℕ) (hp : 1048576 < p) (hpodd : p%2=1)
    (hbudget :
      let L := p.log2+1
      16*L * ((Icc (p/32) p).filter (fun e => e%2=0 ∧
        2*L^2 * ((range (e+1)).filter (fun r =>
          r.Prime ∧ r%2=1 ∧ (e-r).Prime ∧ (e-r)%2=1)).card < 5*e)).card ≤ p) :
    let triples := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
      t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧ t.1.val%2=1 ∧
      t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
    p^2 / (p.log2+1)^3 < triples.card := by
  let L := p.log2+1
  let Q := p-p/32
  let pairs := fun e => (range (e+1)).filter (fun r =>
    r.Prime ∧ r%2=1 ∧ (e-r).Prime ∧ (e-r)%2=1)
  let first := (Nat.primesLE Q).filter (fun q => q%2=1)
  let missing := fun q => 2*L^2*(pairs (p-q)).card < 5*(p-q)
  let bad := first.filter missing
  let good := first.filter (fun q => ¬ missing q)
  let exc := (Icc (p/32) p).filter (fun e => e%2=0 ∧ 2*L^2*(pairs e).card < 5*e)
  have hbad : bad.card ≤ exc.card := by
    apply card_le_card_of_injOn (fun q => p-q)
    · intro q hq
      obtain ⟨⟨hq, hodd⟩, hmiss⟩ := mem_filter.mp hq |>.imp_left mem_filter.mp
      have hqle := (Nat.mem_primesLE.mp hq).1
      dsimp [Q] at hqle
      change p-q ∈ exc
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hmiss⟩
    · intro a ha b hb h
      have ha' := (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
      have hb' := (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
      dsimp [Q] at ha' hb'
      change p-a = p-b at h
      omega
  have hbudget' : 16*L*bad.card ≤ p := (Nat.mul_le_mul_left _ hbad).trans hbudget
  have hprefix : ∀ n < Q, ((Nat.primesLE n).filter (fun r => r%2=1)).card ≤
      (good.filter (fun r => r ≤ n)).card + bad.card := by
    intro n hn
    have hsub : (Nat.primesLE n).filter (fun r => r%2=1) ⊆
        good.filter (fun r => r ≤ n) ∪ bad := by
      intro q hq
      obtain ⟨hq, hodd⟩ := mem_filter.mp hq
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hq
      have hfirst : q ∈ first :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hn.le, hprime⟩, hodd⟩
      apply mem_union.mpr
      by_cases hmiss : missing q
      · exact Or.inr (mem_filter.mpr ⟨hfirst,hmiss⟩)
      · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hfirst,hmiss⟩,hle⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hmass : 26*p^2 ≤ 64*L*(∑ q ∈ good, (p-q)) :=
    mass_of_prefix hp good bad.card hbudget' hprefix
  let triples := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧ t.1.val%2=1 ∧
    t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  let toFin (n : ℕ) : Fin (p+1) := ⟨n%(p+1), Nat.mod_lt _ (by omega)⟩
  have hval (n : ℕ) (hn : n ≤ p) : (toFin n).val = n := Nat.mod_eq_of_lt (by omega)
  let source := good.sigma (fun q => pairs (p-q))
  have bounds (a : Sigma (fun _ : ℕ => ℕ)) (ha : a ∈ source) :
      a.1 ≤ Q ∧ a.2 ≤ p-a.1 := by
    obtain ⟨hf, hr⟩ := mem_sigma.mp ha
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hf).1).1).1,
      by have := mem_range.mp (mem_filter.mp hr).1; omega⟩
  have htrip : source.card ≤ triples.card := by
    apply card_le_card_of_injOn (fun a => (toFin a.1, toFin a.2, toFin (p-a.1-a.2)))
    · intro a ha
      obtain ⟨hf, hr⟩ := mem_sigma.mp ha
      obtain ⟨hfirst, _⟩ := mem_filter.mp hf
      obtain ⟨hq, hodd⟩ := mem_filter.mp hfirst
      obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hq
      obtain ⟨_, hrp, hrodd, hsp, hsodd⟩ := mem_filter.mp hr
      obtain ⟨hqa, hra⟩ := bounds a ha
      have hqa' : a.1 ≤ p := by dsimp [Q] at hqa; omega
      change (toFin a.1, toFin a.2, toFin (p-a.1-a.2)) ∈ triples
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simp only [hval _ hqa', hval _ (by omega : a.2 ≤ p), hval _ (by omega : p-a.1-a.2 ≤ p)]
      exact ⟨hprime,hrp,hsp,hodd,hrodd,hsodd,by omega⟩
    · intro a ha b hb hab
      obtain ⟨ha1,ha2⟩ := bounds a ha
      obtain ⟨hb1,hb2⟩ := bounds b hb
      have ha1' : a.1 ≤ p := by dsimp [Q] at ha1; omega
      have hb1' : b.1 ≤ p := by dsimp [Q] at hb1; omega
      have e1 := congrArg (fun t : Fin (p+1) × Fin (p+1) × Fin (p+1) => t.1.val) hab
      have e2 := congrArg (fun t : Fin (p+1) × Fin (p+1) × Fin (p+1) => t.2.1.val) hab
      change (toFin a.1).val = (toFin b.1).val at e1
      change (toFin a.2).val = (toFin b.2).val at e2
      rw [hval _ ha1', hval _ hb1'] at e1
      rw [hval _ (by omega : a.2 ≤ p), hval _ (by omega : b.2 ≤ p)] at e2
      exact Sigma.ext e1 (heq_of_eq e2)
  have hweighted : 5*(∑ q ∈ good, (p-q)) ≤ 2*L^2*triples.card := by
    calc
      _ = ∑ q ∈ good, 5*(p-q) := mul_sum ..
      _ ≤ ∑ q ∈ good, 2*L^2*(pairs (p-q)).card := by
        apply sum_le_sum
        intro q hq
        exact Nat.le_of_not_gt (mem_filter.mp hq).2
      _ = 2*L^2*source.card := by rw [← mul_sum, card_sigma]
      _ ≤ _ := Nat.mul_le_mul_left _ htrip
  change p^2 / L^3 < triples.card
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  have hscaled := Nat.mul_le_mul_left (64*L) hweighted
  have hstrict : 128*p^2 < 128*(triples.card*L^3) := by
    calc
      _ < 130*p^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 5*(26*p^2) := by ring
      _ ≤ 5*(64*L*(∑ q ∈ good, (p-q))) := Nat.mul_le_mul_left 5 hmass
      _ = 64*L*(5*(∑ q ∈ good, (p-q))) := by ring
      _ ≤ 64*L*(2*L^2*triples.card) := hscaled
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hstrict

theorem main : H1 → H2 → OMA.R_oeis_a002145_R3.H1 := by
  intro finite tail p _ hmod hp
  apply count_transfer p hp (by omega)
  by_cases hsize : p < 2^26
  · dsimp only
    have hempty : ((Icc (p/32) p).filter (fun e => e%2=0 ∧
        2*(p.log2+1)^2 * ((range (e+1)).filter (fun r =>
          r.Prime ∧ r%2=1 ∧ (e-r).Prime ∧ (e-r)%2=1)).card < 5*e)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he, hpar, hsmall⟩ := mem_filter.mp he
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp he
      have test := finite e (by omega) (hhi.trans_lt hsize) hpar
      have hlog : e.log2 ≤ p.log2 := (Nat.le_log2 (by omega)).mpr
        ((Nat.log2_self_le (by omega : e ≠ 0)).trans hhi)
      have hscale : 2*(e.log2+1)^2 ≤ 2*(p.log2+1)^2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
      exact (not_lt_of_ge (test.trans (Nat.mul_le_mul_right _ hscale))) hsmall
    simp [hempty]
  · exact tail p (by omega) (by omega)

end OMA.R_oeis_a002145_R3_H1_R1
