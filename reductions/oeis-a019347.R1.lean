import OMAStatements.S_oeis_a019347

/-!
Finite-obstruction reduction of Artin's primitive-root conjecture for 20.
H1 is the fixed finite Chebotarev density, including the 2/5 entanglement.
H2 is the uniform tail bound on large prime divisors of the order index, the
substantive analytic open ingredient in the Hooley method. The infinite product
is proved summable in logarithm and positive; the exact count inequalities and
squeeze are established below. See Lenstra, Moree and Stevenhagen, Character sums
for primitive root densities (arXiv:1112.4816), and Hooley (1967, conditional on GRH).
For squarefree d with 10|d the Kummer field degree is d φ(d)/2 instead of d φ(d),
so inclusion-exclusion multiplies the ordinary product by 20/19 once both primes
2 and 5 are included. This reduction does not assert the GRH tail or full result.
-/
namespace OMA.R_oeis_a019347_R1
open OMA.S_oeis_a019347 Filter Finset
open scoped Topology

/-- Fixed finite prime-index-obstruction densities; Chebotarev for the finite Kummer
compositum, with entanglement already accounted for. -/
def H1 : Prop := by
  classical
  exact ∀ s : Finset {q : ℕ // q.Prime}, (⟨2,by decide⟩ : {q : ℕ // q.Prime}) ∈ s →
    (⟨5,by decide⟩ : {q : ℕ // q.Prime}) ∈ s →
    Tendsto (fun N : ℕ => (((Finset.range (N+1)).filter fun p => p.Prime ∧
      0 < orderOf (20 : ZMod p) ∧ ∀ q ∈ s, ¬ q.val ∣ (p-1)/orderOf (20 : ZMod p)).card : ℝ) /
      (primePi N : ℝ)) atTop
      (𝓝 ((20/19 : ℝ) * ∏ q ∈ s, (1-1/((q.val : ℝ)*((q.val : ℝ)-1)))))

/-- The analytic large-index obstruction tail: after excluding a suitably large finite
set of prime factors, the remaining obstruction has arbitrarily small upper density. -/
def H2 : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ s : Finset {q : ℕ // q.Prime}, ∀ᶠ N : ℕ in atTop,
    (((Finset.range (N+1)).filter fun p => p.Prime ∧ 0 < orderOf (20 : ZMod p) ∧
      ∃ q : {q : ℕ // q.Prime}, q ∉ s ∧ q.val ∣ (p-1)/orderOf (20 : ZMod p)).card : ℝ) /
      (primePi N : ℝ) < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019347.main := by
  intro h1 h2
  classical
  let Pr := {p : ℕ // Nat.Prime p}
  let order (p : ℕ) : ℕ := orderOf (20 : ZMod p)
  let ind (p : ℕ) : ℕ := (p-1)/order p
  let factor (p : Pr) : ℝ := 1-1/((p.val:ℝ)*((p.val:ℝ)-1))

  have factor_pos (p : Pr) : 0 < factor p := by
    have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hden : 0 < (p.val:ℝ)*((p.val:ℝ)-1) := mul_pos (by linarith) (by linarith)
    have hbig : 1 < (p.val:ℝ)*((p.val:ℝ)-1) := by nlinarith
    have h : 1 / ((p.val:ℝ)*((p.val:ℝ)-1)) < 1 := (div_lt_iff₀ hden).mpr (by simpa using hbig)
    dsimp [factor]
    linarith

  have factor_summable : Summable (fun p : Pr => -(1/((p.val:ℝ)*((p.val:ℝ)-1)))) := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    have hs' := (hs.mul_left 2).comp_injective (i:=fun p : Pr => p.val) Subtype.val_injective
    apply hs'.of_norm_bounded
    intro p
    have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hden : 0 < (p.val:ℝ)*((p.val:ℝ)-1) := mul_pos (by linarith) (by linarith)
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hpos : 0 < (p.val:ℝ)^2 := by positivity
    dsimp [Function.comp_def]
    rw [show 2*(1/(p.val:ℝ)^2) = 2/(p.val:ℝ)^2 by ring]
    rw [div_le_div_iff₀ hden hpos]
    nlinarith

  have factor_multipliable : Multipliable factor := by
    have h := Real.multipliable_one_add_of_summable factor_summable
    exact h.congr (fun p => by unfold factor; ring)

  have artin_pos : 0 < artinConst := by
    have hlog : Summable (fun p : Pr => Real.log (factor p)) := by
      simpa [factor,sub_eq_add_neg] using Real.summable_log_one_add_of_summable factor_summable
    have ht := Real.rexp_tsum_eq_tprod factor_pos hlog
    change 0 < ∏' p, factor p
    rw [←ht]
    positivity

  have order_dvd {p : ℕ} (hp : p.Prime) (ho : 0 < order p) : order p ∣ p-1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hz : (20 : ZMod p) ≠ 0 := by
      intro h
      dsimp [order] at ho
      rw [h,orderOf_zero] at ho
      omega
    exact ZMod.orderOf_dvd_card_sub_one hz

  have index_one_iff {p : ℕ} (hp : p.Prime) (ho : 0 < order p) : ind p = 1 ↔ order p=p-1 := by
    have hd := order_dvd hp ho
    have he := Nat.div_mul_cancel hd
    change (p-1)/order p=1 ↔ _
    constructor
    · intro h
      rw [h,one_mul] at he
      exact he
    · intro h
      rw [h,Nat.div_self (by have := hp.two_le; omega)]

  have index_pos {p : ℕ} (hp : p.Prime) (ho : 0 < order p) : 0 < ind p := by
    have hd := order_dvd hp ho
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) hd
    exact Nat.div_pos hle ho

  let goodSet (N : ℕ) : Finset ℕ := by
    classical
    exact (range (N+1)).filter fun p => p.Prime ∧ order p = p-1
  let small (s : Finset Pr) (N : ℕ) : Finset ℕ := by
    classical
    exact (range (N+1)).filter fun p => p.Prime ∧ 0<order p ∧ ∀ q ∈ s, ¬ q.val ∣ ind p
  let tail (s : Finset Pr) (N : ℕ) : Finset ℕ := by
    classical
    exact (range (N+1)).filter fun p => p.Prime ∧ 0<order p ∧ ∃ q : Pr, q∉s ∧ q.val ∣ ind p

  have good_subset_small (s : Finset Pr) (N : ℕ) : goodSet N ⊆ small s N := by
    classical
    intro p hp
    obtain ⟨hmem,hp,ho⟩ := Finset.mem_filter.mp hp
    have hpos : 0<order p := by rw [ho]; have := hp.two_le; omega
    have hi := (index_one_iff hp hpos).mpr ho
    refine Finset.mem_filter.mpr ⟨hmem,hp,hpos,?_⟩
    intro q hq hdiv
    rw [hi] at hdiv
    exact q.property.ne_one (Nat.dvd_one.mp hdiv)

  have small_subset_union (s : Finset Pr) (N : ℕ) : small s N ⊆ goodSet N ∪ tail s N := by
    classical
    intro p hp
    obtain ⟨hm,hp,ho,hs⟩ := Finset.mem_filter.mp hp
    by_cases hr : order p=p-1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm,hp,hr⟩))
    · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (fun h => hr ((index_one_iff hp ho).mp h))
      let q' : Pr := ⟨q,hq⟩
      have hnot : q' ∉ s := fun h => hs q' h hd
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm,hp,ho,⟨q',hnot,hd⟩⟩))

  have tail_anti {s t : Finset Pr} (h : s⊆t) (N : ℕ) : tail t N ⊆ tail s N := by
    classical
    intro p hp
    obtain ⟨hm,hp,ho,q,hnot,hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,hp,ho,q,fun hh => hnot (h hh),hd⟩

  let smallDensity (s : Finset Pr) (N : ℕ) : ℝ := (small s N).card / (primePi N : ℝ)
  let tailDensity (s : Finset Pr) (N : ℕ) : ℝ := (tail s N).card / (primePi N : ℝ)
  let goodDensity (N : ℕ) : ℝ := (countPrimRoot20 N : ℝ)/(primePi N : ℝ)
  let coeff (s : Finset Pr) : ℝ := (20/19:ℝ)*∏ q∈s, factor q

  have small_bounds (s : Finset Pr) (N : ℕ) : goodDensity N ≤ smallDensity s N ∧ smallDensity s N ≤ goodDensity N+tailDensity s N := by
    have h1 := Finset.card_le_card (good_subset_small s N)
    have h2 := (Finset.card_le_card (small_subset_union s N)).trans (Finset.card_union_le _ _)
    have hG : (goodSet N).card = countPrimRoot20 N := rfl
    rw [hG] at h1 h2
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    · unfold smallDensity goodDensity tailDensity
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)

  have tail_density_anti {s t : Finset Pr} (h : s⊆t) (N : ℕ) : tailDensity t N ≤ tailDensity s N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (tail_anti h N)) (by positivity)

  let p2 : Pr := ⟨2,by decide⟩
  let p5 : Pr := ⟨5,by decide⟩

  have conditional
      (h1 : ∀ s : Finset Pr, p2∈s → p5∈s → Tendsto (smallDensity s) atTop (𝓝 (coeff s)))
      (h2 : ∀ ε : ℝ, 0<ε → ∃ s : Finset Pr, ∀ᶠ N : ℕ in atTop, tailDensity s N < ε) :
      Tendsto goodDensity atTop (𝓝 ((20/19:ℝ)*artinConst)) := by
    classical
    have hp : Tendsto coeff atTop (𝓝 ((20/19:ℝ)*artinConst)) := by
      have h : Tendsto (fun s : Finset Pr => ∏ q∈s, factor q) atTop (𝓝 artinConst) := factor_multipliable.hasProd
      exact h.const_mul _
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      let ε := ((20/19:ℝ)*artinConst-a)/3
      have he : 0<ε := by dsimp [ε]; linarith
      obtain ⟨s0,hs0⟩ := eventually_atTop.1 ((tendsto_order.1 hp).1 ((20/19:ℝ)*artinConst-ε) (by linarith))
      obtain ⟨t,ht⟩ := h2 ε he
      let s := s0 ∪ t ∪ {p2,p5}
      have hs : s0⊆s := by dsimp [s]; exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
      have ht' : t⊆s := by dsimp [s]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hc := hs0 s hs
      have hc' : (20/19:ℝ)*artinConst-2*ε < coeff s := by linarith
      have hlim := h1 s (by simp [s]) (by simp [s])
      filter_upwards [((tendsto_order.1 hlim).1 _ hc'),ht] with N hN hN'
      have hb := (small_bounds s N).2
      have htail := tail_density_anti ht' N
      dsimp [ε] at *
      linarith
    · intro a ha
      obtain ⟨s0,hs0⟩ := eventually_atTop.1 ((tendsto_order.1 hp).2 a ha)
      let s := s0 ∪ {p2,p5}
      have hs : s0⊆s := Finset.subset_union_left
      have hlim := h1 s (by simp [s]) (by simp [s])
      filter_upwards [((tendsto_order.1 hlim).2 a (hs0 s hs))] with N hN
      exact lt_of_le_of_lt (small_bounds s N).1 hN

  have conditional_main
      (h1 : ∀ s : Finset Pr, p2∈s → p5∈s → Tendsto (smallDensity s) atTop (𝓝 (coeff s)))
      (h2 : ∀ ε : ℝ, 0<ε → ∃ s : Finset Pr, ∀ᶠ N : ℕ in atTop, tailDensity s N < ε) :
      Tendsto (fun N : ℕ => (countPrimRoot20 N : ℝ)/((20/19:ℝ)*artinConst*(primePi N : ℝ))) atTop (𝓝 1) := by
    have h := (conditional h1 h2).div_const ((20/19:ℝ)*artinConst)
    have hne : (20/19:ℝ)*artinConst ≠ 0 := (mul_pos (by norm_num) artin_pos).ne'
    rw [div_self hne] at h
    convert h using 1
    funext N
    simp [goodDensity,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

  have index_dvd_iff {p q : ℕ} (hp : p.Prime) (ho : 0<order p) (hq : 0<q) :
      q ∣ ind p ↔ q ∣ p-1 ∧ (20:ZMod p)^((p-1)/q) = 1 := by
    have hi : ind p * order p = p-1 := Nat.div_mul_cancel (order_dvd hp ho)
    constructor
    · rintro ⟨k,hk⟩
      have he : p-1 = q*(k*order p) := by rw [←hi,hk]; ring
      refine ⟨⟨_,he⟩,?_⟩
      rw [he,Nat.mul_div_cancel_left _ hq,pow_mul]
      have hpow : (20:ZMod p)^(order p)=1 := pow_orderOf_eq_one _
      rw [←pow_mul,mul_comm k (order p)]
      rw [pow_mul,hpow,one_pow]
    · rintro ⟨hd,hpow⟩
      obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one hpow
      have he : ((p-1)/q)*q=p-1 := Nat.div_mul_cancel hd
      change (p-1)/q = order p*k at hk
      rw [hk] at he
      refine ⟨k,?_⟩
      apply Nat.eq_of_mul_eq_mul_right ho
      rw [hi,←he]
      ring
  exact conditional_main h1 h2
end OMA.R_oeis_a019347_R1
