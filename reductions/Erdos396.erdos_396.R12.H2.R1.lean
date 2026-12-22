import OMAReductions.R_Erdos396_erdos_396_R12

namespace OMA.R_Erdos396_erdos_396_R12_H2_R1

open Finset
open scoped Classical

private def carry (p n : ℕ) : Prop :=
  ∃ j : ℕ, p^(j+1) ≤ 2*(n % p^(j+1))

private noncomputable def survivors (w N d : ℕ) :=
  (range N).filter fun n => w ≤ n ∧ ∀ i < w, ∀ p : ℕ, p.Prime →
    N < p^d → p ∣ n-i → carry p n

private noncomputable def loss (w N d i : ℕ) :=
  (survivors w N d).filter fun n => ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
    N < p^(d+1) ∧ p ∣ n-i ∧ ¬ carry p n

/-- Positive upper density at any fixed finite depth, with no rate in d. -/
def H1 : Prop := ∀ w d : ℕ, 0 < w → 5 ≤ d → ∃ K : ℕ, ∀ L : ℕ,
  ∃ N ≥ L, N ≤ K*(survivors w N d).card

/-- In sufficiently deep bands, a single offset loses at most 1/(4w)
of the previous survivors. The size threshold may depend on the band. -/
def H2 : Prop := ∀ w : ℕ, 0 < w → ∃ D : ℕ, ∀ d ≥ D, ∃ L : ℕ,
  ∀ N ≥ L, ∀ i < w, 4*w*(loss w N d i).card ≤ (survivors w N d).card

/-- The local digit criterion. -/
def H3 : Prop := ∀ p n : ℕ, p.Prime → carry p n → p ∣ n.centralBinom

theorem verified_carry : H3 := by
  rintro p n hp ⟨j,hj⟩
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (p := p) (n := n) (k := n)
      (b := Nat.log p (n+n)+1) hp (Nat.lt_succ_self _)]
  have hh := hj.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  rw [two_mul] at hh hj
  exact (card_pos.mpr ⟨j+1, mem_filter.mpr ⟨mem_Ico.mpr
    ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hh)⟩,hj⟩⟩).ne'
private theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

private theorem step (w N d : ℕ) (hw : 0 < w)
    (h : ∀ i < w, 4*w*(loss w N d i).card ≤ (survivors w N d).card) :
    3*(survivors w N d).card ≤ 4*(survivors w N (d+1)).card := by
  let E := (range w).biUnion (loss w N d)
  have cover : survivors w N d ⊆ survivors w N (d+1) ∪ E := by
    intro n hn
    apply mem_union.mpr
    by_cases he : n ∈ E
    · exact Or.inr he
    left
    obtain ⟨hr,hle,good⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hr,hle,?_⟩
    intro i hi p hp hb hd
    by_cases old : N < p^d
    · exact good i hi p hp old hd
    by_contra bad
    exact he (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
      ⟨hn,p,hp,le_of_not_gt old,hb,hd,bad⟩⟩)
  have cap : 4*E.card ≤ (survivors w N d).card := by
    apply Nat.le_of_mul_le_mul_left _ hw
    calc
      w*(4*E.card) = 4*w*E.card := by ring
      _ ≤ 4*w*(∑ i ∈ range w, (loss w N d i).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range w, 4*w*(loss w N d i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ range w, (survivors w N d).card :=
        sum_le_sum fun i hi => h i (mem_range.mp hi)
      _ = _ := by simp
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

private theorem iterateBands (w D : ℕ) (hw : 0 < w)
    (h : ∀ d ≥ D, ∃ L : ℕ, ∀ N ≥ L, ∀ i < w,
      4*w*(loss w N d i).card ≤ (survivors w N d).card) (t : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, (survivors w N D).card ≤
      2^t*(survivors w N (D+2*t)).card := by
  induction t with
  | zero => exact ⟨0,fun N _ => by simp⟩
  | succ t ih =>
    obtain ⟨L,a⟩ := ih
    obtain ⟨M,b⟩ := h (D+2*t) (by omega)
    obtain ⟨P,c⟩ := h (D+2*t+1) (by omega)
    refine ⟨L+M+P,fun N hn => ?_⟩
    have x := step w N _ hw (b N (by omega))
    have y := step w N _ hw (c N (by omega))
    rw [pow_succ,mul_assoc,show D+2*(t+1)=D+2*t+1+1 by omega]
    exact (a N (by omega)).trans (Nat.mul_le_mul_left _ (by omega))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R12.H2 := by
  intro seed bands localCarry w hw
  obtain ⟨B,hB⟩ := bands w hw
  let D := B+128
  have hD : 128 ≤ D := by unfold D; omega
  obtain ⟨K,hK⟩ := seed w D (by omega) (by omega)
  let t := (14*w+24)*K
  let d := D+2*t
  have hd : 128 ≤ d := by unfold d; omega
  refine ⟨d,by omega,?_⟩
  intro L
  obtain ⟨M,hM⟩ := iterateBands w D hw (fun j hj => hB j (by unfold D at hj; omega)) t
  obtain ⟨N,hn,seedN⟩ := hK (L+M+1)
  refine ⟨N,by omega,?_⟩
  let G := (range N).filter fun n => w ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial w → p ∣ n.centralBinom
  change ((if 128 ≤ d then 14 else 51)*w+24)*N < 32*2^(d-1)*G.card
  rw [if_pos hd]
  have sub : survivors w N d ⊆ G := by
    intro n hn'
    obtain ⟨hr,hle,good⟩ := mem_filter.mp hn'
    refine mem_filter.mpr ⟨hr,hle,?_⟩
    intro p hp hb hit
    obtain ⟨i,hi,hi'⟩ := divisor_offset hp w hit
    exact localCarry p n hp (good i hi p hp hb hi')
  have bound : N ≤ K*(2^t*G.card) :=
    seedN.trans (Nat.mul_le_mul_left K ((hM N (by omega)).trans
      (Nat.mul_le_mul_left _ (card_le_card sub))))
  have pos : 0 < G.card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero,mul_zero] at bound
    omega
  have exp : ∀ k : ℕ, k < 2^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  calc
    _ ≤ (14*w+24)*(K*(2^t*G.card)) := Nat.mul_le_mul_left _ bound
    _ = t*(2^t*G.card) := by unfold t; ring
    _ < 2^t*(2^t*G.card) := Nat.mul_lt_mul_of_pos_right (exp t) (by positivity)
    _ = 2^(t+t)*G.card := by rw [pow_add,mul_assoc]
    _ ≤ 2^(d-1)*G.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by unfold d; omega))
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end OMA.R_Erdos396_erdos_396_R12_H2_R1
