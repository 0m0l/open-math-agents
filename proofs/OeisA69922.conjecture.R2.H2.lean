import OMAReductions.R_OeisA69922_conjecture_R2
import Mathlib

-- Proof of OeisA69922.conjecture.R2.H2
-- Credit: @vubui

/-! Computing the possible higher prime powers from the integer roots of the
right endpoint gives the exact correction to the increase in the lcm. -/

namespace SelfPowerGap
open Finset ArithmeticFunction

theorem gap_after_power {a b d h : ℕ} (hd : 2 ≤ d) (apos : 0<a)
    (size : h^2 ≤ a^d) (above : a^d < b^d) : a^d+h < b^d := by
  obtain ⟨j,rfl⟩ : ∃ j, d=j+2 := ⟨d-2,by omega⟩
  have hh : h ≤ a^(j+1) := by
    have e : j+2 ≤ (j+1)*2 := by omega
    have bigger := Nat.pow_le_pow_right apos e
    rw [pow_mul] at bigger
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    omega
  have ab : a<b := by
    by_contra! bad
    exact above.not_ge (Nat.pow_le_pow_left bad _)
  calc
    a^(j+2)+h ≤ a^(j+2)+a^(j+1) := Nat.add_le_add_left hh _
    _ = a^(j+1)*(a+1) := by ring
    _ < (a+1)^(j+1)*(a+1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
    _ = (a+1)^(j+2) := by ring
    _ ≤ b^(j+2) := Nat.pow_le_pow_left ab _


private def rootExponents (x h : ℕ) : Finset ℕ :=
  (Icc 2 (Nat.log 2 (x+h))).filter fun k =>
    x < (Nat.nthRoot k (x+h))^k ∧ (Nat.nthRoot k (x+h)).Prime

theorem sole_base {x h p k : ℕ} (hx : h^2≤x) (hk : 2≤k) (hp : 0<p)
    (low : x < p^k) (high : p^k≤x+h) : Nat.nthRoot k (x+h)=p := by
  apply Nat.nthRoot_eq_of_le_of_lt high
  have gt : p^k < (p+1)^k := Nat.pow_lt_pow_left (by omega) (by omega)
  have gap := gap_after_power hk hp (hx.trans low.le) gt
  omega

theorem root_correction {x h : ℕ} (hx : h^2≤x) (hy : 0<x+h) :
    ∑ k ∈ rootExponents x h, Real.log (Nat.nthRoot k (x+h) : ℝ) =
      ∑ m ∈ (Ioc x (x+h)).filter (fun m => IsPrimePow m ∧ ¬m.Prime), vonMangoldt m := by
  classical
  let root := fun k => Nat.nthRoot k (x+h)
  have spec {k} (hk : k ∈ rootExponents x h) :
      2≤k ∧ x < (root k)^k ∧ (root k).Prime :=
    ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  apply sum_bij (fun k _ => (root k)^k)
  · intro k hm
    obtain ⟨hk,low,hp⟩ := spec hm
    have pos : 0<k := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,Nat.pow_nthRoot_le (.inl pos.ne')⟩,
      (isPrimePow_nat_iff _).mpr ⟨_,k,hp,pos,rfl⟩, Nat.Prime.not_prime_pow hk⟩
  · intro i hi j hj eqn
    obtain ⟨hi',_,pi⟩ := spec hi
    obtain ⟨hj',_,pj⟩ := spec hj
    exact (pi.pow_inj' pj (by omega) (by omega) eqn).2
  · intro m hm
    obtain ⟨inside,pp,np⟩ := mem_filter.mp hm
    obtain ⟨low,high⟩ := mem_Ioc.mp inside
    obtain ⟨p,k,hp,kpos,rfl⟩ := (isPrimePow_nat_iff m).mp pp
    have hk : 2≤k := by
      by_contra! bad
      have one : k=1 := by omega
      exact np (by simpa [one] using hp)
    have eqn : root k=p := sole_base hx hk hp.pos low high
    refine ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,?provenBound⟩,?predicate⟩,by rw [eqn]⟩
    case provenBound =>
      exact (Nat.le_log_iff_pow_le (by decide) hy.ne').mpr
        ((Nat.pow_le_pow_left hp.two_le _).trans high)
    case predicate =>
      change x < (root k)^k ∧ (root k).Prime
      simpa only [eqn] using And.intro low hp
  · intro k hm
    obtain ⟨hk,_,hp⟩ := spec hm
    change Real.log (root k : ℝ) = vonMangoldt ((root k)^k)
    rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp]


private def correctionProduct (x h : ℕ) : ℕ :=
  ∏ k ∈ rootExponents x h, Nat.nthRoot k (x+h)

theorem prime_iff_lcm {x h : ℕ} (hx : h^2≤x) (hy : 0<x+h) :
    (∃ p ∈ Ioc x (x+h), p.Prime) ↔
    Nat.lcmUpto x * correctionProduct x h < Nat.lcmUpto (x+h) := by
  classical
  let S := Ioc x (x+h)
  have filt : (∑ m ∈ S.filter (fun m => ¬m.Prime), vonMangoldt m) =
      ∑ m ∈ S.filter (fun m => IsPrimePow m ∧ ¬m.Prime), vonMangoldt m := by
    simp only [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases pp : IsPrimePow m
    · simp [pp]
    · simp [pp,vonMangoldt_eq_zero_iff.mpr pp]
  have split := sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt
  rw [filt,← root_correction hx hy] at split
  have positive : (∃ p ∈ S, p.Prime) ↔ 0 < ∑ m ∈ S.filter Nat.Prime, vonMangoldt m := by
    rw [sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)]
    constructor
    · rintro ⟨p,hm,hp⟩
      exact ⟨p,mem_filter.mpr ⟨hm,hp⟩,vonMangoldt_pos_iff.mpr hp.isPrimePow⟩
    · rintro ⟨p,hm,_⟩
      exact ⟨p,mem_filter.mp hm⟩
  have consecutive : Chebyshev.psi x + (∑ m ∈ S, vonMangoldt m) = Chebyshev.psi (x+h : ℕ) := by
    simpa only [Chebyshev.psi,Nat.floor_natCast,S] using sum_Ioc_consecutive vonMangoldt (Nat.zero_le x)
      (Nat.le_add_right x h)
  have basepos {k} (mem : k∈rootExponents x h) : 0<Nat.nthRoot k (x+h) :=
    (mem_filter.mp mem).2.2.pos
  have correctionpos : 0<correctionProduct x h := prod_pos (fun _ hk => basepos hk)
  have logs : Real.log (correctionProduct x h : ℝ) =
      ∑ k ∈ rootExponents x h, Real.log (Nat.nthRoot k (x+h) : ℝ) := by
    rw [correctionProduct,Nat.cast_prod,Real.log_prod]
    intro k hk
    exact_mod_cast (basepos hk).ne'
  have posx : 0<(Nat.lcmUpto x : ℝ) := by exact_mod_cast Nat.lcmUpto_pos x
  have posy : 0<(Nat.lcmUpto (x+h) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (x+h)
  have posr : 0<(correctionProduct x h : ℝ) := by exact_mod_cast correctionpos
  change (∃ p ∈ S, p.Prime) ↔ _
  rw [positive]
  have comparison : Nat.lcmUpto x * correctionProduct x h < Nat.lcmUpto (x+h) ↔
      Real.log ((Nat.lcmUpto x : ℝ)*(correctionProduct x h : ℝ)) <
        Real.log (Nat.lcmUpto (x+h) : ℝ) := by
    rw [Real.log_lt_log_iff (mul_pos posx posr) posy]
    norm_cast
  rw [comparison,Real.log_mul posx.ne' posr.ne',logs,← Chebyshev.psi_eq_log_lcmUpto,
    ← Chebyshev.psi_eq_log_lcmUpto]
  constructor <;> intro hh <;> linarith


end SelfPowerGap

theorem OMA.solution : OMA.R_OeisA69922_conjecture_R2.H2 := by
  intro x h hx hy
  exact SelfPowerGap.prime_iff_lcm hx hy
