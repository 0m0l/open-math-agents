import FormalConjectures.ErdosProblems.«441»
import Mathlib.NumberTheory.Primorial

/-! Chen and Dai's bounded least-common-multiple construction, with a scaled primorial.
Reused from the incumbent proof: the whole construction (aq = 4 * primorial (2d-1), the
sequence bk, k = aq (bk n) - bk n, N = 2 k^2, the n+1 extra elements 2 (k + bk i)), the
congruence argument giving a common prime of k + d and b, the gcd/lcm bound lemma aa, the
disjointness, cardinality and sSup steps, the tower bm with lemma al, the log 12 bound and the
primorial log estimate. Changes: only the needed direction of the construction membership
characterisation is proved, one lcm-of-divisors lemma serves all lcm cases, the tower bound
is chained through le_exp_log, and many steps are merged or closed by nlinarith. -/

open Finset Filter Erdos441 Real

namespace OMA.E441

def aq (d : ℕ) : ℕ := 4 * primorial (2*d-1)

theorem bf (d : ℕ) : 0 < aq d :=
  Nat.mul_pos (by decide) (primorial_pos _)

theorem bg {d : ℕ} (hd : 2 ≤ d) : 4*d ≤ aq d :=
  Nat.mul_le_mul_left _ ((show d ≤ 2*d-1 by omega).trans le_primorial_self)

theorem an {p d : ℕ} (hp : p.Prime) (h : p ≤ 2*d-1) :
    p ∣ aq d :=
  dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _

def bk : ℕ → ℕ
  | 0 => 2
  | n+1 => bk n + aq (bk n)

theorem ar : StrictMono bk :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (bf _)

theorem ba (n : ℕ) : 2 ∣ bk n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 ∣ bk n + aq (bk n)
    exact dvd_add ih (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)

theorem bt (n : ℕ) : 2 ≤ bk n :=
  ar.monotone n.zero_le

def bj (n : ℕ) : ℕ := aq (bk n) - bk n

def bi (n : ℕ) : ℕ := 2 * bj n ^ 2

theorem ao (n : ℕ) : 3*bk n ≤ bj n ∧ bj n + bk n = aq (bk n) := by
  have := bg (bt n)
  unfold bj
  omega

theorem az (n : ℕ) : 0 < bj n := by
  have := (ao n).1
  have := bt n
  omega

theorem au (n : ℕ) : 2 ∣ bj n :=
  Nat.dvd_sub (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) (ba n)

theorem ac {p i n : ℕ} (hp : p.Prime) (hpi : p ≤ 2*bk i-1) (hin : i ≤ n) :
    bk n ≡ bk i [MOD p] := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n h hmod =>
    have := ar.monotone h
    simpa [bk] using hmod.add (Nat.modEq_zero_iff_dvd.2 (an hp (show p ≤ 2*bk n-1 by omega)))

theorem ai {p i n : ℕ} (hp : p.Prime) (hpi : p ≤ 2*bk i-1) (hin : i ≤ n) :
    p ∣ bj n + bk i := by
  have := ar.monotone hin
  rw [← Nat.modEq_zero_iff_dvd]
  exact ((ac hp hpi hin).add_left _).symm.trans
    (Nat.modEq_zero_iff_dvd.2 ((ao n).2 ▸ an hp (by omega)))

theorem aa {a b D N : ℕ} (ha : 0 < a) (hDa : D ∣ a) (hDb : D ∣ b)
    (hprod : a*b ≤ D*N) (hD : 0 < D) : a.lcm b ≤ N := by
  have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) (Nat.dvd_gcd hDa hDb)
  have := Nat.gcd_mul_lcm a b
  nlinarith [Nat.mul_le_mul_right (a.lcm b) h]

theorem af {k a : ℕ} (h : a ∈ erdosConstruction (2*k^2)) :
    ∃ b, 1 ≤ b ∧ b ≤ k ∧ a ∣ 2*b := by
  simp only [erdosConstruction, mem_filter, mem_Icc] at h
  rcases h with ⟨⟨ha,_⟩,h | ⟨⟨b,rfl⟩,h⟩⟩
  · exact ⟨a,ha,by nlinarith,dvd_mul_left _ _⟩
  · exact ⟨b,by omega,by nlinarith,dvd_rfl⟩

theorem ad {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) (ha : a ∣ 2*u) (hb : b ∣ 2*v) :
    a.lcm b ≤ 2*u.lcm v := by
  rw [← Nat.lcm_mul_left]
  exact Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (lcm_dvd_lcm ha hb)

theorem bb {n a b : ℕ}
    (ha : a ∈ erdosConstruction (bi n))
    (hb : b ∈ erdosConstruction (bi n)) :
    a.lcm b ≤ bi n := by
  obtain ⟨u,hu0,hu,hua⟩ := af ha
  obtain ⟨v,hv0,hv,hvb⟩ := af hb
  apply (ad hu0 hv0 hua hvb).trans
  exact Nat.mul_le_mul_left 2 ((Nat.lcm_le_mul (by omega) (by omega)).trans (by nlinarith))

theorem ay {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (2*(bj n+bk i)).lcm (2*(bj n+bk j)) ≤ bi n := by
  rw [bi,Nat.lcm_mul_left]
  apply Nat.mul_le_mul_left
  have h₁ := ar.monotone hi
  have h₂ := ar.monotone hj
  have h3 := (ao n).1
  refine aa (D := 2) (by have := az n; omega)
    (dvd_add (au n) (ba i)) (dvd_add (au n) (ba j)) ?_ (by decide)
  nlinarith [Nat.mul_le_mul h₁ h₂]

theorem aw {n i a : ℕ} (hi : i ≤ n)
    (ha : a ∈ erdosConstruction (bi n)) :
    (2*(bj n+bk i)).lcm a ≤ bi n := by
  obtain ⟨b,hb,hbk,hab⟩ := af ha
  apply (ad (by have := az n; omega) hb dvd_rfl hab).trans
  apply Nat.mul_le_mul_left
  have := bt i
  have := (Nat.mul_le_mul_left 3 (ar.monotone hi)).trans (ao n).1
  by_cases h : b+bk i ≤ bj n
  · apply (Nat.lcm_le_mul (by omega) (by omega)).trans
    nlinarith [Nat.mul_le_mul_left (bj n+bk i) h]
  · obtain ⟨p,hp,hdiv⟩ := (bj n+bk i-b).exists_prime_and_dvd (by omega)
    have := Nat.le_of_dvd (by omega) hdiv
    have hp₁ := ai hp (by omega) hi
    have h := Nat.dvd_sub hp₁ hdiv
    rw [show bj n+bk i-(bj n+bk i-b)=b by omega] at h
    refine aa (by omega) hp₁ h ?_ hp.pos
    nlinarith [Nat.mul_le_mul (show bj n+bk i ≤ 2*bj n by omega) hbk, Nat.mul_le_mul_right (bj n^2) hp.two_le]

def bl (n : ℕ) : Finset ℕ :=
  (range (n+1)).image (fun i => 2*(bj n+bk i))

theorem ax (n : ℕ) : (bl n).card = n+1 := by
  rw [bl, card_image_of_injective _ fun i j (h : 2*(bj n+bk i) = 2*(bj n+bk j)) =>
    ar.injective (by omega), card_range]

theorem aj (n : ℕ) : Disjoint (erdosConstruction (bi n)) (bl n) := by
  refine disjoint_left.mpr fun a ha hx => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,hb,h⟩ := af ha
  have := Nat.le_of_dvd (by omega) h
  have := bt i
  omega

theorem ak {n a : ℕ} (ha : a ∈ bl n) : a ∈ Icc 1 (bi n) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hin : i ≤ n := by have := mem_range.mp hi; omega
  have hd := ar.monotone hin
  have hk := (ao n).1
  have := bt n
  rw [mem_Icc,bi]
  constructor <;> nlinarith

theorem ah (n : ℕ) :
    (erdosConstruction (bi n)).card + (n+1) ≤ g (bi n) := by
  unfold g
  apply le_csSup ⟨bi n, by rintro k ⟨S,hS,_,rfl⟩; simpa using card_le_card hS⟩
  refine ⟨erdosConstruction (bi n) ∪ bl n, ?_, ?_, by rw [card_union_of_disjoint (aj n), ax]⟩
  · intro a ha
    rcases mem_union.mp ha with h | h
    exacts [(mem_filter.mp h).1, ak h]
  · intro a ha b hb
    simp only [bl, mem_union, mem_image, mem_range] at ha hb
    rcases ha with ha | ⟨i,hi,rfl⟩ <;> rcases hb with hb | ⟨j,hj,rfl⟩
    · exact bb ha hb
    · rw [Nat.lcm_comm]
      exact aw (by omega) ha
    · exact aw (by omega) hb
    · exact ay (by omega) (by omega)

noncomputable def bm : ℕ → ℝ
  | 0 => 1
  | n+1 => exp (bm n)

theorem al {x : ℝ} {h : ℕ} (hx : x ≤ bm h) :
    ∃ k ≤ h, log^[k] x ≤ 1 := by
  induction h generalizing x with
  | zero => exact ⟨0,le_rfl,hx⟩
  | succ h ih =>
    by_cases xle : x ≤ 1
    · exact ⟨0,by omega,xle⟩
    obtain ⟨k,hk,hw⟩ := ih ((log_le_iff_le_exp (by linarith)).mpr hx)
    exact ⟨k+1,by omega,by rwa [Function.iterate_succ_apply]⟩

theorem be (d : ℕ) (hd : 2 ≤ d) : log (aq d) ≤ 4*d*log 2 := by
  have h : aq d ≤ 2^(4*d) := calc
    aq d ≤ 4*4^(2*d-1) := Nat.mul_le_mul_left 4 (primorial_le_four_pow _)
    _ = 2^(4*d) := by rw [← pow_succ', show 4*d = 2*(2*d-1+1) by omega, pow_mul]; norm_num
  have := log_le_log (by exact_mod_cast bf d) (show (aq d:ℝ) ≤ 2^(4*d) by exact_mod_cast h)
  rw [log_pow] at this
  push_cast at this
  linarith

theorem ap : log 12 < 2.6 := by
  rw [show (12 : ℝ) = 8*(3/2) by norm_num,log_mul (by norm_num) (by norm_num),
    show (8 : ℝ)=2^3 by norm_num, log_pow]
  have h := log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
  linarith only [log_two_lt_d9,h]

theorem ag (n : ℕ) : log (6*bk (n+1)) ≤ 6*bk n := by
  have hd := bt n
  have := bt (n+1)
  have h := log_le_log (by positivity) (show (6*bk (n+1):ℝ) ≤ 12*aq (bk n) by
    exact_mod_cast (show 6*bk (n+1) ≤ 12*aq (bk n) by
      have := bg hd
      change 6*(bk n+aq (bk n)) ≤ _
      omega))
  rw [log_mul (x := 12) (by norm_num) (by exact_mod_cast (bf _).ne')] at h
  have := be _ hd
  have : (2:ℝ) ≤ bk n := by exact_mod_cast hd
  nlinarith [ap, log_two_lt_d9]

theorem ab (n : ℕ) : log (6*bk n) ≤ bm (n+1) := by
  induction n with
  | zero =>
    norm_num [bk,bm]
    linarith [ap, exp_one_gt_d9]
  | succ n ih => exact (ag n).trans ((le_exp_log _).trans (exp_le_exp.2 ih))

theorem bd (n : ℕ) : log (bi n) ≤ 6*bk n := by
  have hn := bt n
  have hk : 0 < (bj n : ℝ) := by exact_mod_cast az n
  have h := (log_le_log hk (show (bj n:ℝ) ≤ aq (bk n) by
    exact_mod_cast Nat.sub_le _ _)).trans (be _ hn)
  have : (2:ℝ) ≤ bk n := by exact_mod_cast hn
  unfold bi
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  nlinarith [log_two_lt_d9]

theorem am (n : ℕ) : iteratedLog (bi n) ≤ n+3 := by
  obtain ⟨k,hk,hw⟩ := al (h := n+3) ((le_exp_log _).trans (exp_le_exp.2
    ((bd n).trans ((le_exp_log _).trans (exp_le_exp.2 (ab n))))))
  exact (Nat.sInf_le hw).trans hk

end OMA.E441

open OMA.E441

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.chen_dai_infinitely_often :=
  frequently_atTop.2 fun N => ⟨bi N, by
    have := (ao N).1
    have : N ≤ bk N := ar.id_le N
    unfold bi
    nlinarith, by
    have := ah N
    have := am N
    omega⟩
