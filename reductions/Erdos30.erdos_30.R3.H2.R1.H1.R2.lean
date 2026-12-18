import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1
import Mathlib

/-!
# Sampling the distribution of short rank differences

Take the first t diagonals of an increasing ruler. If they contain P
distinct distances, the most economical distribution is the initial
segment of length P. At each grid point jt count how many more distances
exceed jt than in that initial segment. For k marks we take 2k samples,
ending at 2kt, and pay at most tP for rounding.

The other contribution comes from both ends of the ruler. Summing the
lengths on one diagonal telescopes, retaining the exact endpoint losses.
The grid estimate is proved below. The remaining hypothesis asks for a
scale near the square root of the rank where these two contributions
cover the shortfall of the initial segment estimate.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R2

open Finset Filter
open scoped Pointwise

/-- A finite packing estimate from sampled tail counts. -/
def H1 : Prop :=
  ∀ (D : Finset ℕ) (t q : ℕ), 0 < t → D.card ≤ q*t →
    (∀ x ∈ D, 1 ≤ x) →
    let P := D.card
    let L := ∑ j ∈ Icc 1 q, ((D.filter (fun x => j*t < x)).card - (P - j*t))
    P*(P+1) + 2*t*L ≤ 2*(∑ x ∈ D, x) + 2*t*P

/-- A lower bound using just two endpoint strips and a grid of distance counts. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ᶠ N : ℕ in atTop,
    ∀ (k : ℕ) (a : ℕ → ℕ), N < k*k →
    (∀ i < k, a i ≤ N) → (∀ i j, i < j → j < k → a i < a j) →
    (∀ i j u v, i < j → j < k → u < v → v < k →
      a j - a i = a v - a u → i = u ∧ j = v) →
    ∃ t : ℕ, 0 < t ∧ t < k ∧ Nat.sqrt k ≤ t ∧ t ≤ 2 * Nat.sqrt k ∧
      let D := (Icc 1 t).biUnion fun d =>
        (range (k-d)).image fun i => a (d+i) - a i
      let P := D.card
      let L := ∑ j ∈ Icc 1 (2*k), ((D.filter (fun x => j*t < x)).card - (P - j*t))
      let E := ∑ d ∈ Icc 1 t, ∑ i ∈ range d, (a i + (N - a (k-d+i)))
      ((t*(t+1)*(k*k) : ℕ) : ℝ) ≤
        ((P*P + 2*(E + t*L) : ℕ) : ℝ) +
          (t : ℝ)*(t+1)*(N : ℝ)^((1:ℝ)/2 + ε)

private lemma tails (S : Finset ℕ) (q t : ℕ) (ht : 0 < t) :
    t * (∑ j ∈ Icc 1 q, (S.filter (fun x => j*t < x)).card) =
      ∑ x ∈ S, t * min q ((x-1)/t) := by
  have count (x : ℕ) :
      (Icc 1 q).filter (fun j => j*t < x) = Icc 1 (min q ((x-1)/t)) := by
    ext j
    simp only [mem_filter, mem_Icc, le_min_iff, Nat.le_div_iff_mul_le ht]
    by_cases hj : 1 ≤ j
    · have := Nat.mul_pos hj ht
      omega
    · omega
  simp only [Finset.card_eq_sum_ones]
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones, count, Nat.card_Icc]
  simp

theorem packing : H1 := by
  intro D t q ht hq hp P L
  let I := Icc 1 P
  have ci : I.card = P := by simp [I]
  have base (j : ℕ) : (I.filter (fun x => j*t < x)).card = P - j*t := by
    have he : I.filter (fun x => j*t < x) = Ioc (j*t) P := by
      ext x
      simp only [I, mem_filter, mem_Icc, mem_Ioc]
      omega
    rw [he, Nat.card_Ioc]
  have hL : L + (∑ j ∈ Icc 1 q, (I.filter (fun x => j*t < x)).card) =
      ∑ j ∈ Icc 1 q, (D.filter (fun x => j*t < x)).card := by
    unfold L
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [base]
    have hsub : D.filter (fun x => ¬ j*t < x) ⊆ Icc 1 (j*t) := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨hp x hx, le_of_not_gt hn⟩
    have hcard := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    have he := card_filter_add_card_filter_not (s := D) (fun x => j*t < x)
    unfold P
    omega
  have he := congrArg (fun n : ℕ => t*n) hL
  rw [mul_add, tails I q t ht, tails D q t ht] at he
  have upper : (∑ x ∈ D, t * min q ((x-1)/t)) ≤ ∑ x ∈ D, x := by
    refine sum_le_sum fun x _ => ?_
    exact (Nat.mul_le_mul_left t (min_le_right _ _)).trans
      ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))
  have lower : (∑ x ∈ I, x) ≤ (∑ x ∈ I, t * min q ((x-1)/t)) + t*P := by
    have hc : t*P = ∑ _x ∈ I, t := by simp [ci, mul_comm]
    rw [hc, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hxp := (mem_Icc.mp hx).2
    have hxt : (x-1)/t ≤ q := by
      apply Nat.div_le_of_le_mul
      exact (Nat.sub_le _ _).trans (hxp.trans (hq.trans_eq (Nat.mul_comm q t)))
    rw [min_eq_right hxt]
    have := Nat.mod_add_div (x-1) t
    have := Nat.mod_lt (x-1) ht
    omega
  have tri : 2 * (∑ x ∈ I, x) = P*(P+1) := by
    suffices ∀ n : ℕ, 2 * (∑ x ∈ Icc 1 n, x) = n*(n+1) from this P
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  rw [mul_assoc 2 t L, mul_assoc 2 t P]
  omega

private lemma diagonal {a : ℕ → ℕ} {d k N : ℕ} (hd : 1 ≤ d) (hk : d ≤ k)
    (ha : ∀ i < k, a i ≤ N) (hm : ∀ i j, i < j → j < k → a i < a j) :
    (∑ i ∈ range (k-d), (a (d+i) - a i)) +
      (∑ i ∈ range d, (a i + (N - a (k-d+i)))) = d*N := by
  have shift : (∑ i ∈ range (k-d), (a (d+i) - a i)) +
      (∑ i ∈ range (k-d), a i) = ∑ i ∈ range (k-d), a (d+i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
    rw [mem_range] at hi
    exact (hm i (d+i) (by omega) (by omega)).le
  have last : (∑ i ∈ range d, (N - a (k-d+i))) +
      (∑ i ∈ range d, a (k-d+i)) = d*N := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range d, N := by
        refine sum_congr rfl fun i hi => Nat.sub_add_cancel (ha _ ?_)
        rw [mem_range] at hi
        omega
      _ = _ := by simp
  have h₁ := sum_range_add a d (k-d)
  have h₂ := sum_range_add a (k-d) d
  rw [Nat.add_sub_of_le hk] at h₁
  rw [Nat.sub_add_cancel hk] at h₂
  rw [sum_add_distrib]
  omega

private lemma account {a : ℕ → ℕ} {k N t : ℕ} (ht : t < k)
    (ha : ∀ i < k, a i ≤ N) (hm : ∀ i j, i < j → j < k → a i < a j)
    (hu : ∀ i j u v, i < j → j < k → u < v → v < k →
      a j - a i = a v - a u → i = u ∧ j = v) :
    let D := (Icc 1 t).biUnion fun d =>
      (range (k-d)).image fun i => a (d+i) - a i
    let E := ∑ d ∈ Icc 1 t, ∑ i ∈ range d, (a i + (N - a (k-d+i)))
    (∀ x ∈ D, 1 ≤ x) ∧ D.card ≤ t*k ∧ 2*((∑ x ∈ D, x) + E) = t*(t+1)*N := by
  intro D E
  let F (d : ℕ) := (range (k-d)).image fun i => a (d+i) - a i
  have dis : (Icc 1 t : Set ℕ).PairwiseDisjoint F := by
    intro d hd e he hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, h⟩ := mem_image.mp hy
    simp only [mem_coe, mem_Icc, mem_range] at hd he hi hj
    obtain ⟨_, _⟩ := hu j (e+j) i (d+i) (by omega) (by omega) (by omega) (by omega) h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, h⟩ := mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hd
    rw [mem_range] at hi
    have := hm i (d+i) (by omega) (by omega)
    omega
  · change ((Icc 1 t).biUnion F).card ≤ _
    rw [card_biUnion dis]
    calc
      _ ≤ ∑ _d ∈ Icc 1 t, k := by
        refine sum_le_sum fun d _ => card_image_le.trans ?_
        rw [card_range]
        omega
      _ = _ := by simp
  · change 2*((∑ x ∈ (Icc 1 t).biUnion F, x) + E) = _
    unfold E
    rw [sum_biUnion dis, ← sum_add_distrib]
    have htri : 2 * (∑ d ∈ Icc 1 t, d) = t*(t+1) := by
      clear * - t
      induction t with
      | zero => simp
      | succ t ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
    rw [← htri, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    rw [mem_Icc] at hd
    unfold F
    rw [sum_image]
    · exact diagonal hd.1 (by omega) ha hm
    · intro i hi j hj he
      simp only [mem_coe, mem_range] at hi hj
      exact (hu i (d+i) j (d+j) (by omega) (by omega) (by omega) (by omega) he).1

private lemma absorb {n k b : ℝ} (hn : 1 ≤ n) (hk : 0 ≤ k) (hb : b ≤ n)
    (h : k*k ≤ n + 2*k + b) : k ≤ 4 * Real.sqrt n := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ n)
  have hs1 : 1 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
  by_contra! hgt
  have hl : 4 < k := by linarith
  nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < k + 4 * Real.sqrt n by linarith)]


private lemma combine {P t k L E N s : ℕ} {b : ℝ} (ht : 0 < t) (bound : P ≤ t*k)
    (pack : P*(P+1) + 2*t*L ≤ 2*s + 2*t*P)
    (eq : 2*(s + E) = t*(t+1)*N)
    (hc : ((t*(t+1)*(k*k) : ℕ) : ℝ) ≤ ((P*P + 2*(E + t*L) : ℕ) : ℝ) +
      (t : ℝ)*(t+1)*b) :
    (k:ℝ)*k ≤ (N:ℝ) + 2*k + b := by
  have aux : P*P + 2*(E + t*L) ≤ t*(t+1)*(N+2*k) := by
    have hmul := Nat.mul_le_mul_left (2*t) bound
    nlinarith only [pack, eq, hmul, Nat.zero_le P, Nat.zero_le (t*k)]
  have aux' : ((P*P + 2*(E + t*L) : ℕ) : ℝ) ≤ ((t*(t+1)*(N+2*k) : ℕ) : ℝ) :=
    Nat.cast_le.mpr aux
  have hh := hc.trans (add_le_add_left aux' _)
  push_cast at hh
  exact le_of_mul_le_mul_left (by linarith only [hh] :
    (t:ℝ)*(t+1)*((k:ℝ)*k) ≤ (t:ℝ)*(t+1)*((N:ℝ)+2*k+b)) (by positivity)

private lemma finish {N k : ℕ} {ε δ : ℝ} (hn' : (1:ℝ) ≤ N) (hu : δ < 1/2)
    (hδε : δ ≤ ε) (hpow : (12:ℝ) ≤ (N:ℝ)^ε)
    (key : (k:ℝ)*k ≤ (N:ℝ) + 2*k + (N:ℝ)^((1:ℝ)/2 + δ)) :
    (k:ℝ)*(k+1)/2 ≤ (N:ℝ)/2 + (N:ℝ)^((1:ℝ)/2 + ε) := by
  let b := (N : ℝ)^((1:ℝ)/2 + δ)
  change (k:ℝ)*k ≤ (N:ℝ) + 2*k + b at key
  have hb : b ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (show 1/2 + δ ≤ 1 by linarith)
  have hk := absorb hn' (Nat.cast_nonneg k) hb key
  have hscale' : 12 * Real.sqrt N ≤ (N:ℝ)^((1:ℝ)/2 + ε) := by
    rw [Real.rpow_add (by linarith : (0:ℝ) < N), ← Real.sqrt_eq_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hb' : b ≤ (N:ℝ)^((1:ℝ)/2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn' (add_le_add_right hδε _)
  linarith only [hk, key, hscale', hb']

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H1 := by
  intro hgrid hscale ε hε
  let δ := min ε (1/4 : ℝ)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hu : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hg : ∀ᶠ n : ℕ in atTop, (12 : ℝ) ≤ (n : ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 12)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hscale δ hd hu).and (hg.and (eventually_ge_atTop 1)))
  refine ⟨M, ?_⟩
  intro N hN A hS hA
  obtain ⟨hs, hpow, hn⟩ := hM N hN
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  let k := A.card
  let e := A.orderIsoOfFin rfl
  let a (i : ℕ) := if h : i < k then (e ⟨i,h⟩ : ℕ) else 0
  have mem (i : ℕ) (hi : i < k) : a i ∈ A := by
    simp only [a, dif_pos hi]
    exact (e ⟨i,hi⟩).2
  have inc (i j : ℕ) (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos hj, dif_pos (hij.trans hj)]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have ub (i : ℕ) (hi : i < k) : a i ≤ N := Nat.le_of_lt_succ (mem_range.mp (hA (mem i hi)))
  have inj (i j : ℕ) (hi : i < k) (hj : j < k) (h : a i = a j) : i = j := by
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((inc i j hlt hj).ne h).elim
    · exact he
    · exact ((inc j i hgt hi).ne h.symm).elim
  have unique : ∀ i j u v, i < j → j < k → u < v → v < k →
      a j - a i = a v - a u → i = u ∧ j = v := by
    intro i j u v hij hj huv hv he
    have hi := hij.trans hj
    have hu' := huv.trans hv
    have hh := Finset.IsSidon.eq_of_tsub hS (mem j hj) (mem i hi) (mem v hv) (mem u hu')
      (inc i j hij hj) (inc u v huv hv) he
    exact ⟨inj i u hi hu' hh.2, inj j v hj hv hh.1⟩
  let b := (N : ℝ)^((1:ℝ)/2 + δ)
  have key : (k:ℝ)*k ≤ (N:ℝ) + 2*k + b := by
    by_cases h : N < k*k
    · obtain ⟨t, ht, htk, _, _, hc⟩ := hs k a h ub inc unique
      let D := (Icc 1 t).biUnion fun d =>
        (range (k-d)).image fun i => a (d+i) - a i
      let P := D.card
      let L := ∑ j ∈ Icc 1 (2*k), ((D.filter (fun x => j*t < x)).card - (P - j*t))
      let E := ∑ d ∈ Icc 1 t, ∑ i ∈ range d, (a i + (N - a (k-d+i)))
      obtain ⟨hp, hp', he⟩ := account htk ub inc unique
      have bound : P ≤ t*k := hp'
      have pack : P*(P+1) + 2*t*L ≤ 2*(∑ x ∈ D, x) + 2*t*P :=
        hgrid D t (2*k) ht (by rw [mul_assoc, mul_comm k t]; omega) hp
      have eq : 2*((∑ x ∈ D, x) + E) = t*(t+1)*N := he
      exact combine (b := b) ht bound pack eq hc
    · have h' : (k:ℝ)*k ≤ N := by exact_mod_cast le_of_not_gt h
      have hb : 0 ≤ b := by unfold b; positivity
      linarith only [h', hb, Nat.cast_nonneg (α := ℝ) k]
  rw [OMA.R_Erdos30_erdos_30_R3_H2_R1.sumset_card_real A hS]
  exact finish hn' hu (min_le_left _ _) hpow key

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R2
