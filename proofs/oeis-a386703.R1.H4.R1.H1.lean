import OMAReductions.R_oeis_a386703_R1_H4_R1

-- Credit: connoranderson for the integral partition convolutions and the
-- carry and row lemmas from oeis-a386703.R1.H3.R1 (commit cf01bc1bb460).
-- Here the packed coefficients are computed by Newton inversion in Lean.

namespace A386Series
open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a386703

theorem prod_eq_one :
    (PowerSeries.mk fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (PowerSeries.mk fun n => (p n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted, p] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i+1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one


theorem expanded_product :
    (PowerSeries.mk fun n => (q n : ℤ)) * pentagonalSeries ℤ =
      (pentagonalSeries ℤ).expand 2 (by decide) := by
  let e := PowerSeries.expand (R := ℤ) 2 (by decide)
  have cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
    intro d
    change Filter.Tendsto (fun z : ℤ⟦X⟧ => (z.expand 2 (by decide)).coeff d) _
      (nhds ((x.expand 2 (by decide)).coeff d))
    simp only [PowerSeries.coeff_expand]
    split
    · exact (continuous_coeff ℤ _).continuousAt
    · exact tendsto_const_nhds
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  simp_rw [Nat.Partition.countRestricted_two] at hp
  have he := hasProd_one_sub_X_pow ℤ
  have prod := hp.mul he
  have exp := he.map e.toMonoidHom cont
  apply prod.unique
  apply exp.congr_fun
  intro i
  change (∑ j ∈ range 2, (X : ℤ⟦X⟧)^((i+1)*j)) * (1-X^(i+1)) =
    e (1 - X^(i+1))
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,pow_zero,mul_one,
    e,map_sub,map_one,map_pow,expand_X]
  ring

theorem p_convolution (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (p ij.1 : ℤ) * (pentagonalSeries ℤ).coeff ij.2) =
      (if n = 0 then 1 else 0) := by
  have h := congrArg (fun f : ℤ⟦X⟧ => f.coeff n) prod_eq_one
  simpa only [coeff_mul,coeff_mk,coeff_one] using h

theorem q_convolution (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (q ij.1 : ℤ) * (pentagonalSeries ℤ).coeff ij.2) =
      (if n % 2 = 0 then (pentagonalSeries ℤ).coeff (n/2) else 0) := by
  have h := congrArg (fun f : ℤ⟦X⟧ => f.coeff n) expanded_product
  simpa only [coeff_mul,coeff_mk,coeff_expand,Nat.dvd_iff_mod_eq_zero] using h

end A386Series
open Filter Finset PowerSeries PowerSeries.WithPiTopology
open OMA.S_oeis_a386703
open scoped BigOperators Topology
namespace A386Table
open Finset PowerSeries

lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 12000) :
    k ∈ Finset.Icc (-100 : ℤ) 100 := by
  have h : (pentagonal k : ℤ) ≤ 12000 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k+100)]
  · nlinarith [sq_nonneg (k-100)]

lemma sparse (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 12000) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * (pentagonalSeries ℤ).coeff ij.2) =
      f n + ∑ k ∈ (Finset.Icc (-100 : ℤ) 100).erase 0,
        if pentagonal k ≤ n then f (n-pentagonal k) * (Int.negOnePow k : ℤ) else 0 := by
  let K := Finset.Icc (-100 : ℤ) 100
  let U := K.image pentagonal
  let A := Finset.range (n+1)
  let v (i : ℕ) := f (n-i) * (pentagonalSeries ℤ).coeff i
  have full (i : ℕ) (hi : i ∈ A) (hU : i ∉ U) : v i = 0 := by
    have small := Finset.mem_range.mp hi
    have miss : i ∉ Set.range pentagonal := by
      rintro ⟨k,rfl⟩
      exact hU (Finset.mem_image.mpr ⟨k,pent_bound (by omega) hn,rfl⟩)
    simp [v,PowerSeries.coeff_pentagonalSeries_eq_zero ℤ miss]
  have mask : (∑ i ∈ A, v i) = ∑ i ∈ U, if i ≤ n then v i else 0 := by
    rw [← Finset.sum_filter]
    let T := U.filter fun i => i ≤ n
    apply (Finset.sum_subset (s₁:=T) (s₂:=A) ?_ ?_).symm
    · intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
    · intro i hi hnot
      apply full i hi
      intro inside
      exact hnot (Finset.mem_filter.mpr ⟨inside,by have := Finset.mem_range.mp hi; omega⟩)
  have conv : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * (pentagonalSeries ℤ).coeff ij.2) = ∑ i ∈ A, v i := by
    calc
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.2 * (pentagonalSeries ℤ).coeff ij.1 :=
        Finset.Nat.sum_antidiagonal_swap (f := fun ij => f ij.2 * (pentagonalSeries ℤ).coeff ij.1)
      _ = _ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n
  rw [conv,mask]
  change (∑ i ∈ K.image pentagonal, _) = _
  rw [Finset.sum_image (fun a _ b _ h => pentagonal_injective h)]
  simp only [v,PowerSeries.coeff_pentagonalSeries_pentagonal]
  have z : (0 : ℤ) ∈ K := by decide
  calc
    _ = _ + ∑ k ∈ K.erase 0, if pentagonal k ≤ n then f (n-pentagonal k) * (Int.negOnePow k : ℤ) else 0 :=
      (Finset.add_sum_erase K _ z).symm
    _ = _ := by congr 1; simp [pentagonal_def]

end A386Table

namespace A386Table
open Finset PowerSeries OMA.S_oeis_a386703

lemma sparse_list (keys : List ℤ) (terms : List (ℕ × ℤ)) (hnod : keys.Nodup)
    (hkeys : keys.toFinset = (Finset.Icc (-100 : ℤ) 100).erase 0)
    (hterms : keys.map (fun k => (pentagonal k,(Int.negOnePow k : ℤ))) = terms)
    (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 12000) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * (pentagonalSeries ℤ).coeff ij.2) =
      f n + (terms.map fun z => if z.1 ≤ n then f (n-z.1) * z.2 else 0).sum := by
  rw [sparse f n hn,←hkeys,List.sum_toFinset _ hnod,←hterms,List.map_map]
  rfl

lemma delta_convolution (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (if ij.1 = 0 then (1 : ℤ) else 0) *
      (pentagonalSeries ℤ).coeff ij.2) = (pentagonalSeries ℤ).coeff n := by
  simpa only [one_mul,PowerSeries.coeff_one] using
    (PowerSeries.coeff_mul n (1 : ℤ⟦X⟧) (pentagonalSeries ℤ)).symm

lemma uniqueness (terms : List (ℕ × ℤ)) (hp : ∀ z ∈ terms, 0 < z.1) (N : ℕ) (f g : ℕ → ℤ)
    (row : ∀ n ≤ N, f n + (terms.map fun z => if z.1 ≤ n then f (n-z.1)*z.2 else 0).sum =
      g n + (terms.map fun z => if z.1 ≤ n then g (n-z.1)*z.2 else 0).sum) :
    ∀ n ≤ N, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := row n hn
    have maps : (terms.map fun z => if z.1 ≤ n then f (n-z.1)*z.2 else 0) =
        (terms.map fun z => if z.1 ≤ n then g (n-z.1)*z.2 else 0) := by
      apply List.map_congr_left
      intro z hz
      by_cases hs : z.1 ≤ n
      · rw [if_pos hs,if_pos hs,ih (n-z.1) (by have := hp z hz; omega) (by omega)]
      · simp [hs]
    rw [maps] at h
    omega

lemma from_table (N : ℕ) (hN : N ≤ 12000)
    (keys : List ℤ) (terms : List (ℕ × ℤ)) (hnod : keys.Nodup)
    (hkeys : keys.toFinset = (Finset.Icc (-100 : ℤ) 100).erase 0)
    (hterms : keys.map (fun k => (pentagonal k,(Int.negOnePow k : ℤ))) = terms)
    (hp : ∀ z ∈ terms, 0 < z.1) (u v : ℕ → ℤ) :
    let row (f : ℕ → ℤ) (n : ℕ) := f n + (terms.map fun z =>
      if z.1 ≤ n then f (n-z.1)*z.2 else 0).sum
    let delta (n : ℕ) : ℤ := if n=0 then 1 else 0
    (∀ n ≤ N, row u n = delta n ∧ row v n = (if n%2=0 then row delta (n/2) else 0) ∧
        (8 ≤ n → (¬ v n ∣ u n-1) ∧ (¬ v n ∣ u n) ∧ (¬ v n ∣ u n+1))) →
    ∀ n, 8 ≤ n → n ≤ N → (¬(q n : ℤ) ∣ (p n : ℤ)-1) ∧
      (¬(q n : ℤ) ∣ (p n : ℤ)) ∧ (¬(q n : ℤ) ∣ (p n : ℤ)+1) := by
  intro row delta check
  have form := sparse_list keys terms hnod hkeys hterms
  have pu := uniqueness terms hp N (fun n => (p n : ℤ)) u (by
    intro n hn
    change _ = row u n
    rw [← form (fun j => (p j : ℤ)) n (by omega), A386Series.p_convolution,(check n hn).1])
  have qv := uniqueness terms hp N (fun n => (q n : ℤ)) v (by
    intro n hn
    change _ = row v n
    rw [←form (fun j => (q j : ℤ)) n (by omega), A386Series.q_convolution,(check n hn).2.1]
    by_cases he : n%2=0
    · simp only [he,if_true]
      rw [←delta_convolution]
      exact form delta _ (by omega)
    · simp [he])
  intro n hn hle
  rw [pu n hle,qv n hle]
  exact (check n hle).2.2 hn
end A386Table

/- Addition and shifting of nonnegative integers in a fixed radix, with explicit carry bounds. -/
namespace A386Table

lemma shift_digit (x B d n : ℕ) (hb : 0<B) :
    x*B^d / B^n % B = if d≤n then x/B^(n-d) % B else 0 := by
  split
  next h =>
    rw [show B^n=B^(n-d)*B^d by rw [←pow_add]; congr 1; omega,
      Nat.mul_div_mul_right x _ (Nat.pow_pos hb)]
  next h =>
    obtain ⟨l,rfl⟩ : ∃ l, d=n+1+l := ⟨d-(n+1),by omega⟩
    rw [show B^(n+1+l)=B^(l+1)*B^n by rw [←pow_add]; congr 1; omega,
      ←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos hb),pow_succ,←Nat.mul_assoc,
      Nat.mul_mod_left]

end A386Table

/- Radix digits of the monomials in the doubled-exponent Euler polynomial. -/
namespace A386Table

lemma doubled_digits (terms : List (ℕ × ℤ)) (B n : ℕ) (hb : 1 < B) :
    (terms.map (fun z => z.2 * (((B^(2*z.1) / B^n % B : ℕ) : ℤ)))).sum =
      if n % 2 = 0 then (terms.map fun z => if z.1 ≤ n/2 then
        (if n/2-z.1=0 then (1:ℤ) else 0) * z.2 else 0).sum else 0 := by
  have mono (i : ℕ) : B^i / B^n % B = if i = n then 1 else 0 := by
    rcases lt_trichotomy i n with lt | rfl | gt
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hb lt),Nat.zero_mod,if_neg lt.ne]
    · rw [Nat.div_self (Nat.pow_pos (by omega)),Nat.mod_eq_of_lt hb,if_pos rfl]
    · obtain ⟨j,eq⟩ : ∃ j, i = j+1+n := ⟨i-(n+1),by omega⟩
      rw [if_neg gt.ne',eq,pow_add,Nat.mul_div_cancel _ (Nat.pow_pos (by omega)),pow_succ,Nat.mul_mod_left]
  simp_rw [mono]
  split_ifs with even
  · congr 1
    apply List.map_congr_left
    rintro ⟨i,a⟩ _
    change a * ((if 2*i=n then 1 else 0 : ℕ) : ℤ) =
      if i ≤ n/2 then (if n/2-i=0 then 1 else 0) * a else 0
    split_ifs <;> simp <;> omega
  · have no_match (i : ℕ) : 2*i ≠ n := by omega
    simp [no_match]

end A386Table

/- Signed radix sums below the radix have no carries when the packed total vanishes. -/

namespace A386Table

theorem packed_zeros (L : List (ℕ × ℤ)) (B N : ℕ) (hb : 0 < B)
    (div : (B : ℤ)^(N+1) ∣ (L.map (fun z => z.2 * (z.1 : ℤ))).sum)
    (bound : ∀ i ≤ N, |(L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum| < (B : ℤ)) :
    ∀ i ≤ N, (L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum = 0 := by
  let value (T : List (ℕ × ℤ)) := (T.map (fun z => z.2 * (z.1 : ℤ))).sum
  let digit (i : ℕ) (T : List (ℕ × ℤ)) :=
    (T.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum
  let lower (T : List (ℕ × ℤ)) := T.map (fun z => (z.1 / B, z.2))
  have split (T : List (ℕ × ℤ)) : value T = digit 0 T + B * value (lower T) := by
    induction T with
    | nil => simp [value, digit, lower]
    | cons z T ih =>
      have part : (z.1 : ℤ) = (z.1 % B : ℕ) + (B : ℤ)*(z.1 / B : ℕ) := by
        exact_mod_cast (Nat.mod_add_div z.1 B).symm
      change z.2 * (z.1 : ℤ) + value T =
        (z.2 * ((z.1 / B^0 % B : ℕ) : ℤ) + digit 0 T) +
        B * (z.2 * ((z.1 / B : ℕ) : ℤ) + value (lower T))
      simp only [pow_zero, Nat.div_one, ih]
      linear_combination z.2 * part
  have shifted (T : List (ℕ × ℤ)) (i : ℕ) : digit i (lower T) = digit (i+1) T := by
    simp only [digit, lower, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']
  have strip {T : List (ℕ × ℤ)} {m : ℕ} (h : (B : ℤ)^(m+1) ∣ value T)
      (small : |digit 0 T| < (B : ℤ)) : digit 0 T = 0 ∧ (B : ℤ)^m ∣ value (lower T) := by
    obtain ⟨t, ht⟩ := h
    have d : (B : ℤ) ∣ digit 0 T := by
      refine ⟨(B : ℤ)^m*t - value (lower T), ?_⟩
      rw [pow_succ'] at ht
      linear_combination ht - split T
    have zero : digit 0 T = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by positivity : (0:ℤ) ≤ B)]
      exact small
    refine ⟨zero, t, ?_⟩
    apply mul_left_cancel₀ (show (B : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    rw [pow_succ'] at ht
    rw [split T, zero, zero_add] at ht
    linear_combination ht
  change (B : ℤ)^(N+1) ∣ value L at div
  change ∀ i ≤ N, |digit i L| < (B : ℤ) at bound
  change ∀ i ≤ N, digit i L = 0
  induction N generalizing L with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (strip div (bound 0 (by omega))).1
  | succ N ih =>
    obtain ⟨zero, rest⟩ := strip div (bound 0 (by omega))
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      rw [← shifted]
      exact ih (lower L) rest (fun j hj => by rw [shifted]; exact bound _ (by omega)) _ (by omega)

end A386Table

namespace A386Table
open OMA.S_oeis_a386703

lemma signed_row (T : List (ℕ × ℤ)) (X B n : ℕ) (hb : 0<B) :
    (T.map (fun z => z.2 * ((X*B^z.1 / B^n % B : ℕ) : ℤ))).sum =
      (T.map fun z => if z.1 ≤ n then ((X / B^(n-z.1) % B : ℕ) : ℤ) * z.2 else 0).sum := by
  congr 1
  apply List.map_congr_left
  intro z _
  rw [shift_digit _ _ _ _ hb]
  split <;> simp_all [mul_comm]

lemma sum_magnitude (L : List (ℕ × ℤ)) (B i m : ℕ)
    (h : ∀ z ∈ L, z.1 / B^i % B ≤ m ∧ |z.2| ≤ 1) :
    |(L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum| ≤ (L.length : ℤ)*m := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz,hw⟩ := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ (z.1 / B^i % B : ℕ))]
    have hz' : ((z.1 / B^i % B : ℕ) : ℤ) ≤ m := by exact_mod_cast hz
    nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℤ) ≤ (z.1 / B^i % B : ℕ))]

lemma packed_rows (T : List (ℕ × ℤ)) (N B X m : ℕ) (hb : 1 < B) (hm : 0 < m)
    (size : (2*T.length + 4)*m < B)
    (weights : ∀ z ∈ T, |z.2| ≤ 1)
    (caps : ∀ i ≤ N, X / B^i % B ≤ m) (double : Bool) :
    let full := (0,(1:ℤ)) :: T
    let shifts := full.map (fun z => (X*B^z.1,z.2))
    let rest := if double then full.map (fun z => (B^(2*z.1),-z.2)) else [(1,(-1:ℤ))]
    let L := shifts ++ rest
    ((B:ℤ)^(N+1) ∣ (L.map (fun z => z.2*(z.1:ℤ))).sum) →
    let value (n : ℕ) : ℤ := (X/B^n % B : ℕ)
    let row (f : ℕ → ℤ) (n : ℕ) := f n + (T.map fun z => if z.1 ≤ n then f (n-z.1)*z.2 else 0).sum
    let delta (n : ℕ) : ℤ := if n=0 then 1 else 0
    ∀ n ≤ N, row value n = (if double then (if n%2=0 then row delta (n/2) else 0) else delta n) := by
  intro full shifts rest L div value row delta
  have wfull : ∀ z ∈ full, |z.2| ≤ 1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · norm_num
    · exact weights _ h
  have length : L.length ≤ 2*T.length+4 := by
    cases double <;> simp [L,shifts,rest,full] <;> omega
  have dp (j : ℕ) (i : ℕ) : B^j / B^i % B ≤ 1 := by
    have h := shift_digit 1 B j i (by omega)
    rw [one_mul] at h
    rw [h]
    split
    · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    · omega
  have van := packed_zeros L B N (by omega) div (by
    intro i hi
    apply (sum_magnitude L B i m ?_).trans_lt
    · exact_mod_cast (Nat.mul_le_mul_right m length).trans_lt size
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        dsimp
        rw [shift_digit _ _ _ _ (by omega)]
        refine ⟨?_,wfull _ ha⟩
        split
        · exact caps _ (by omega)
        · omega
      · cases hd : double with
        | false =>
          simp [rest,hd] at h
          subst z
          exact ⟨by simpa using (dp 0 i).trans (show 1 ≤ m by omega),by norm_num⟩
        | true =>
          simp only [rest,hd,if_true,List.mem_map] at h
          obtain ⟨a,ha,rfl⟩ := h
          exact ⟨(dp _ i).trans (by omega), by simpa using wfull a ha⟩)
  intro n hn
  have hh := van n hn
  change (((shifts ++ rest).map _).sum : ℤ) = 0 at hh
  rw [List.map_append,List.sum_append] at hh
  have main : (shifts.map (fun z => z.2 * ((z.1 / B^n % B : ℕ) : ℤ))).sum = row value n := by
    simp only [shifts,List.map_map,Function.comp_def]
    rw [signed_row full X B n (by omega)]
    simp [full,row,value]
  rw [main] at hh
  cases hd : double with
  | false =>
    simp only [rest,hd,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,neg_one_mul] at hh ⊢
    have one : 1 / B^n % B = (if n=0 then 1 else 0) := by
      cases n with
      | zero => simp [Nat.mod_eq_of_lt hb]
      | succ n =>
        have h : 1 < B^(n+1) := Nat.one_lt_pow (by omega) hb
        simp [Nat.div_eq_of_lt h]
    rw [one] at hh
    split at hh <;> simp_all [delta] <;> omega
  | true =>
    simp only [rest,hd,if_true,List.map_map,Function.comp_def,neg_mul] at hh
    have negsum (xs : List (ℕ × ℤ)) :
        (xs.map fun z => -(z.2 * ((B^(2*z.1) / B^n % B : ℕ) : ℤ))).sum =
          -(xs.map fun z => z.2 * ((B^(2*z.1) / B^n % B : ℕ) : ℤ)).sum := by
      induction xs with
      | nil => simp
      | cons z xs ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        abel
    rw [negsum,doubled_digits full B n hb] at hh
    simp only [if_true]
    by_cases he : n%2=0
    · simp [he,full,row,delta] at hh ⊢
      omega
    · simp [he] at hh ⊢
      exact hh
end A386Table

namespace A386Table
lemma scan_at (B D : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    let scan : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ _ => true)
      (fun _ next a x y => f a (x%B) (y%D) && next (a+1) (x/B) (y/D))
    ∀ a len x y n, scan len a (x/B^a) (y/D^a) = true → a ≤ n → n < a+len →
      f n (x/B^n%B) (y/D^n%D) = true := by
  intro scan a len
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    intro x y n h lo hi
    change (f a (x/B^a%B) (y/D^a%D) && scan len (a+1) (x/B^a/B) (y/D^a/D)) = true at h
    simp only [Bool.and_eq_true] at h
    have hs := h
    by_cases eq : n=a
    · subst n; exact hs.1
    · apply ih (a+1) x y n ?_ (by omega) (by omega)
      simpa only [Nat.div_div_eq_div_mul,pow_succ] using hs.2
end A386Table



namespace PartitionCertificate
open OMA.S_oeis_a386703 A386Table

/-- Evaluate the signed Euler polynomial at a radix; all omitted terms vanish
modulo the truncating power of the radix. -/
private def euler (terms : List (ℕ × ℤ)) (radix width stride : ℕ) : ℤ :=
  1 + (terms.map fun z =>
    if stride*z.1 ≤ width then z.2*((radix^(stride*z.1) : ℕ) : ℤ) else 0).sum

/-- Newton inversion in a power-of-two residue ring supplies candidate packed
coefficients. The exact convolution and carry audit below verifies the result. -/
private def packed (terms : List (ℕ × ℤ)) (radix width : ℕ) (distinct : Bool) : ℕ :=
  let bound := radix^(width+1)
  let den := (euler terms radix width 1 % (bound : ℤ)).toNat
  let seed : ℕ × ℕ := (radix,1)
  let state : ℕ × ℕ := Nat.rec (motive:=fun _ => ℕ × ℕ) seed (fun _ (old : ℕ × ℕ) =>
    if old.1 == bound then old else
      let precision := min bound (old.1*old.1)
      let mask := precision-1
      let product := ((den &&& mask)*old.2) &&& mask
      (precision, (old.2*(2+precision-product)) &&& mask)) 13
  if distinct then
    (((euler terms radix width 2 % (bound:ℤ)).toNat)*state.2) &&& (bound-1)
  else state.2


private theorem trim_sum (terms : List (ℕ × ℤ)) (width n : ℕ) (hn : n≤width) (f : ℕ → ℤ) :
    (terms.map fun z => if z.1≤n then f (n-z.1)*z.2 else 0).sum =
    ((terms.filter fun z => decide (z.1≤width)).map fun z => if z.1≤n then f (n-z.1)*z.2 else 0).sum := by
  induction terms with
  | nil => rfl
  | cons z zs ih =>
    by_cases h : z.1≤width
    · simp [h,ih]
    · have h' : ¬z.1≤n := by omega
      simp [h,h',ih]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem verified_through_6000 : ∀ n, 8 ≤ n → n ≤ 6000 → (¬(q n : ℤ) ∣ (p n : ℤ)-1) ∧
      (¬(q n : ℤ) ∣ (p n : ℤ)) ∧ (¬(q n : ℤ) ∣ (p n : ℤ)+1) := by
  let K : List ℤ := [1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8,9,-9,10,-10,11,-11,12,-12,13,-13,14,-14,15,-15,16,-16,17,-17,18,-18,19,-19,20,-20,21,-21,22,-22,23,-23,24,-24,25,-25,26,-26,27,-27,28,-28,29,-29,30,-30,31,-31,32,-32,33,-33,34,-34,35,-35,36,-36,37,-37,38,-38,39,-39,40,-40,41,-41,42,-42,43,-43,44,-44,45,-45,46,-46,47,-47,48,-48,49,-49,50,-50,51,-51,52,-52,53,-53,54,-54,55,-55,56,-56,57,-57,58,-58,59,-59,60,-60,61,-61,62,-62,63,-63,64,-64,65,-65,66,-66,67,-67,68,-68,69,-69,70,-70,71,-71,72,-72,73,-73,74,-74,75,-75,76,-76,77,-77,78,-78,79,-79,80,-80,81,-81,82,-82,83,-83,84,-84,85,-85,86,-86,87,-87,88,-88,89,-89,90,-90,91,-91,92,-92,93,-93,94,-94,95,-95,96,-96,97,-97,98,-98,99,-99,100,-100]
  let T : List (ℕ × ℤ) := [(1,-1),(2,-1),(5,1),(7,1),(12,-1),(15,-1),(22,1),(26,1),(35,-1),(40,-1),(51,1),(57,1),(70,-1),(77,-1),(92,1),(100,1),(117,-1),(126,-1),(145,1),(155,1),(176,-1),(187,-1),(210,1),(222,1),(247,-1),(260,-1),(287,1),(301,1),(330,-1),(345,-1),(376,1),(392,1),(425,-1),(442,-1),(477,1),(495,1),(532,-1),(551,-1),(590,1),(610,1),(651,-1),(672,-1),(715,1),(737,1),(782,-1),(805,-1),(852,1),(876,1),(925,-1),(950,-1),(1001,1),(1027,1),(1080,-1),(1107,-1),(1162,1),(1190,1),(1247,-1),(1276,-1),(1335,1),(1365,1),(1426,-1),(1457,-1),(1520,1),(1552,1),(1617,-1),(1650,-1),(1717,1),(1751,1),(1820,-1),(1855,-1),(1926,1),(1962,1),(2035,-1),(2072,-1),(2147,1),(2185,1),(2262,-1),(2301,-1),(2380,1),(2420,1),(2501,-1),(2542,-1),(2625,1),(2667,1),(2752,-1),(2795,-1),(2882,1),(2926,1),(3015,-1),(3060,-1),(3151,1),(3197,1),(3290,-1),(3337,-1),(3432,1),(3480,1),(3577,-1),(3626,-1),(3725,1),(3775,1),(3876,-1),(3927,-1),(4030,1),(4082,1),(4187,-1),(4240,-1),(4347,1),(4401,1),(4510,-1),(4565,-1),(4676,1),(4732,1),(4845,-1),(4902,-1),(5017,1),(5075,1),(5192,-1),(5251,-1),(5370,1),(5430,1),(5551,-1),(5612,-1),(5735,1),(5797,1),(5922,-1),(5985,-1),(6112,1),(6176,1),(6305,-1),(6370,-1),(6501,1),(6567,1),(6700,-1),(6767,-1),(6902,1),(6970,1),(7107,-1),(7176,-1),(7315,1),(7385,1),(7526,-1),(7597,-1),(7740,1),(7812,1),(7957,-1),(8030,-1),(8177,1),(8251,1),(8400,-1),(8475,-1),(8626,1),(8702,1),(8855,-1),(8932,-1),(9087,1),(9165,1),(9322,-1),(9401,-1),(9560,1),(9640,1),(9801,-1),(9882,-1),(10045,1),(10127,1),(10292,-1),(10375,-1),(10542,1),(10626,1),(10795,-1),(10880,-1),(11051,1),(11137,1),(11310,-1),(11397,-1),(11572,1),(11660,1),(11837,-1),(11926,-1),(12105,1),(12195,1),(12376,-1),(12467,-1),(12650,1),(12742,1),(12927,-1),(13020,-1),(13207,1),(13301,1),(13490,-1),(13585,-1),(13776,1),(13872,1),(14065,-1),(14162,-1),(14357,1),(14455,1),(14652,-1),(14751,-1),(14950,1),(15050,1)]
  let pB : ℕ := 2^310
  let pM : ℕ := 2^300
  let qB : ℕ := 2^220
  let qM : ℕ := 2^210
  let pBits := packed T pB 6000 false
  let qBits := packed T qB 6000 true
  let test (n u v : ℕ) := decide (u ≤ pM ∧ v ≤ qM ∧
    (8 ≤ n → (¬(v : ℤ) ∣ (u : ℤ)-1) ∧ (¬(v : ℤ) ∣ (u : ℤ)) ∧ (¬(v : ℤ) ∣ (u : ℤ)+1)))
  let digitP (i : ℕ) : ℕ := pBits/pB^i%pB
  let digitQ (i : ℕ) : ℕ := qBits/qB^i%qB
  have num : ∀ n ≤ 6000, test n (digitP n) (digitQ n) = true := by
    intro n hn
    by_cases split : n < 3000
    · by_cases split : n < 1500
      · by_cases split : n < 750
        · by_cases split : n < 375
          · by_cases split : n < 187
            · by_cases split : n < 93
              · exact scan_at pB qB test 0 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 93 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 281
              · exact scan_at pB qB test 187 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 281 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 562
            · by_cases split : n < 468
              · exact scan_at pB qB test 375 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 468 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 656
              · exact scan_at pB qB test 562 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 656 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
        · by_cases split : n < 1125
          · by_cases split : n < 937
            · by_cases split : n < 843
              · exact scan_at pB qB test 750 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 843 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 1031
              · exact scan_at pB qB test 937 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1031 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 1312
            · by_cases split : n < 1218
              · exact scan_at pB qB test 1125 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1218 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 1406
              · exact scan_at pB qB test 1312 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1406 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
      · by_cases split : n < 2250
        · by_cases split : n < 1875
          · by_cases split : n < 1687
            · by_cases split : n < 1593
              · exact scan_at pB qB test 1500 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1593 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 1781
              · exact scan_at pB qB test 1687 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1781 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 2062
            · by_cases split : n < 1968
              · exact scan_at pB qB test 1875 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 1968 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 2156
              · exact scan_at pB qB test 2062 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 2156 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
        · by_cases split : n < 2625
          · by_cases split : n < 2437
            · by_cases split : n < 2343
              · exact scan_at pB qB test 2250 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 2343 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 2531
              · exact scan_at pB qB test 2437 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 2531 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 2812
            · by_cases split : n < 2718
              · exact scan_at pB qB test 2625 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 2718 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 2906
              · exact scan_at pB qB test 2812 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 2906 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
    · by_cases split : n < 4500
      · by_cases split : n < 3750
        · by_cases split : n < 3375
          · by_cases split : n < 3187
            · by_cases split : n < 3093
              · exact scan_at pB qB test 3000 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 3093 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 3281
              · exact scan_at pB qB test 3187 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 3281 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 3562
            · by_cases split : n < 3468
              · exact scan_at pB qB test 3375 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 3468 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 3656
              · exact scan_at pB qB test 3562 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 3656 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
        · by_cases split : n < 4125
          · by_cases split : n < 3937
            · by_cases split : n < 3843
              · exact scan_at pB qB test 3750 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 3843 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 4031
              · exact scan_at pB qB test 3937 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4031 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 4312
            · by_cases split : n < 4218
              · exact scan_at pB qB test 4125 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4218 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 4406
              · exact scan_at pB qB test 4312 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4406 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
      · by_cases split : n < 5250
        · by_cases split : n < 4875
          · by_cases split : n < 4687
            · by_cases split : n < 4593
              · exact scan_at pB qB test 4500 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4593 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 4781
              · exact scan_at pB qB test 4687 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4781 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 5062
            · by_cases split : n < 4968
              · exact scan_at pB qB test 4875 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 4968 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 5156
              · exact scan_at pB qB test 5062 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 5156 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
        · by_cases split : n < 5625
          · by_cases split : n < 5437
            · by_cases split : n < 5343
              · exact scan_at pB qB test 5250 93 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 5343 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 5531
              · exact scan_at pB qB test 5437 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 5531 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
          · by_cases split : n < 5813
            · by_cases split : n < 5719
              · exact scan_at pB qB test 5625 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 5719 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
            · by_cases split : n < 5907
              · exact scan_at pB qB test 5813 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
              · exact scan_at pB qB test 5907 94 pBits qBits n (by decide +kernel) (by omega) (by omega)
  have truth (n : ℕ) (hn : n ≤ 6000) : digitP n ≤ pM ∧ digitQ n ≤ qM ∧
      (8 ≤ n → (¬(digitQ n : ℤ) ∣ (digitP n : ℤ)-1) ∧ (¬(digitQ n : ℤ) ∣ (digitP n : ℤ)) ∧
        (¬(digitQ n : ℤ) ∣ (digitP n : ℤ)+1)) := of_decide_eq_true (num n hn)
  let V := T.filter fun z => decide (z.1 ≤ 6000)
  have weights : ∀ z ∈ V, |z.2| ≤ 1 := by decide +kernel
  have pu := packed_rows V 6000 pB pBits pM (by decide +kernel) (by decide +kernel)
    (by decide +kernel) weights (fun i hi => (truth i hi).1) false (by decide +kernel)
  have qv := packed_rows V 6000 qB qBits qM (by decide +kernel) (by decide +kernel)
    (by decide +kernel) weights (fun i hi => (truth i hi).2.1) true (by decide +kernel)
  apply from_table 6000 (by decide) K T (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun n => (digitP n : ℤ)) (fun n => (digitQ n : ℤ))
  intro n hn
  dsimp only
  rw [trim_sum T 6000 n hn (fun i => (digitP i : ℤ)), trim_sum T 6000 n hn (fun i => (digitQ i : ℤ)), trim_sum T 6000 (n/2) (by omega) (fun i => if i=0 then (1:ℤ) else 0)]
  exact ⟨pu n hn,qv n hn,(truth n hn).2.2⟩
end PartitionCertificate

theorem OMA.solution : OMA.R_oeis_a386703_R1_H4_R1.H1 := by
  intro n hn hi _ _
  exact (PartitionCertificate.verified_through_6000 n (by omega) (by omega)).2.2
