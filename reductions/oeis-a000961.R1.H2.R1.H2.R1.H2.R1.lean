import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @anuragbhatnagar
-- Uses the squarefree reduction by @Dolcruz and the branch split by @Corcholog.

open Finset

namespace OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H2_R1

/-- A prime-pair sieve bounds the reciprocal mass outside large shifted primes
with a small odd divisor. The small exceptional residue classes are capped. -/
def H1 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, 5 ≤ p) →
    (∀ p ∈ S, ∀ q ∈ S, ¬p ∣ q-1) →
    (∀ l ∈ ({3,5} : Finset ℕ), (S.filter fun p => 10^8 < p ∧ l ∣ p-1).card ≤ 2500000) →
    ∃ U ⊆ S, (∑ p ∈ U, 1/(p:ℚ)) < 1.835 ∧ ∀ p ∈ S \ U,
      10^18 < p ∧ ∃ l : ℕ, l.Prime ∧ 2 < l ∧ l ∣ p-1 ∧ l^2 ≤ p

/-- A large reciprocal mass forces a repeated shifted-prime divisor. -/
def H2 : Prop := ∀ (s avoid : Finset ℕ) (H M : ℕ), 0 < H →
    (∀ p ∈ s, H^2 ≤ p) →
    (∀ p ∈ s, ∃ l : ℕ, l.Prime ∧ l ∉ avoid ∧ l ∣ p-1 ∧ l^2 ≤ p) →
    2*(M:ℚ)/H < ∑ p ∈ s, 1/(p:ℚ) →
    ∃ l : ℕ, l.Prime ∧ l ∉ avoid ∧ M < (s.filter fun p => l ∣ p-1).card

/-- The only possible last prime must be excluded on prefixes with a
large cluster in one odd-prime residue class. -/
def H3 : Prop := ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, 5 ≤ p) →
    (∀ p ∈ T, ∀ q ∈ T, ¬p ∣ q-1) →
    (∃ l : ℕ, l.Prime ∧ 2 < l ∧ 2500000 ≤ (T.filter fun p => 10^8 < p ∧ l ∣ p-1).card) →
    let N := ∏ p ∈ T, (p:ℤ)
    let A := ∏ p ∈ T, ((p:ℤ)-1)
    let B := A + ∑ p ∈ T, ∏ r ∈ T.erase p, (r:ℤ)
    let D := N-B%N
    let q := ((N-A)/D).toNat
    ¬ (D ∣ N-A ∧ q.Prime ∧ ∀ p ∈ T, p < q)

theorem adjoining_last_factor {N B C q : ℤ} (hC : 0 < C) (hCN : C < N) (hq : 0 < q) :
    N * q ∣ B * q + C ↔ C = q * (N - B % N) := by
  have hN : 0 < N := by omega
  have hdiv := Int.emod_add_mul_ediv B N
  constructor
  · rintro ⟨k, hk⟩
    have hgap : (k * N - B) * q = C := by linear_combination -hk
    have hpos : 0 < k * N - B := pos_of_mul_pos_left (hgap ▸ hC) hq.le
    have hlt : k * N - B < N := by
      nlinarith only [hgap, hCN, mul_nonneg hpos.le (show 0 ≤ q - 1 by omega)]
    have hfloor : B / N = k - 1 := (Int.ediv_eq_iff_of_pos hN).mpr
      ⟨by nlinarith, by nlinarith⟩
    rw [hfloor] at hdiv
    have hd : N - B % N = k * N - B := by linarith
    rw [hd, mul_comm q]
    exact hgap.symm
  · intro hc
    refine ⟨B / N + 1, ?_⟩
    linear_combination hc - q * hdiv

private lemma envelope_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x + Real.exp (-x) ≤ y + Real.exp (-y) := by
  have hx' : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) (Real.exp_nonneg (-x))
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx')]

private lemma score_le {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ s, w p ≤ 1) :
    (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p) ≤
      (∑ p ∈ s, w p) + Real.exp (-(∑ p ∈ s, w p)) := by
  apply add_le_add_right
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (hw p hp))
  intro p _
  linarith [Real.add_one_le_exp (-w p)]

private lemma score_threshold {α : Type*} (s : Finset α) (w : α → ℝ)
    {level boundary : ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∀ p ∈ s, w p ≤ 1)
    (hs : level ≤ (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p))
    (hb : boundary + Real.exp (-boundary) < level) : boundary < ∑ p ∈ s, w p := by
  by_contra! h
  exact (not_lt_of_ge (hs.trans ((score_le s w hw1).trans
    (envelope_mono (Finset.sum_nonneg hw0) h)))) hb

theorem sum_gt_at_two {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∀ p ∈ s, w p ≤ 1)
    (h : 2 ≤ (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p)) :
    1.84 < ∑ p ∈ s, w p := by
  apply score_threshold s w hw0 hw1 h
  have series := Real.sum_le_exp_of_nonneg (x := (1.84 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  rw [Real.exp_neg]
  have hi : (Real.exp 1.84)⁻¹ < 0.16 := (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  linarith

theorem score_eq_of_support_identity {s : Finset ℕ} (hprime : ∀ p ∈ s, p.Prime)
    {a : ℕ} (ha : (∏ p ∈ s, (p - 1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q = (∏ p ∈ s, p) * a) :
    (∑ r ∈ s, 1 / (r : ℚ)) + (∏ r ∈ s, (1 - 1 / (r : ℚ))) = (a : ℚ) := by
  let N := ∏ r ∈ s, (r : ℚ)
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr (fun r hr => Nat.cast_ne_zero.mpr (hprime r hr).ne_zero)
  have hdel (p : ℕ) (hp : p ∈ s) : (1 / (p : ℚ)) * N = ∏ q ∈ s.erase p, (q : ℚ) := by
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
    dsimp only [N]
    rw [← mul_prod_erase s (fun r => (r : ℚ)) hp]
    field_simp
  have hA : (∏ r ∈ s, (1 - 1 / (r : ℚ))) * N = ∏ p ∈ s, ((p - 1 : ℕ) : ℚ) := by
    unfold N
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
    rw [Nat.cast_sub (hprime p hp).one_le, Nat.cast_one]
    field_simp
  apply mul_right_cancel₀ hN
  have hh := congrArg (fun n : ℕ => (n : ℚ)) ha
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] at hh
  rw [add_mul, sum_mul, sum_congr rfl hdel, hA]
  dsimp only [N]
  simpa only [add_comm, mul_comm] using hh

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000961_R1_H2_R1_H2_R1.H2 := by
  intro thin fibers last S hsize hp hmin hn hlarge hd
  obtain ⟨k,hk⟩ := hd
  have hpos := Finset.prod_pos (s:=S) (f:=id) (fun p h => (hp p h).pos)
  rw [hk,mul_comm (∏ p ∈ S, p)] at hlarge
  have hk2 := Nat.le_of_mul_le_mul_right hlarge hpos
  have he := score_eq_of_support_identity hp hk
  have hreal : (∑ p ∈ S, 1/(p:ℝ))+(∏ p ∈ S, (1-1/(p:ℝ)))=k := by
    simpa using congrArg (fun x : ℚ => (x:ℝ)) he
  have hsum := sum_gt_at_two S (fun p => 1/(p:ℝ)) (fun _ _ => by positivity)
    (fun p h => (div_le_one (by exact_mod_cast (hp p h).pos : (0:ℝ)<p)).mpr
      (by exact_mod_cast (hp p h).one_le)) (by rw [hreal]; exact_mod_cast hk2)
  have hmass : (1.84:ℚ) < ∑ p ∈ S, 1/(p:ℚ) := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    exact hsum
  have heavy : ∃ l : ℕ, l.Prime ∧ 2 < l ∧
      2500000 < (S.filter fun p => 10^8 < p ∧ l ∣ p-1).card := by
    by_contra! all
    have h35 (l) (h : l ∈ ({3,5} : Finset ℕ)) :
        (S.filter fun p => 10^8 < p ∧ l ∣ p-1).card ≤ 2500000 := by
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> exact all _ (by decide) (by decide)
    obtain ⟨U,hu,hthin,hlabels⟩ := thin S hp hmin hn h35
    have hbudget := sum_sdiff hu (f:=fun p : ℕ => 1/(p:ℚ))
    have hrem : 2*(2500000:ℚ)/(10^9) < ∑ p ∈ S \ U, 1/(p:ℚ) := by linarith
    obtain ⟨l,hprime,hout,hmany⟩ := fibers (S \ U) {2} (10^9) 2500000 (by decide)
      (fun p h => by have hh := (hlabels p h).1; omega)
      (fun p h => by
        obtain ⟨l,hl,h2,hr,hs⟩ := (hlabels p h).2
        exact ⟨l,hl,by simp [show l≠2 by omega],hr,hs⟩)
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hrem)
    have htwo : l ≠ 2 := fun he => hout (he ▸ mem_singleton_self _)
    have := hprime.two_le
    have hsub : ((S \ U).filter fun p => l∣p-1) ⊆
        S.filter (fun p => 10^8 < p ∧ l∣p-1) := by
      intro p h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      have := (hlabels p hm).1
      exact mem_filter.mpr ⟨(mem_sdiff.mp hm).1,by omega,hd⟩
    exact (all l hprime (by omega)).not_gt (hmany.trans_le (card_le_card hsub))
  obtain ⟨l,hl,h2,hmany⟩ := heavy
  have hs : S.Nonempty := card_pos.mp (by omega)
  let q := S.max' hs
  have hq : q ∈ S := max'_mem ..
  let T := S.erase q
  have hT (r : ℕ) (hr : r ∈ T) := mem_of_mem_erase hr
  have hrlt (r : ℕ) (hr : r ∈ T) : r < q :=
    lt_of_le_of_ne (le_max' S r (hT r hr)) (mem_erase.mp hr).1
  have hcard : T.card=S.card-1 := card_erase_of_mem hq
  have htne : T.Nonempty := card_pos.mp (by omega)
  have htprime (r : ℕ) (hr : r ∈ T) := hp r (hT r hr)
  have hqt : q ∉ T := notMem_erase _ _
  have heq : S = insert q T := (insert_erase hq).symm
  have hdiff : (S.filter fun p => 10^8 < p ∧ l ∣ p-1).card ≤
      (T.filter fun p => 10^8 < p ∧ l ∣ p-1).card+1 := by
    rw [heq,filter_insert]
    split
    · exact card_insert_le ..
    · omega
  have excl := last T htprime (fun r hr => hmin r (hT r hr))
    (fun p h r hr => hn p (hT p h) r (hT r hr)) ⟨l,hl,h2,by omega⟩
  let N := ∏ r ∈ T, (r : ℤ)
  let A := ∏ r ∈ T, ((r : ℤ)-1)
  let B := A + ∑ r ∈ T, ∏ a ∈ T.erase r, (a : ℤ)
  let D := N-B%N
  have hA (r : ℕ) (hr : r ∈ T) : 0 < (r : ℤ)-1 := by
    have := (htprime r hr).two_le
    omega
  have hC : A < N := prod_lt_prod_of_nonempty hA (fun _ _ => by omega) htne
  have ha0 : 0 < A := prod_pos hA
  have castA : ((∏ a ∈ S, (a-1) : ℕ) : ℤ)=∏ a ∈ S, ((a : ℤ)-1) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun a ha => by rw [Nat.cast_sub (hp a ha).one_le,Nat.cast_one]
  have eq := congrArg (fun n : ℕ => (n : ℤ)) hk
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum] at eq
  rw [castA] at eq
  push_cast only [Nat.cast_prod] at eq
  rw [heq,OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ q hqt] at eq
  simp only [prod_insert hqt] at eq
  have hdiv : N*(q : ℤ) ∣ B*q+(N-A) := by
    refine ⟨k,?_⟩
    dsimp [N,A,B]
    linear_combination eq
  have hh : N-A=(q : ℤ)*D := (adjoining_last_factor (by omega) (by omega) (by exact_mod_cast (hp q hq).pos)).mp hdiv
  have hD : D ≠ 0 := fun he => by rw [he,mul_zero] at hh; omega
  have hval : ((N-A)/D).toNat=q := by rw [hh,Int.mul_ediv_cancel _ hD,Int.toNat_natCast]
  change ¬ (D ∣ N-A ∧ ((N-A)/D).toNat.Prime ∧ ∀ r ∈ T, r < ((N-A)/D).toNat) at excl
  rw [hval] at excl
  exact excl ⟨⟨q,by rw [hh,mul_comm]⟩,hp q hq,hrlt⟩

end OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H2_R1
