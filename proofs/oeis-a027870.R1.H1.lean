import OMAReductions.R_oeis_a027870_R1

/-!
For t pairs of decimal digits, count the suffixes divisible by 4^t
with at most x zeros, counting padding. Extending by two digits on the
left requires a unique class modulo 4 among the 100 possible pairs.
At most 23 pairs lie in [8,100) and at most two lie in [0,8).
Each of the latter costs a zero, yielding the bound 2^x * 24^t.

Distinct exponents in the indicated interval give distinct suffixes:
a collision would force 5^(2t-1) to divide the difference by LTE at 5.
-/

namespace ZeroDigits

open Finset

def zeros (x : ℕ) := ((Nat.digits 10 x).filter (· = 0)).length

-- An extra 1 on the left preserves leading zeros in a block.
def low (t r : ℕ) := zeros (r + 100^t)

private theorem separate {t r q : ℕ} (hr : r < 100^t) (hq : 0 < q) :
    zeros (r+100^t*q) = low t r + zeros q := by
  let k := 2*t - (Nat.digits 10 r).length
  have hpow : 100^t = (10:ℕ)^(2*t) := by rw [pow_mul]; rfl
  have hw := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr (hpow ▸ hr : r < 10^(2*t))
  have digits (v : ℕ) (hv : 0 < v) : Nat.digits 10 (r+100^t*v) =
      Nat.digits 10 r ++ List.replicate k 0 ++ Nat.digits 10 v := by
    conv => lhs; rw [hpow,show 2*t = (Nat.digits 10 r).length+k by unfold k; omega]
    exact (Nat.digits_append_zeroes_append_digits (by decide) hv).symm
  have hd := digits 1 (by decide)
  rw [mul_one] at hd
  unfold low zeros
  rw [digits q hq, hd, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
  simp

private def words (t x : ℕ) : Finset ℕ :=
  (range (100^t)).filter fun r => 4^t ∣ r ∧ low t r ≤ x

private theorem splitWord {t x r : ℕ} (h : r ∈ words (t+1) x) :
    r / 100^t < 100 ∧ r % 100^t ∈ words t x ∧
    (r / 100^t < 8 → 0 < x ∧ r % 100^t ∈ words t (x-1)) := by
  simp only [words,mem_filter,mem_range] at h ⊢
  obtain ⟨hr,hd,hz⟩ := h
  have ht : 0 < (100:ℕ)^t := by positivity
  have hq : r / 100^t < 100 := by
    rw [Nat.div_lt_iff_lt_mul ht, mul_comm, ← pow_succ]
    exact hr
  have hm := Nat.mod_lt r ht
  have hd' : 4^t ∣ r % 100^t := by
    have ha := dvd_trans (Nat.pow_dvd_pow 4 (show t ≤ t+1 by omega)) hd
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd r (pow_dvd_pow_of_dvd (show 4 ∣ 100 by decide) t)]
    exact Nat.mod_eq_zero_of_dvd ha
  have he : low (t+1) r = low t (r % 100^t) + zeros (r / 100^t + 100) := by
    rw [← separate hm (by positivity : 0 < r / 100^t + 100), mul_add, ← add_assoc,
      Nat.mod_add_div, ← pow_succ]
    rfl
  rw [he] at hz
  refine ⟨hq,⟨hm,hd',by omega⟩,?_⟩
  intro hl
  have hh : ∀ i : Fin 8, 0 < zeros (i.val+100) := by decide
  have hh' : 0 < zeros (r / 100^t + 100) := hh ⟨_,hl⟩
  exact ⟨by omega,hm,hd',by omega⟩

private theorem sameWord {t r s : ℕ} (hr : 4^(t+1) ∣ r) (hs : 4^(t+1) ∣ s)
    (he : r % 100^t = s % 100^t) (hq : r / 100^t / 4 = s / 100^t / 4) :
    r = s := by
  wlog h : r ≤ s generalizing r s
  · exact (this hs hr he.symm hq.symm (by omega)).symm
  have h1 := Nat.mod_add_div r (100^t)
  have h2 := Nat.mod_add_div s (100^t)
  have h3 : s-r = 100^t * (s / 100^t - r / 100^t) := by
    rw [Nat.mul_sub]
    omega
  have hd : 4^(t+1) ∣ s-r := Nat.dvd_sub hs hr
  rw [h3, pow_succ] at hd
  conv at hd => rhs; lhs; rw [show (100:ℕ)^t = 4^t * 25^t by rw [← mul_pow]; rfl]
  rw [mul_assoc, mul_dvd_mul_iff_left (by positivity : (4:ℕ)^t ≠ 0)] at hd
  have hc : Nat.Coprime 4 (25^t) := (show Nat.Coprime 4 25 by decide).pow_right _
  have hv := hc.dvd_of_dvd_mul_left hd
  have hl : r / 100^t ≤ s / 100^t := Nat.div_le_div_right h
  have hh : s / 100^t = r / 100^t := by omega
  rw [hh] at h2
  omega


private theorem count (t x : ℕ) : (words t x).card ≤ 2^x * 24^t := by
  induction t generalizing x with
  | zero =>
    have h := card_le_card (filter_subset (fun r => 4^0 ∣ r ∧ low 0 r ≤ x) (range (100^0)))
    rw [card_range, pow_zero] at h
    exact h.trans (show 0 < 2^x * 24^0 by positivity)
  | succ t ih =>
    let S := words (t+1) x
    let P (r : ℕ) := r / 100^t < 8
    let A := S.filter P
    let B := S.filter fun r => ¬P r
    let f (r : ℕ) := (r % 100^t, r / 100^t / 4)
    have inj : Set.InjOn f (S : Set ℕ) := by
      intro r hr s hs he
      simp only [f,Prod.mk.injEq] at he
      exact sameWord (mem_filter.mp hr).2.1 (mem_filter.mp hs).2.1 he.1 he.2
    have lowBound : A.card ≤ 2^x * 24^t := by
      by_cases hx : x = 0
      · have he : A = ∅ := by
          apply eq_empty_of_forall_notMem
          intro r hr
          obtain ⟨hrs,hp⟩ := mem_filter.mp hr
          exact (Nat.ne_of_gt ((splitWord hrs).2.2 hp).1) hx
        rw [he,card_empty]
        omega
      have hh : A.card ≤ ((words t (x-1)) ×ˢ (range 2)).card := by
        apply card_le_card_of_injOn f
        · intro r hr
          obtain ⟨hrs,hp⟩ := mem_filter.mp hr
          unfold P at hp
          exact mem_product.mpr ⟨((splitWord hrs).2.2 hp).2,mem_range.mpr
            (show r / 100^t / 4 < 2 by omega)⟩
        · exact inj.mono (filter_subset _ _)
      rw [card_product,card_range] at hh
      refine hh.trans ((Nat.mul_le_mul_right _ (ih _)).trans ?_)
      rw [show (2:ℕ)^(x-1)*24^t*2 = 2^x*24^t by
        rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]]
    have highBound : B.card ≤ 2^x * 24^t * 23 := by
      have hh : B.card ≤ ((words t x) ×ˢ (Ico 2 25)).card := by
        apply card_le_card_of_injOn f
        · intro r hr
          obtain ⟨hrs,hp⟩ := mem_filter.mp hr
          unfold P at hp
          obtain ⟨hq,hm,_⟩ := splitWord hrs
          exact mem_product.mpr ⟨hm,mem_Ico.mpr
            (show 2 ≤ r / 100^t / 4 ∧ r / 100^t / 4 < 25 by omega)⟩
        · exact inj.mono (filter_subset _ _)
      rw [card_product, Nat.card_Ico] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (ih _))
    have hsum : A.card + B.card = S.card := card_filter_add_card_filter_not P
    change S.card ≤ _
    rw [pow_succ 24, ← mul_assoc]
    omega


-- Raise a putative period to the fourth power so LTE applies to 16.
private theorem gap {i j t : ℕ} (h : i < j) (he : 2^i % 100^t = 2^j % 100^t) :
    5^(2*t-1) ≤ j-i := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := j-i
  have hd : d ≠ 0 := by unfold d; omega
  have hdiv : 5^(2*t) ∣ (100:ℕ)^t := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by decide) _
  have hm : 2^i * 1 ≡ 2^i * 2^d [MOD 5^(2*t)] := by
    rw [mul_one, ← pow_add, show i+d=j by unfold d; omega]
    exact Nat.ModEq.of_dvd hdiv (show 2^i ≡ 2^j [MOD 100^t] from he)
  have hc : Nat.Coprime (5^(2*t)) (2^i) :=
    ((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _
  have hp := (Nat.ModEq.cancel_left_of_coprime hc hm).pow 4
  rw [one_pow, ← pow_mul, mul_comm d 4, pow_mul 2 4, show (2:ℕ)^4 = 16 by decide] at hp
  have hlt : 1 < (16:ℕ)^d := one_lt_pow₀ (by decide) hd
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mp hp.dvd'
  have hl := padicValNat.pow_sub_pow (show Odd 5 by decide)
    (show (1:ℕ) < 16 by decide) (by decide) (by decide) hd
  rw [one_pow] at hl
  have hh : padicValNat 5 (16-1) = 1 := by
    have hu : ¬2 ≤ padicValNat 5 (16-1) := by
      rw [← padicValNat_dvd_iff_le (by decide : (16:ℕ)-1 ≠ 0)]
      decide
    have hl' : 1 ≤ padicValNat 5 (16-1) := by
      rw [← padicValNat_dvd_iff_le (by decide : (16:ℕ)-1 ≠ 0)]
      decide
    omega
  rw [hl,hh] at hv
  have hh' : 5^(2*t-1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
  exact Nat.le_of_dvd (by omega : 0 < d) hh'

private theorem suffix {t n : ℕ} (hn : 7*t ≤ n) :
    4^t ∣ 2^n % 100^t ∧ zeros (2^n) = low t (2^n % 100^t) + zeros (2^n / 100^t) := by
  have he : 100^t ≤ (2:ℕ)^n := calc
    _ ≤ (2^7)^t := Nat.pow_le_pow_left (by decide) _
    _ = (2:ℕ)^(7*t) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
  have hd : 4^t ∣ 2^n := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_dvd_pow 2 (by omega)
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd (show 4 ∣ 100 by decide) t)]
    exact Nat.mod_eq_zero_of_dvd hd
  · have hh := separate (Nat.mod_lt (2^n) (by positivity : 0 < (100:ℕ)^t))
      (Nat.div_pos he (by positivity))
    rw [Nat.mod_add_div] at hh
    exact hh


def candidates (t x L : ℕ) :=
  (Ico L (L+5^(2*t-1))).filter (fun n => low t (2^n % 100^t) ≤ x)

theorem sparse (t x L : ℕ) (hl : 7*t ≤ L) :
    (candidates t x L).card ≤ 2^x * 24^t ∧
    ∀ n ∈ Ico L (L+5^(2*t-1)), zeros (2^n) ≤ x →
      n ∈ candidates t x L ∧ zeros (2^n / 100^t) ≤ x := by
  constructor
  · refine le_trans ?_ (count t x)
    apply card_le_card_of_injOn (fun n => 2^n % 100^t)
    · intro n hn
      obtain ⟨hi,hlo⟩ := mem_filter.mp hn
      have h := suffix (hl.trans (mem_Ico.mp hi).1)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),h.1,hlo⟩
    · intro i hi j hj he
      have h1 := mem_Ico.mp (mem_filter.mp hi).1
      have h2 := mem_Ico.mp (mem_filter.mp hj).1
      rcases lt_trichotomy i j with hij | hij | hij
      · have := gap hij he
        omega
      · exact hij
      · have := gap hij he.symm
        omega
  · intro n hn hz
    have := (suffix (hl.trans (mem_Ico.mp hn).1)).2
    exact ⟨mem_filter.mpr ⟨hn,by omega⟩,by omega⟩

end ZeroDigits

theorem OMA.solution : OMA.R_oeis_a027870_R1.H1 := by
  intro t x L h
  exact ZeroDigits.sparse t x L h
