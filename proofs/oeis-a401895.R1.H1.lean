import OMAReductions.R_oeis_a401895_R1

open Nat Finset List Fin
-- Credit: @jiyongparkphysics
-- Background: M. F. Ezerman et al., On Polynomial Pairs of Integers (2015),
-- Propositions 10 and 14. The proof below specializes the no-carry argument to repdigits.

lemma shell_rigid (d : ℕ) (hd : d < 10) (xs : List ℕ) (hp : Palindrome xs)
    (he : ofDigits (10 : ℕ) xs = ofDigits 10 (replicate xs.length d)) :
    xs = replicate xs.length d := by
  induction hp with
  | nil => rfl
  | singleton x =>
    simpa using he
  | @cons_concat a l pal ih =>
    let mid := replicate l.length d
    have rep : replicate (a :: (l ++ [a])).length d = d :: (mid ++ [d]) := by
      simp only [length_cons, length_append, length_nil, zero_add]
      rw [replicate_succ, replicate_succ']
    rw [rep] at he ⊢
    simp only [ofDigits_cons, ofDigits_append, ofDigits_nil, mul_zero,
      add_zero] at he
    have hml : mid.length = l.length := length_replicate
    rw [hml] at he
    have hsmall : ofDigits 10 mid < 10 ^ l.length := by
      rw [← hml]
      apply ofDigits_lt_base_pow_length (by decide)
      intro x hx
      have hxd : x = d := (mem_replicate.mp hx).2
      simpa [hxd] using hd
    have had : a ≤ d := by
      by_contra! ha
      have hgap := mul_le_mul_left (10 ^ l.length) (show d+1 ≤ a by omega)
      rw [mul_add, Nat.mul_one] at hgap
      omega
    have heq : a = d := by omega
    subst a
    have hmid : ofDigits 10 l = ofDigits 10 mid := by omega
    exact congrArg (fun z => d :: (z ++ [d])) (ih hmid)

lemma autocorr_impossible (j d : ℕ) (hj : 0 < j) (hd : 0 < d) (v : Fin (j+1) → ℕ)
    (endpoint : v 0 * v (last j) = d) (center : (∑ i, v i * v i) = d) : False := by
  have hne : (0 : Fin (j+1)) ≠ last j := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = j at h'
    omega
  have hp : (∑ i ∈ ({0, last j} : Finset (Fin (j+1))), v i * v i) ≤ ∑ i, v i * v i :=
    sum_le_sum_of_subset (subset_univ _)
  simp [hne] at hp
  rw [center] at hp
  have h := two_mul_le_add_sq (v 0) (v (last j))
  nlinarith [h, hp, endpoint]

open Finset

namespace DigitAutocorrelation

private lemma evalVector {m : ℕ} (v : Fin m → ℕ) :
    ofDigits 10 (ofFn v) = ∑ i, v i * 10 ^ i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ofFn_succ, ofDigits_cons, sum_univ_succ, ih, mul_sum]
    simp only [val_zero, pow_zero, mul_one, val_succ, pow_succ]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)

private lemma reverseVector {m : ℕ} (v : Fin m → ℕ) :
    (ofFn v).reverse = ofFn (fun i => v i.rev) := by
  apply ext_getElem
  · simp
  · intro i h1 h2
    simp [getElem_reverse, Fin.rev]
    apply congrArg v
    apply Fin.ext
    dsimp
    omega

private def position {j : ℕ} (i h : Fin (j+1)) : Fin (2*j+1) :=
  ⟨i.val + (j-h.val), by have := i.isLt; omega⟩

private def corr {j : ℕ} (v : Fin (j+1) → ℕ) (k : Fin (2*j+1)) : ℕ :=
  ∑ i, ∑ h, if k = position i h then v i * v h else 0

private lemma mirror {j : ℕ} (v : Fin (j+1) → ℕ) (k : Fin (2*j+1)) :
    corr v k.rev = corr v k := by
  unfold corr
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro h _
  have he : k.rev = position h i ↔ k = position i h := by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.rev, position]
    have := i.isLt
    have := h.isLt
    have := k.isLt
    omega
  simp [he, mul_comm]

private lemma productVector {j : ℕ} (v : Fin (j+1) → ℕ) :
    ofDigits 10 (ofFn (corr v)) =
      ofDigits 10 (ofFn v) * ofDigits 10 (ofFn v).reverse := by
  rw [reverseVector, evalVector, evalVector, evalVector]
  have hre : (∑ i : Fin (j+1), v i.rev * 10^i.val) =
      ∑ h : Fin (j+1), v h * 10^(j-h.val) := by
    rw [← Equiv.sum_comp revPerm]
    simp [revPerm, rev_rev, val_rev]
  rw [hre, sum_mul]
  simp_rw [mul_sum]
  calc
    _ = ∑ k : Fin (2*j+1), ∑ i : Fin (j+1), ∑ h : Fin (j+1),
           if k = position i h then v i * v h * 10^k.val else 0 := by
      simp only [corr, sum_mul, ite_mul, zero_mul]
    _ = ∑ i : Fin (j+1), ∑ h : Fin (j+1), ∑ k : Fin (2*j+1),
           if k = position i h then v i * v h * 10^k.val else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      simp [position, pow_add, mul_left_comm, mul_assoc]

private lemma centerCoeff {j : ℕ} (v : Fin (j+1) → ℕ) :
    corr v ⟨j, by omega⟩ = ∑ i, v i * v i := by
  unfold corr
  apply sum_congr rfl
  intro i _
  have he (h : Fin (j+1)) : (⟨j, by omega⟩ : Fin (2*j+1)) = position i h ↔ h = i := by
    rw [Fin.ext_iff, Fin.ext_iff]
    dsimp [position]
    have := h.isLt
    omega
  simp [he]

private lemma endCoeff {j : ℕ} (v : Fin (j+1) → ℕ) :
    corr v 0 = v 0 * v (last j) := by
  unfold corr
  have he (i h : Fin (j+1)) : (0 : Fin (2*j+1)) = position i h ↔ i = 0 ∧ h = last j := by
    simp only [Fin.ext_iff, position, val_zero, val_last]
    have := h.isLt
    omega
  simp_rw [he, ite_and]
  simp

theorem convolution_obstruction
    (rigid : ∀ (d : ℕ), d < 10 → ∀ xs : List ℕ, Palindrome xs →
      ofDigits 10 xs = ofDigits 10 (replicate xs.length d) →
      xs = replicate xs.length d)
    (impossible : ∀ (j d : ℕ), 0 < j → 0 < d → ∀ v : Fin (j+1) → ℕ,
      v 0 * v (last j) = d → (∑ i, v i * v i) = d → False)
    (ds : List ℕ) (j d : ℕ) (hlen : ds.length=j+1) (hj : 0<j) (hd : 0<d) (hd' : d<10)
    (prod : ofDigits 10 ds * ofDigits 10 ds.reverse =
      ofDigits 10 (replicate (2*j+1) d)) : False := by
  let v (i : Fin (j+1)) := ds[i.val]'(by have := i.isLt; omega)
  have hv : ofFn v = ds := by
    apply ext_getElem
    · simpa using hlen.symm
    · intro i hi hj'
      rw [List.getElem_ofFn]
  have hp : Palindrome (ofFn (corr v)) := by
    apply Palindrome.iff_reverse_eq.mpr
    rw [reverseVector]
    simp [mirror]
  have he := rigid d hd' (ofFn (corr v)) hp (by
    rw [productVector, hv, length_ofFn]
    exact prod)
  have uniform (i : Fin (2*j+1)) : corr v i = d := by
    have hm : corr v i ∈ ofFn (corr v) := mem_ofFn.mpr ⟨i, rfl⟩
    rw [he] at hm
    exact eq_of_mem_replicate hm
  apply impossible j d hj hd v
  · rw [← endCoeff]
    exact uniform 0
  · rw [← centerCoeff]
    exact uniform _

end DigitAutocorrelation

open OMA.S_oeis_a401895
open OMA.R_oeis_a401895_R1

namespace OddRepdigit

-- The digit-polynomial obstruction is separated so the length and digit cases can be checked alone.
theorem of_convolution
    (obstruction : ∀ (ds : List ℕ) (j d : ℕ), ds.length = j+1 → 0<j → 0<d → d<10 →
      ofDigits 10 ds * ofDigits 10 ds.reverse =
        ofDigits 10 (replicate (2*j+1) d) → False) :
    OMA.R_oeis_a401895_R1.H1 := by
  intro n d j hn hd hsmall he
  obtain ⟨a,u,hu⟩ := exists_cons_of_ne_nil
    (digits_ne_nil_iff_ne_zero.mpr (by omega : n ≠ 0) : digits 10 n ≠ [])
  obtain ⟨b,v,hv⟩ := exists_cons_of_ne_nil (show (digits 10 n).reverse ≠ [] by simp [hu])
  have hbds : digits 10 n = v.reverse ++ [b] := by simpa using congrArg reverse hv
  have hrds : (digits 10 n).reverse = u.reverse ++ [a] := by simp [hu]
  have len : v.length = u.length := by
    have e := congrArg List.length hv
    simpa [hu] using e.symm
  have small : ∀ x ∈ digits 10 n, x < 10 := fun _ h => digits_lt_base (by decide) h
  have nval := ofDigits_digits 10 n
  have nunit : n%10 = a := by
    rw [← nval, hu, ofDigits_cons]
    simpa [add_mul_mod_self_left] using mod_eq_of_lt (small a (hu ▸ mem_cons_self))
  have runit : R n%10 = b := by
    have hb : b < 10 := small b (by simp [hbds])
    simp [R,hv,ofDigits_cons,add_mul_mod_self_left,mod_eq_of_lt hb]
  let P := 10^u.length
  have N : b*P ≤ n ∧ n < (b+1)*P := by
    have := last_bounds v.reverse b (fun x hx => small x (by rw [hbds]; exact mem_append_left _ hx))
    simpa only [← hbds, nval, length_reverse, len, P] using this
  have M : a*P ≤ R n ∧ R n < (a+1)*P := by
    have := last_bounds u.reverse a (fun x hx => small x (by rw [hu]; exact mem_cons_of_mem _ (mem_reverse.mp hx)))
    simpa only [← hrds, R, length_reverse,P] using this
  have value : n*R n = ofDigits 10 (replicate (2*j+1) d) := by
    simpa only [ofDigits_digits] using congrArg (ofDigits (10 : ℕ)) he
  have units : (a*b)%10 = d := by
    have eq := congrArg (· % 10) value
    rw [replicate_succ, ofDigits_cons, add_mul_mod_self_left,
      mod_eq_of_lt hsmall, mul_mod, nunit, runit] at eq
    exact eq
  have ha : a < 10 := nunit ▸ mod_lt _ (by decide)
  have hb : b < 10 := runit ▸ mod_lt _ (by decide)
  have apos : 0 < a := by by_contra! hz; simp [show a = 0 by omega] at units; omega
  have bpos : 0 < b := by by_contra! hz; simp [show b = 0 by omega] at units; omega
  have boundlo : (b*a)*(P*P) ≤ n*R n := by simpa only [Nat.mul_mul_mul_comm] using Nat.mul_le_mul N.1 M.1
  have boundhi : n*R n < ((b+1)*(a+1))*(P*P) := by
    convert Nat.mul_lt_mul_of_lt_of_lt N.2 M.2 using 1; ring
  have lo : 10^(2*u.length) ≤ n*R n := by
    rw [mul_comm 2, pow_mul, pow_two]
    dsimp only [P] at boundlo
    exact (Nat.le_mul_of_pos_left _ (mul_pos bpos apos)).trans boundlo
  have hi : n*R n < 10^(2*(u.length+1)) := by
    have cap : (b+1)*(a+1) ≤ 100 := Nat.mul_le_mul (by omega : b+1 ≤ 10) (by omega : a+1 ≤ 10)
    calc
      _ < _ := boundhi
      _ ≤ 100 * (P*P) := mul_le_mul_right _ cap
      _ = _ := by rw [mul_comm 2,pow_mul,pow_succ (10:ℕ) u.length]; dsimp only [P]; ring
  have lowLen := (lt_digits_length_iff (by decide : 1<10) _).mpr lo
  have highLen := (digits_length_le_iff (by decide : 1<10) _).mpr hi
  rw [he,length_replicate] at lowLen highLen
  have lengths : j = u.length := by omega
  by_cases hj : 0 < j
  · apply obstruction (digits 10 n) j d (by simp [hu,lengths]) hj hd hsmall
    simpa only [ofDigits_digits,R] using value
  · have hj0 : j = 0 := by omega
    have hu0 : u = [] := length_eq_zero_iff.mp (by omega)
    have hna : n = a := by simpa [hu,hu0] using nval.symm
    have rev : R n = n := by simp [R,hu,hu0,hna.symm]
    simp [hj0,rev] at value
    nlinarith

end OddRepdigit

theorem OMA.solution : OMA.R_oeis_a401895_R1.H1 :=
  OddRepdigit.of_convolution (DigitAutocorrelation.convolution_obstruction shell_rigid autocorr_impossible)
