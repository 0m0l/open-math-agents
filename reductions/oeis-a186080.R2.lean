import OMAStatements.S_oeis_a186080

/-!
# Fourth powers of decimal palindromes

The coefficient argument below completely classifies the shortest-width case
for palindromic roots. The second step rules out the other three widths for
palindromic roots, leaving the first step for nonpalindromic roots.

Problem: https://oeis.org/A186080
Related questions 3 and 4: https://oeis.org/A002778/a002778_2.pdf
-/

namespace OMA.R_oeis_a186080_R2

theorem palindromic_coefficients_eq {b : ℕ} (hb : 1 < b) {A B : List ℕ}
    (palA : A.Palindrome) (palB : B.Palindrome) (len : A.length = B.length)
    (digits : ∀ a ∈ B, a < b) (value : Nat.ofDigits b A = Nat.ofDigits b B) : A = B := by
  induction palA generalizing B with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | singleton a =>
    cases palB with
    | nil => simp at len
    | singleton d => simpa [Nat.ofDigits_singleton] using value
    | cons_concat d hm => simp at len
  | @cons_concat a A _ ih =>
    cases palB with
    | nil => simp at len
    | singleton d => simp at len
    | @cons_concat d B hm =>
      have len_mid : A.length = B.length := by simpa using len
      have hd : d < b := digits d (by simp)
      have inner_digits : ∀ x ∈ B, x < b := fun x hx => digits x (by simp [hx])
      have low : Nat.ofDigits b (d :: B) < b ^ (B.length + 1) :=
        Nat.ofDigits_lt_base_pow_length hb (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd
          · exact inner_digits x hx)
      have expand (c : ℕ) (L : List ℕ) :
          Nat.ofDigits b (c :: (L ++ [c])) =
            Nat.ofDigits b (c :: L) + b ^ (L.length + 1) * c := by
        change Nat.ofDigits b ((c :: L) ++ [c]) = _
        rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_cons]
      have high := value
      rw [expand, expand, len_mid] at high
      have le : a ≤ d := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left (b ^ (B.length + 1)) h
        rw [Nat.mul_succ] at hmul
        omega
      have ha : a < b := lt_of_le_of_lt le hd
      have same := congrArg (· % b) value
      simp [Nat.ofDigits_cons, Nat.add_mod, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hd] at same
      subst d
      have mid : Nat.ofDigits b A = Nat.ofDigits b B := by
        have hmid := Nat.add_right_cancel high
        simp only [Nat.ofDigits_cons, Nat.add_left_cancel_iff] at hmid
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) hmid
      rw [ih hm len_mid inner_digits mid]

private theorem value_ofFn {m : ℕ} (a : Fin m → ℕ) (b : ℕ) :
    Nat.ofDigits b (List.ofFn a) = ∑ i, a i * b ^ i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem rev_values {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).Palindrome ↔ ∀ i, f i.rev = f i := by
  constructor
  · intro hp i
    have hr := congrArg (fun L : List ℕ => L[i.val]?) hp.reverse_eq
    have h₁ : i.val < (List.ofFn f).reverse.length := by simp
    have h₂ : i.val < (List.ofFn f).length := by simp
    rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at hr
    simp only [Option.some.injEq, List.getElem_reverse, List.getElem_ofFn] at hr
    convert hr using 1
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  · intro h
    apply List.Palindrome.of_reverse_eq
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    have hm : i < m := by simpa using hi
    convert h ⟨i, hm⟩ using 1
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega

theorem small_fourth_coefficients (k d : ℕ) (hk : 0 < k)
    (hp : (Nat.digits 10 k).Palindrome) (hf : (Nat.digits 10 (k^4)).Palindrome)
    (hl : (Nat.digits 10 k).length = d+1) (hm : (Nat.digits 10 (k^4)).length = 4*d+1) :
    ∃ a : Fin (d+1) → ℕ, (∀ i, a i.rev = a i) ∧ 0 < a 0 ∧
      k = ∑ i, a i*10^i.val ∧ ∀ j : ℕ,
      (∑ t : Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1),
        if t.1.val+t.2.1.val+t.2.2.1.val+t.2.2.2.val=j then
          a t.1*a t.2.1*a t.2.2.1*a t.2.2.2 else 0) < 10 := by
  let a : Fin (d+1) → ℕ := fun i => (Nat.digits 10 k)[i.val]'(by omega)
  have ha : List.ofFn a = Nat.digits 10 k := by
    apply List.ext_getElem (by simpa using hl.symm)
    intro i _ _
    simp only [List.getElem_ofFn, a]
  have hs := (rev_values a).mp (ha ▸ hp)
  have hv : k = ∑ i, a i*10^i.val := by rw [← value_ofFn, ha, Nat.ofDigits_digits]
  have hap : 0 < a 0 := by
    have hn := Nat.getLast_digit_ne_zero 10 hk.ne'
    rw [List.getLast_eq_getElem] at hn
    rw [← hs 0, Fin.rev_zero]
    change 0 < (Nat.digits 10 k)[d]
    have hx : (Nat.digits 10 k).length - 1 = d := by omega
    simpa [hx, Nat.pos_iff_ne_zero] using hn
  refine ⟨a,hs,hap,hv,?_⟩
  let Q := Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1)
  let idx (t : Q) : ℕ := t.1.val+t.2.1.val+t.2.2.1.val+t.2.2.2.val
  let w (t : Q) : ℕ := a t.1*a t.2.1*a t.2.2.1*a t.2.2.2
  let C (j : ℕ) : ℕ := ∑ t : Q, if idx t = j then w t else 0
  have bound (t : Q) : idx t < 4*d+1 := by
    have := t.1.isLt
    have := t.2.1.isLt
    have := t.2.2.1.isLt
    have := t.2.2.2.isLt
    dsimp [idx]; omega
  let c : Fin (4*d+1) → ℕ := fun j => C j.val
  have hc : (List.ofFn c).Palindrome := by
    apply (rev_values c).mpr
    intro j
    let e : Q ≃ Q := Fin.revPerm.prodCongr (Fin.revPerm.prodCongr (Fin.revPerm.prodCongr Fin.revPerm))
    apply Fintype.sum_equiv e
    rintro ⟨i₀,i₁,i₂,i₃⟩
    change (if _ = j.rev.val then _ else 0) =
      (if i₀.rev.val+i₁.rev.val+i₂.rev.val+i₃.rev.val=j.val then
        a i₀.rev*a i₁.rev*a i₂.rev*a i₃.rev else 0)
    simp only [hs, Fin.val_rev]
    dsimp [idx,w]
    split <;> split <;> first | rfl | omega
  have hcval : Nat.ofDigits 10 (List.ofFn c) = k^4 := by
    rw [value_ofFn]
    change (∑ j : Fin (4*d+1), (∑ t : Q, if idx t=j.val then w t else 0)*10^j.val) = k^4
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : Q, w t*10^(idx t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single (⟨idx t, bound t⟩ : Fin (4*d+1))]
        · simp
        · intro i _ hi
          have hij : idx t ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [hij]
        · simp
      _ = k^4 := by
        rw [hv]
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
          Fintype.sum_prod_type, Q, idx, w, pow_add]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro m _
        ring
  have heq : List.ofFn c = Nat.digits 10 (k^4) :=
    palindromic_coefficients_eq (by decide : 1 < 10) hc hf (by simpa using hm.symm)
      (fun _ hx => Nat.digits_lt_base (by decide) hx) (by rwa [Nat.ofDigits_digits])
  intro j
  change C j < 10
  by_cases hj : j < 4*d+1
  · have hmem : c ⟨j,hj⟩ ∈ List.ofFn c := List.mem_ofFn.mpr ⟨_,rfl⟩
    exact Nat.digits_lt_base (by decide) (heq ▸ hmem)
  · have hnone (t : Q) : idx t ≠ j := by have := bound t; omega
    simp [C,hnone]

open Finset

theorem small_fourfold_digits {d : ℕ} (a : Fin (d + 1) → ℕ)
    (hsym : ∀ i, a i.rev = a i) (hpos : 0 < a 0)
    (hcoeff : ∀ j : ℕ,
      (∑ t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) × Fin (d + 1),
        if t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.val = j then
          a t.1 * a t.2.1 * a t.2.2.1 * a t.2.2.2 else 0) < 10) :
    (∑ i, a i * 10 ^ i.val) = 1 ∨ (∑ i, a i * 10 ^ i.val) = 10 ^ d + 1 := by
  classical
  let term (j : ℕ) (t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) :=
    if t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.val = j then
      a t.1 * a t.2.1 * a t.2.2.1 * a t.2.2.2 else 0
  change ∀ j, (∑ t, term j t) < 10 at hcoeff
  have hzero : a 0 = 1 := by
    have h := Finset.single_le_sum (f := term 0)
      (fun t _ => Nat.zero_le (term 0 t)) (Finset.mem_univ (0, 0, 0, 0))
    have hsmall := lt_of_le_of_lt h (hcoeff 0)
    simp [term] at hsmall
    by_contra hn
    have htwo : 2 ≤ a 0 := by omega
    have : 2 * 2 * 2 * 2 ≤ a 0 * a 0 * a 0 * a 0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul htwo htwo) htwo) htwo
    omega
  by_cases hd : d = 0
  · subst d
    left
    simp [hzero]
  right
  have hlast : a (Fin.last d) = 1 := by simpa [hzero] using hsym 0
  have h0l : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro he
    exact hd (by simpa using (congrArg Fin.val he).symm)
  have hinterior (i : Fin (d + 1)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) : a i = 0 := by
    by_contra hnonzero
    have hai : 1 ≤ a i := Nat.one_le_iff_ne_zero.mpr hnonzero
    let l := Fin.last d
    let w : Finset (Fin (d + 1) × Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) :=
      {(0, 0, i, l), (0, 0, l, i), (0, i, 0, l), (0, l, 0, i),
       (0, i, l, 0), (0, l, i, 0), (i, 0, 0, l), (l, 0, 0, i),
       (i, 0, l, 0), (l, 0, i, 0), (i, l, 0, 0), (l, i, 0, 0)}
    have hw : w.card = 12 := by
      simp [w, l, hi0, hi0.symm, hil, hil.symm, h0l, h0l.symm]
    have hones : ∀ t ∈ w, 1 ≤ term (i.val + d) t := by
      intro t ht
      simp only [w, mem_insert, mem_singleton] at ht
      rcases ht with h | h | h | h | h | h | h | h | h | h | h | h <;> subst t <;>
        simpa [term, l, hzero, hlast, Nat.add_comm] using hai
    have hle : (∑ t ∈ w, (1 : ℕ)) ≤ ∑ t, term (i.val + d) t :=
      (Finset.sum_le_sum hones).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ w)
          (fun t _ _ => Nat.zero_le (term (i.val + d) t)))
    simp [hw] at hle
    have := hcoeff (i.val + d)
    omega
  have hrestrict :
      (∑ i ∈ ({0, Fin.last d} : Finset (Fin (d + 1))), a i * 10 ^ i.val) =
        ∑ i, a i * 10 ^ i.val := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [hinterior i hi.1 hi.2]
  rw [← hrestrict]
  simp [hzero, hlast, h0l, Nat.add_comm]

theorem same_length_classifies (k d : ℕ) (hk : 0 < k)
    (hp : (Nat.digits 10 k).Palindrome) (hf : (Nat.digits 10 (k^4)).Palindrome)
    (hl : (Nat.digits 10 k).length = d+1) (hm : (Nat.digits 10 (k^4)).length = 4*d+1) :
    k = 1 ∨ k = 10^d+1 := by
  obtain ⟨a,hs,hap,hv,hc⟩ := small_fourth_coefficients k d hk hp hf hl hm
  rw [hv]
  exact small_fourfold_digits a hs hap hc

/-- Exclude nonpalindromic roots. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ¬ OMA.S_oeis_a186080.IsPalindrome k →
  ¬ OMA.S_oeis_a186080.IsPalindrome (k^4)

/-- A palindromic root with palindromic fourth power has shortest possible power width. -/
def H2 : Prop := ∀ k d : ℕ, (Nat.digits 10 k).length = d+1 →
  OMA.S_oeis_a186080.IsPalindrome k → OMA.S_oeis_a186080.IsPalindrome (k^4) →
  (Nat.digits 10 (k^4)).length = 4*d+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186080.main := by
  intro h₁ h₂ k hk hp4
  have hlpos : 0 < (Nat.digits 10 k).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) k).mpr (by simp only [pow_zero]; omega)
  let d := (Nat.digits 10 k).length - 1
  have hL : (Nat.digits 10 k).length = d+1 := by dsimp [d]; omega
  by_cases hp : OMA.S_oeis_a186080.IsPalindrome k
  · obtain h | h := same_length_classifies k d hk (List.Palindrome.of_reverse_eq hp)
      (List.Palindrome.of_reverse_eq hp4) hL (h₂ k d hL hp hp4)
    · exact Or.inl h
    · by_cases hd : d=0
      · have hk2 : k=2 := by simpa [hd] using h
        have hbad : ¬OMA.S_oeis_a186080.IsPalindrome (2^4) := by
          change ¬(Nat.digits 10 16).reverse = Nat.digits 10 16
          decide
        exact (hbad (hk2 ▸ hp4)).elim
      · exact Or.inr ⟨d, by omega, h⟩
  · exact (h₁ k hk hp hp4).elim

end OMA.R_oeis_a186080_R2
