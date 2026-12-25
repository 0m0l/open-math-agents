import OMAReductions.R_oeis_a320722_R1

/-! Each smooth digit product has a least preimage. At persistence at least
two it cannot be divisible by 15, so its factorization is supported on one
of two lists of five primes. -/

namespace Base15Persistence
open OMA.S_oeis_a320722

private theorem reach_of_pos {n : ℕ} (h : 0 < pers n) :
    {k : ℕ | dp^[k] n < 15}.Nonempty := by
  by_contra hn
  rw [pers, Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at h
  omega

private theorem first_hit {n : ℕ} (h : {k : ℕ | dp^[k] n < 15}.Nonempty) :
    dp^[pers n] n < 15 := Nat.sInf_mem h

private theorem before_hit {n k : ℕ} (h : dp^[k] n < 15) : pers n ≤ k :=
  Nat.sInf_le (s := {a : ℕ | dp^[a] n < 15}) h

private theorem large_of_pos {n : ℕ} (h : 0 < pers n) : 15 ≤ n := by
  by_contra! hs
  have := before_hit (n := n) (k := 0) hs
  omega

private theorem shift {n : ℕ} (hn : 15 ≤ n)
    (h : {k : ℕ | dp^[k] n < 15}.Nonempty) : pers n = pers (dp n) + 1 := by
  have hit := first_hit h
  cases k : pers n with
  | zero => rw [k] at hit; exact False.elim ((Nat.not_lt_of_ge hn) hit)
  | succ t =>
    rw [k, Function.iterate_succ_apply] at hit
    have hmin := before_hit hit
    have reach : {i : ℕ | dp^[i] (dp n) < 15}.Nonempty := ⟨t, hit⟩
    have back := first_hit reach
    have orig : dp^[pers (dp n) + 1] n < 15 := by
      rwa [Function.iterate_succ_apply]
    have := before_hit orig
    omega

private theorem digit_product_smooth {n : ℕ} (hn : dp n ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∣ dp n → p < 15 := by
  intro p hp hd
  have factor : ∀ L : List ℕ, L.prod ≠ 0 → p ∣ L.prod →
      (∀ d ∈ L, d < 15) → p < 15 := by
    intro L
    induction L with
    | nil => exact fun _ h _ => False.elim (hp.not_dvd_one h)
    | cons d L ih =>
      simp only [List.prod_cons, mul_ne_zero_iff]
      rintro ⟨hd0,hL⟩ hdiv digits
      rcases hp.dvd_mul.mp hdiv with h | h
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h).trans_lt (digits d (by simp))
      · exact ih hL h fun x hx => digits x (by simp [hx])
  exact factor _ hn hd fun _ h => Nat.digits_lt_base (by decide : 1 < 15) h

private theorem realize {m : ℕ} (hm : m ≠ 0)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p < 15) : ∃ n, dp n = m := by
  use Nat.ofDigits 15 m.primeFactorsList
  rw [dp, Nat.digits_ofDigits, Nat.prod_primeFactorsList hm]
  · decide
  · exact fun p hp => smooth p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
  · intro h
    exact (Nat.prime_of_mem_primeFactorsList (List.getLast_mem h)).ne_zero

private theorem bijection (j : ℕ) (hj : 2 ≤ j) :
    Set.BijOn dp {n : ℕ | IsReduced n ∧ pers n = j + 1}
      {m : ℕ | (∀ p : ℕ, p.Prime → p ∣ m → p < 15) ∧ pers m = j} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨_,h⟩ := hn
    have pos : 0 < pers n := by omega
    have hs := shift (large_of_pos pos) (reach_of_pos pos)
    have hj' : pers (dp n) = j := by omega
    have large := large_of_pos (n := dp n) (by omega)
    exact ⟨digit_product_smooth (by omega), hj'⟩
  · intro a ha b hb he
    exact le_antisymm (ha.1 b he.symm) (hb.1 a he)
  · intro m hm
    obtain ⟨smooth,hm⟩ := hm
    have pos : 0 < pers m := by omega
    have big := large_of_pos pos
    have ex := realize (m := m) (by omega) smooth
    let n := Nat.find ex
    have he : dp n = m := Nat.find_spec ex
    have hn : 15 ≤ n := by
      by_contra! h
      by_cases hz : n = 0
      · simp [hz,dp] at he
        omega
      · rw [dp,Nat.digits_of_lt 15 n hz h,List.prod_singleton] at he
        omega
    have reach := first_hit (reach_of_pos pos)
    have hit : dp^[pers m + 1] n < 15 := by rwa [Function.iterate_succ_apply,he]
    have hs := shift hn ⟨_,hit⟩
    refine ⟨n, ⟨?_, by simpa only [he,hm] using hs⟩, he⟩
    exact fun x hx => Nat.find_min' ex (hx.trans he)

private theorem no_fifteen {m : ℕ} (h : 2 ≤ pers m) : ¬15 ∣ m := by
  intro dvd
  have big := large_of_pos (n := m) (by omega)
  have dz : dp m = 0 := by
    rw [dp, Nat.digits_def' (by decide) (by omega), Nat.mod_eq_zero_of_dvd dvd]
    simp
  have early := before_hit (n := m) (k := 1) (by simpa only [Function.iterate_one,dz] using (by decide : 0 < 15))
  omega

private def slots (useThree : Bool) : Fin 5 → ℕ :=
  ![2, if useThree then 3 else 5, 7, 11, 13]

private theorem cover {m p : ℕ} (smooth : ∀ r : ℕ, r.Prime → r ∣ m → r < 15)
    (h : 2 ≤ pers m) (nonzero : m.factorization p ≠ 0) :
    ∃ i, slots (decide (3 ∣ m)) i = p := by
  have hp : p.Prime := by
    by_contra hn
    exact nonzero (Nat.factorization_eq_zero_of_not_prime _ hn)
  have hd : p ∣ m := by
    by_contra hn
    exact nonzero (Nat.factorization_eq_zero_of_not_dvd hn)
  have small := smooth p hp hd
  have choices : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> norm_num at *
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,by simp [slots,hd]⟩
  · have hn : ¬3 ∣ m := by
      intro h3
      exact no_fifteen h ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd)
    exact ⟨1,by simp [slots,hn]⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem count_box (j B : ℕ) (hj : 2 ≤ j) :
    let T := {m : ℕ | ((∀ p : ℕ, p.Prime → p ∣ m → p < 15) ∧ pers m = j) ∧
      ∀ p : ℕ, m.factorization p ≤ B}
    T.Finite ∧ T.ncard ≤ 2 * (B+1)^5 := by
  classical
  intro T
  let code (m : T) : Bool × (Fin 5 → Fin (B+1)) :=
    (decide (3 ∣ m.val), fun i => ⟨m.val.factorization (slots (decide (3 ∣ m.val)) i),
      Nat.lt_succ_of_le (m.property.2 _)⟩)
  have inj : Function.Injective code := by
    intro a b hab
    have haj := a.property.1.2
    have hbj := b.property.1.2
    have ha := large_of_pos (n := a.val) (by omega)
    have hb := large_of_pos (n := b.val) (by omega)
    apply Subtype.ext
    apply Nat.factorization_inj (show a.val ≠ 0 by omega) (show b.val ≠ 0 by omega)
    ext p
    have flag : decide (3 ∣ a.val) = decide (3 ∣ b.val) := congrArg Prod.fst hab
    have entry (i : Fin 5) : a.val.factorization (slots (decide (3 ∣ a.val)) i) =
        b.val.factorization (slots (decide (3 ∣ b.val)) i) :=
      congrArg (fun z : Bool × (Fin 5 → Fin (B+1)) => (z.2 i).val) hab
    by_cases hz : a.val.factorization p = 0
    · by_cases hz' : b.val.factorization p = 0
      · exact hz.trans hz'.symm
      · obtain ⟨i,hi⟩ := cover b.property.1.1 (by omega) hz'
        simpa only [flag,hi] using entry i
    · obtain ⟨i,hi⟩ := cover a.property.1.1 (by omega) hz
      simpa only [← flag,hi] using entry i
  let : Finite T := Finite.of_injective code inj
  exact ⟨Set.toFinite _, by
    have bound := Nat.card_le_card_of_injective code inj
    simpa [Nat.card_prod,Nat.card_fun] using bound⟩

end Base15Persistence

open Base15Persistence in
theorem OMA.solution : OMA.R_oeis_a320722_R1.H1 := by
  intro j hj
  exact ⟨bijection j hj, fun B => count_box j B hj⟩
