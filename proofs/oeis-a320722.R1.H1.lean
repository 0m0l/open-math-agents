import OMAReductions.R_oeis_a320722_R1

/-!
# Multiplicative persistence and a refined count in base 15

Step H1 of OEIS A320722.R1. Credit: @William7743.
Source: https://oeis.org/A320722. The smooth-number correspondence was
suggested by @perturbedmuffin in parent desk note #535791.

The signed difference of the exponents of 3 and 5 determines both of
them. This improves the required count to (2B+1)(B+1)^4.
-/

open OMA.S_oeis_a320722
namespace BaseFifteen

lemma pers_le {n k : ℕ} (h : dp^[k] n < 15) : pers n ≤ k :=
  Nat.sInf_le (s := {j : ℕ | dp^[j] n < 15}) h

lemma small_pers {n : ℕ} (h : n < 15) : pers n = 0 :=
  Nat.eq_zero_of_le_zero (pers_le (k := 0) h)

lemma hit {n : ℕ} (h : 0 < pers n) : dp^[pers n] n < 15 := by
  by_cases he : {k : ℕ | dp^[k] n < 15}.Nonempty
  · exact Nat.sInf_mem he
  rw [pers,Set.not_nonempty_iff_eq_empty.mp he,Nat.sInf_empty] at h
  omega

/-- The first hitting time drops by one, whenever it is positive. -/
lemma drop {n : ℕ} (h : 0 < pers n) : pers (dp n) + 1 = pers n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have ht := hit h
  rw [hk,Function.iterate_succ_apply] at ht
  have hu := pers_le ht
  have hmin : pers n ≤ pers (dp n) + 1 := by
    apply pers_le
    rw [Function.iterate_succ_apply]
    exact Nat.sInf_mem (s := {j : ℕ | dp^[j] (dp n) < 15}) ⟨k,ht⟩
  omega

lemma lift {n : ℕ} (h : 0 < pers (dp n)) : pers n = pers (dp n) + 1 := by
  have ht : dp^[pers (dp n)+1] n < 15 := by
    rw [Function.iterate_succ_apply]
    exact hit h
  have hn : 15 ≤ n := by
    by_contra! hn
    have hsmall : dp n < 15 := by
      by_cases hz : n = 0
      · simp [dp,hz]
      · simpa [dp,Nat.digits_of_lt 15 n hz hn] using hn
    rw [small_pers hsmall] at h
    omega
  have hpos : 0 < pers n := by
    have hm : dp^[pers n] n < 15 :=
      Nat.sInf_mem (s := {j : ℕ | dp^[j] n < 15}) ⟨_,ht⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Function.iterate_zero_apply] at hm
    omega
  exact (drop hpos).symm

lemma avoid_fifteen (m : ℕ) (hm : 2 ≤ pers m) : ¬ 15 ∣ m := by
  intro hd
  have hpos : 0 < m := by
    by_contra! hh
    have := small_pers (show m < 15 by omega)
    omega
  have hz : dp m = 0 := by
    rw [dp,Nat.digits_def' (by decide : 1 < 15) hpos,Nat.mod_eq_zero_of_dvd hd]
    simp
  have he := drop (n := m) (by omega)
  rw [hz,small_pers (by decide : 0 < 15)] at he
  omega

lemma prod_smooth (xs : List ℕ) (hx : ∀ d ∈ xs, d < 15)
    (h0 : xs.prod ≠ 0) (p : ℕ) (hp : p.Prime) (hd : p ∣ xs.prod) : p < 15 := by
  induction xs with
  | nil => simp only [List.prod_nil] at hd; exact (hp.not_dvd_one hd).elim
  | cons d ds ih =>
    rw [List.prod_cons] at h0 hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)) h).trans_lt
        (hx d (by simp))
    exact ih (fun e he => hx e (by simp [he])) (right_ne_zero_of_mul h0) h

/-- Reading a list of prime factors as digits realizes any positive smooth product. -/
lemma realize (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p < 15) : ∃ n : ℕ, dp n = m := by
  refine ⟨Nat.ofDigits 15 m.primeFactorsList,?_⟩
  have hlt : ∀ d ∈ m.primeFactorsList, d < 15 := by
    intro d hd
    obtain ⟨hp,hdiv⟩ := (Nat.mem_primeFactorsList hm).mp hd
    exact hs d hp hdiv
  have hlast : ∀ h : m.primeFactorsList ≠ [], m.primeFactorsList.getLast h ≠ 0 :=
    fun h => (Nat.prime_of_mem_primeFactorsList (List.getLast_mem h)).ne_zero
  rw [dp,Nat.digits_ofDigits 15 (by decide) _ hlt hlast,Nat.prod_primeFactorsList hm]

lemma shift_bij (j : ℕ) (hj : 2 ≤ j) :
    Set.BijOn dp {n : ℕ | IsReduced n ∧ pers n = j+1}
      {m : ℕ | (∀ p : ℕ, p.Prime → p ∣ m → p < 15) ∧ pers m = j} := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have he : pers n = j+1 := hn.2
    have hdp := drop (n := n) (by omega)
    have hm : pers (dp n) = j := by omega
    have hne : dp n ≠ 0 := by
      intro hz
      rw [hz,small_pers (by decide : 0 < 15)] at hm
      omega
    exact ⟨prod_smooth _ (fun _ hd => Nat.digits_lt_base (by decide : 1 < 15) hd) hne,hm⟩
  · intro n hn m hm he
    exact le_antisymm (hn.1 m he.symm) (hm.1 n he)
  · intro m hm
    have he : pers m = j := hm.2
    have hne : m ≠ 0 := by
      intro hz
      rw [hz,small_pers (by decide : 0 < 15)] at he
      omega
    let n := sInf {a : ℕ | dp a = m}
    have hdm : dp n = m := Nat.sInf_mem (s := {a : ℕ | dp a = m}) (realize m hne hm.1)
    refine ⟨n,⟨?_,?_⟩,hdm⟩
    · intro a ha
      exact Nat.sInf_le (s := {b : ℕ | dp b = m}) (ha.trans hdm)
    · rw [lift (n := n) (by rw [hdm,he]; omega),hdm,he]

/-- There are four independent exponents and one signed difference.
Adding B shifts the possible differences from [-B,B] into [0,2B]. -/
def encode (B m : ℕ) : Fin (2*B+1) × (Fin 4 → Fin (B+1)) :=
  (⟨(B + m.factorization 3 - m.factorization 5) % (2*B+1),Nat.mod_lt _ (by omega)⟩,
    fun i => ⟨m.factorization (![2,7,11,13] i) % (B+1),Nat.mod_lt _ (by omega)⟩)

lemma zero_coordinate (m : ℕ) (h : ¬ 15 ∣ m) :
    m.factorization 3 = 0 ∨ m.factorization 5 = 0 := by
  by_cases hd : 3 ∣ m
  · right
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h5
    exact h ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hd h5)
  exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)

lemma outside (m : ℕ) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p < 15)
    (p : ℕ) (h : ¬ (p.Prime ∧ p < 15)) : m.factorization p = 0 := by
  by_cases hp : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun hd => h ⟨hp,hs p hp hd⟩
  exact Nat.factorization_eq_zero_of_not_prime _ hp

lemma recover (B m n : ℕ)
    (hm : ¬ 15 ∣ m) (hn : ¬ 15 ∣ n)
    (sm : ∀ p : ℕ, p.Prime → p ∣ m → p < 15)
    (sn : ∀ p : ℕ, p.Prime → p ∣ n → p < 15)
    (bm : ∀ p : ℕ, m.factorization p ≤ B)
    (bn : ∀ p : ℕ, n.factorization p ≤ B) (he : encode B m = encode B n) : m = n := by
  have h₁ := congrArg (fun x : Fin (2*B+1) × (Fin 4 → Fin (B+1)) => x.1.val) he
  change (B + m.factorization 3 - m.factorization 5) % (2*B+1) =
    (B + n.factorization 3 - n.factorization 5) % (2*B+1) at h₁
  have h35 : m.factorization 3 = n.factorization 3 ∧
      m.factorization 5 = n.factorization 5 := by
    have hm3 := bm 3
    have hm5 := bm 5
    have hn3 := bn 3
    have hn5 := bn 5
    rw [Nat.mod_eq_of_lt (show B + m.factorization 3 - m.factorization 5 < 2*B+1 by omega),
      Nat.mod_eq_of_lt (show B + n.factorization 3 - n.factorization 5 < 2*B+1 by omega)] at h₁
    have hmz := zero_coordinate m hm
    have hnz := zero_coordinate n hn
    omega
  have h₂ (i : Fin 4) : m.factorization (![2,7,11,13] i) =
      n.factorization (![2,7,11,13] i) := by
    let p : ℕ := ![2,7,11,13] i
    have hx := congrArg (fun x : Fin (2*B+1) × (Fin 4 → Fin (B+1)) => (x.2 i).val) he
    change m.factorization p % (B+1) = n.factorization p % (B+1) at hx
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bm p)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bn p))] at hx
    exact hx
  apply Nat.eq_of_factorization_eq (by rintro rfl; exact hm (dvd_zero _))
    (by rintro rfl; exact hn (dvd_zero _))
  intro p
  by_cases hp : p.Prime ∧ p < 15
  · have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have small : ∀ i : Fin 15, (i : ℕ).Prime →
          i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by
        decide
      exact small ⟨p,hp.2⟩ hp.1
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₂ 0
    · exact h35.1
    · exact h35.2
    · exact h₂ 1
    · exact h₂ 2
    · exact h₂ 3
  rw [outside m sm p hp,outside n sn p hp]

theorem refined_bound (j B : ℕ) (hj : 2 ≤ j) :
    let T := {m : ℕ | ((∀ p : ℕ, p.Prime → p ∣ m → p < 15) ∧ pers m = j) ∧
      ∀ p : ℕ, m.factorization p ≤ B}
    T.Finite ∧ T.ncard ≤ (2*B+1)*(B+1)^4 := by
  intro T
  have hi : Set.InjOn (encode B) T := by
    intro m hm n hn he
    exact recover B m n (avoid_fifteen m (hj.trans_eq hm.1.2.symm))
      (avoid_fifteen n (hj.trans_eq hn.1.2.symm)) hm.1.1 hn.1.1 hm.2 hn.2 he
  have ht : Set.MapsTo (encode B) T Set.univ := fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn ht hi (Set.finite_univ),?_⟩
  have hle := Set.ncard_le_ncard_of_injOn _ ht hi
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin] at hle
  exact hle

end BaseFifteen

open BaseFifteen

theorem OMA.solution : OMA.R_oeis_a320722_R1.H1 := by
  intro j hj
  refine ⟨shift_bij j hj,fun B => ?_⟩
  obtain ⟨hf,hl⟩ := refined_bound j B hj
  refine ⟨hf,hl.trans ?_⟩
  rw [show (B+1)^5 = (B+1)*(B+1)^4 by ring, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

