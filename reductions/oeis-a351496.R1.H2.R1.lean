import OMAReductions.R_oeis_a351496_R1

-- Reduction oeis-a351496.R1.H2.R1 of step oeis-a351496.R1.H2
-- Credit: @vavo

/-!
It suffices to study two statistics of the running top pair. Every prime
should divide the maximum arbitrarily late. For each fixed m > 1, the
runner-up should be coprime to m and greater than m arbitrarily late.

Suppose m is missing. Once all new terms exceed m, the second condition
gives a stage where the runner-up avoids m. The maximum must then also
be coprime to m, since otherwise we can insert m without changing any
later top pair. Each change of maximum makes the previous maximum the
new runner-up, so all later maxima remain coprime to m. This contradicts
the first condition for any prime divisor of m.
-/

namespace OMA.R_oeis_a351496_R1_H2_R1
open OMA.S_oeis_a351496 Finset
open OMA.R_oeis_a351496_R1 (terms_length terms_getD_eq_a terms_extendable)

/-- Every prime divides arbitrarily late maxima. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n ≥ N, p ∣ largest a n

/-- Arbitrarily late runners-up exceed m and avoid all its prime factors. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → ∀ N : ℕ, ∃ n ≥ N, m < second a n ∧ Nat.Coprime m (second a n)

theorem greedy {n m : ℕ} (hn : 1 ≤ n) (h : Extendable (terms (n-1) ++ [m])) : a n ≤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a, terms, Nat.succ_sub_one, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
  exact Nat.sInf_le h

/-- An increasing witness starting at one, adapted from the consecutive-prime
construction in oeis-a351496.R1.H1 by @perturbedmuffin. -/
theorem starts : Extendable [1] := by
  let p := Nat.nth Nat.Prime
  have hp : ∀ i, (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hs : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (fun e => h (hs.injective e))
  let f := fun n : ℕ => if n ≤ 1 then n else p n * p (n+1)
  have mono : StrictMono f := by
    intro i j hij
    dsimp [f]
    split_ifs with h k
    · exact hij
    · exact lt_of_le_of_lt h (lt_of_lt_of_le (hp j).one_lt
        (Nat.le_mul_of_pos_right _ (hp (j+1)).pos))
    · omega
    · exact Nat.mul_lt_mul'' (hs hij) (hs (by omega))
  refine ⟨f, ⟨fun i hi => mono (by omega : 0 < i), mono.injective.injOn, ?_⟩, ?_⟩
  · intro n hn
    have hl : largest f n = f (n-1) := by
      apply le_antisymm
      · apply Finset.sup_le
        intro t ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact mono.monotone (mem_Icc.mp hi).2
      · exact le_sup (f := id) (mem_image_of_mem f (mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have hr : second f n = f (n-2) := by
      unfold second
      rw [hl]
      apply le_antisymm
      · apply Finset.sup_le
        intro t ht
        obtain ⟨hne, ht⟩ := mem_erase.mp ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        have := (mem_Icc.mp hi).2
        have : i ≠ n-1 := fun e => hne (congrArg f e)
        exact mono.monotone (by omega)
      · apply le_sup (f := id)
        exact mem_erase.mpr ⟨(mono (by omega : n-2 < n-1)).ne,
          mem_image_of_mem f (mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    rw [hl, hr]
    change 1 < _ ∧ Nat.Coprime _ _
    simp only [f, if_neg (by omega : ¬n ≤ 1), if_neg (by omega : ¬n-1 ≤ 1),
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    constructor
    · exact lt_of_lt_of_le (hp n).one_lt (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp n).pos (hp (n+1)).pos))
        (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)))
    · split
      · rw [show n-2 = 1 by omega]
        exact Nat.coprime_one_right _
      · apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right <;> apply hc <;> omega
  · intro i hi
    simp at hi
    subst i
    rfl

theorem agree (n : ℕ) : ∃ f, Valid f ∧ ∀ i, 1 ≤ i → i ≤ n → f i = a i := by
  obtain ⟨g,hg,_⟩ := starts
  obtain ⟨f,hf,he⟩ := terms_extendable ⟨g,hg⟩ n
  refine ⟨f,hf,fun i hi hit => ?_⟩
  have e := he (i-1) (by rw [terms_length]; omega)
  rwa [Nat.sub_add_cancel hi, terms_getD_eq_a hi hit] at e

theorem valid_a : Valid a := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨f,hf,e⟩ := agree n
    rw [← e n hn le_rfl]
    exact hf.1 n hn
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨f,hf,e⟩ := agree (i+j)
    exact hf.2.1 hi hj (by rw [e i hi (by omega), e j hj (by omega), eq])
  · intro n hn
    obtain ⟨f,hf,e⟩ := agree n
    have him : (Icc 1 (n-1)).image f = (Icc 1 (n-1)).image a := by
      apply image_congr
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact e i hl (by omega)
    have h := hf.2.2 n hn
    unfold second largest at *
    rwa [him, e n (by omega) le_rfl] at h

theorem eventually_large (m : ℕ) : ∃ N ≥ 3, ∀ n ≥ N, m < a n := by
  induction m with
  | zero => exact ⟨3,le_rfl,fun n hn => valid_a.1 n (by omega)⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases t : ∃ i ≥ N, a i = m + 1
    · obtain ⟨i,hi,e⟩ := t
      refine ⟨i+1,by omega,fun n hn => ?_⟩
      have ne : a n ≠ a i := fun eq => (by omega : n ≠ i)
        (valid_a.2.1 (show 1 ≤ n by omega) (show 1 ≤ i by omega) eq)
      have := h n (by omega)
      omega
    · refine ⟨N,hN,fun n hn => ?_⟩
      have ne : a n ≠ m+1 := fun e => t ⟨n,hn,e⟩
      have := h n hn
      omega

theorem second_le (n : ℕ) : second a n ≤ largest a n :=
  Finset.sup_le fun _ hx => le_sup (f := id) (mem_erase.mp hx).2

theorem update {n : ℕ} (hn : 1 ≤ n) :
    second a n ≤ second a (n+1) ∧
    (largest a (n+1) = largest a n ∨ second a (n+1) = largest a n) := by
  have he : (Icc 1 (n+1-1)).image a = insert (a n) ((Icc 1 (n-1)).image a) := by
    rw [Nat.add_sub_cancel]
    have eq : Icc 1 n = insert n (Icc 1 (n-1)) := by
      ext t
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq, image_insert]
  have hl : largest a (n+1) = max (a n) (largest a n) := by
    unfold largest
    rw [he, sup_insert]
    rfl
  rcases le_or_gt (a n) (largest a n) with h|h
  · rw [max_eq_right h] at hl
    refine ⟨?_, Or.inl hl⟩
    unfold second
    rw [hl,he]
    apply Finset.sup_le
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact le_sup (f := id) (mem_erase.mpr ⟨hne,mem_insert_of_mem hx⟩)
  · rw [max_eq_left h.le] at hl
    have ne : a n ∉ (Icc 1 (n-1)).image a :=
      fun ha => (not_le_of_gt h) (le_sup (f := id) ha)
    have e : second a (n+1) = largest a n := by
      unfold second
      rw [he,hl,erase_insert ne]
      rfl
    exact ⟨e.symm ▸ second_le n, Or.inr e⟩

theorem monotone_second : Monotone (second a) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i = 0
  · subst i
    exact le_rfl
  · exact (update (by omega : 1 ≤ i)).1

theorem insert_small {f : ℕ → ℕ} {i j m : ℕ}
    (hi : (Icc 1 (i-1)).image f = insert m ((Icc 1 (j-1)).image a))
    (hm : m < second a j) : largest f i = largest a j ∧ second f i = second a j := by
  have h := hm.trans_le (second_le j)
  have he : largest f i = largest a j := by
    unfold largest
    rw [hi, sup_insert]
    exact max_eq_right h.le
  refine ⟨he,?_⟩
  unfold second
  rw [hi, he, erase_insert_of_ne h.ne, sup_insert]
  exact max_eq_right hm.le

/-- Insert a missing admissible value below the runner-up. The remainder of
the infinite sequence still works since every later top pair is unchanged. -/
theorem splice {n m : ℕ} (hn : 3 ≤ n) (hm : 1 < m)
    (miss : ∀ i ≥ 1, a i ≠ m) (small : m < second a n)
    (hc : Nat.Coprime m (second a n)) (hg : 1 < Nat.gcd m (largest a n)) :
    a n ≤ m := by
  let f := fun i : ℕ => if i < n then a i else if i = n then m else a (i-1)
  have before (i : ℕ) (hi : i < n) : f i = a i := if_pos hi
  have here : f n = m := by simp [f]
  have after (i : ℕ) (hi : n < i) : f i = a (i-1) := by
    dsimp [f]
    rw [if_neg (by omega : ¬ i < n), if_neg hi.ne.symm]
  have keep (i : ℕ) (hi : i ≤ n) : largest f i = largest a i ∧ second f i = second a i := by
    have e : (Icc 1 (i-1)).image f = (Icc 1 (i-1)).image a := by
      apply image_congr
      intro t ht
      have := mem_Icc.mp ht
      exact before t (by omega)
    unfold second largest
    rw [e]
    exact ⟨rfl,rfl⟩
  have shift (i : ℕ) (hi : n < i) :
      largest f i = largest a (i-1) ∧ second f i = second a (i-1) := by
    apply insert_small (m := m) _ (small.trans_le (monotone_second (by omega)))
    ext x
    simp only [mem_image,mem_Icc,mem_insert]
    constructor
    · rintro ⟨t,⟨ht,htu⟩,rfl⟩
      rcases lt_trichotomy t n with h|rfl|h
      · exact Or.inr ⟨t, ⟨ht,by omega⟩, (before t h).symm⟩
      · exact Or.inl here
      · exact Or.inr ⟨t-1,⟨by omega,by omega⟩,(after t h).symm⟩
    · rintro (rfl|⟨t,⟨ht,htu⟩,rfl⟩)
      · exact ⟨n,⟨by omega,by omega⟩,here⟩
      · by_cases h : t < n
        · exact ⟨t,⟨ht,by omega⟩,before t h⟩
        · exact ⟨t+1,⟨by omega,by omega⟩,after (t+1) (by omega)⟩
  apply greedy (by omega)
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    dsimp [f]
    split_ifs <;> first | omega | exact valid_a.1 _ (by omega)
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have inj {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (e : a x = a y) : x = y :=
      valid_a.2.1 hx hy e
    dsimp [f] at eq
    split_ifs at eq <;> first
      | omega
      | exact (miss _ (by omega) eq).elim
      | exact (miss _ (by omega) eq.symm).elim
      | have := inj (by omega) (by omega) eq; omega
  · intro i hi
    rcases lt_trichotomy i n with h|rfl|h
    · rw [before i h, (keep i h.le).1, (keep i h.le).2]
      exact valid_a.2.2 i hi
    · rw [here, (keep i le_rfl).1, (keep i le_rfl).2]
      exact ⟨hg,hc⟩
    · rw [after i h, (shift i h).1, (shift i h).2]
      exact valid_a.2.2 _ (by omega)
  · intro i hi
    simp only [List.length_append, List.length_singleton, terms_length] at hi
    by_cases h : i < n-1
    · rw [before (i+1) (by omega), List.getD_append _ _ _ _ (by rwa [terms_length])]
      exact (terms_getD_eq_a (n := i+1) (by omega) (by omega)).symm
    · rw [List.getD_append_right _ _ _ _ (by rw [terms_length]; omega)]
      rw [show i+1 = n by omega, here, terms_length, show i - (n-1) = 0 by omega]
      rfl

theorem main : H1 → H2 → OMA.R_oeis_a351496_R1.H2 := by
  intro hp hs m hm
  rcases hm.eq_or_lt with rfl|hm
  · exact ⟨1,le_rfl, le_antisymm (greedy (by decide : 1 ≤ 1) starts) (valid_a.1 1 le_rfl)⟩
  by_contra nohit
  have miss : ∀ i ≥ 1, a i ≠ m := fun i hi e => nohit ⟨i,hi,e⟩
  obtain ⟨N,hN,large⟩ := eventually_large m
  obtain ⟨k,hk,hsmall,hcop⟩ := hs m hm N
  have force (i : ℕ) (hi : k ≤ i) (h : Nat.Coprime m (second a i)) :
      Nat.Coprime m (largest a i) := by
    have pos := Nat.gcd_pos_of_pos_left (largest a i) (by omega : 0 < m)
    change Nat.gcd m (largest a i) = 1
    by_contra ne
    exact (large i (by omega)).not_ge
      (splice (by omega) hm miss (hsmall.trans_le (monotone_second hi)) h (by omega))
  have stay (i : ℕ) (hi : k ≤ i) : Nat.Coprime m (largest a i) := by
    induction i, hi using Nat.le_induction with
    | base => exact force k le_rfl hcop
    | succ i hi ih =>
      rcases (update (by omega : 1 ≤ i)).2 with he | he
      · rwa [he]
      · apply force _ (by omega)
        rwa [he]
  obtain ⟨p,hprime,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨i,hi,hd⟩ := hp p hprime k
  have d := Nat.dvd_gcd hpm hd
  rw [show Nat.gcd m (largest a i) = 1 from stay i hi] at d
  exact hprime.ne_one (Nat.eq_one_of_dvd_one d)

end OMA.R_oeis_a351496_R1_H2_R1
