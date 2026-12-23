import OMAStatements.S_oeis_a288815

-- Reduction oeis-a288815.R1 of A288815: Paired Jacobsthal function applied to the product of the first n primes.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a288815_R1

open Finset OMA.S_oeis_a288815


lemma prime (i : ℕ) : ((Nat.nth Nat.Prime) i).Prime := Nat.prime_nth_prime _
lemma monoP : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
lemma P0 : (Nat.nth Nat.Prime) 0 = 2 := Nat.nth_prime_zero_eq_two
lemma P1 : (Nat.nth Nat.Prime) 1 = 3 := Nat.nth_prime_one_eq_three
lemma P2 : (Nat.nth Nat.Prime) 2 = 5 := Nat.nth_prime_two_eq_five
lemma five {i : ℕ} (hi : 2 ≤ i) : 5 ≤ (Nat.nth Nat.Prime) i := P2 ▸ monoP.monotone hi


lemma realize (x : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))) (n : ℕ) : ∃ a : ℤ, ∀ i < n, (a : ZMod ((Nat.nth Nat.Prime) i)) = x i := by
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset (fun i => (x i).val) (Nat.nth Nat.Prime) (range n)
    (fun i _ => (prime i).ne_zero) (by
      intro i _ j _ h
      exact (Nat.coprime_primes (prime i) (prime j)).mpr (monoP.injective.ne h))
  refine ⟨k,fun i hi => ?_⟩
  have : NeZero ((Nat.nth Nat.Prime) i) := ⟨(prime i).ne_zero⟩
  rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff ..).mpr (hk i (mem_range.mpr hi)),
    ZMod.natCast_zmod_val]

lemma good (a : ℤ) (n : ℕ) : a.natAbs.Coprime (firstPrimesProduct n) ↔
    ∀ i < n, (a : ZMod ((Nat.nth Nat.Prime) i)) ≠ 0 := by
  unfold firstPrimesProduct
  rw [Nat.coprime_prod_right_iff]
  simp only [mem_range]
  apply forall_congr'
  intro i
  change (_ → a.natAbs.Coprime ((Nat.nth Nat.Prime) i)) ↔ _
  rw [Nat.coprime_comm, (prime i).coprime_iff_not_dvd, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

lemma six {i : ℕ} (hi : 2 ≤ i) : (6 : ZMod ((Nat.nth Nat.Prime) i)) ≠ 0 := by
  have h := five hi
  have : ¬ (Nat.nth Nat.Prime) i ∣ 6 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    have he : (Nat.nth Nat.Prime) i = 5 ∨ (Nat.nth Nat.Prime) i = 6 := by omega
    rcases he with e|e
    · rw [e] at hd
      contradiction
    · have hp := prime i
      rw [e] at hp
      contradiction
  simpa using mt (ZMod.natCast_eq_zero_iff 6 ((Nat.nth Nat.Prime) i)).mp this

lemma choose_lane (a b : ℤ) (h : 2 ∣ b-a) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 6 ∧ ¬ (2 : ℤ) ∣ a+r ∧ ¬ (2 : ℤ) ∣ b+r ∧
      ¬ (3 : ℤ) ∣ a+r ∧ ¬ (3 : ℤ) ∣ b+r := by
  by_cases h3 : 3 ∣ b-a+1
  · refine ⟨((4-a)%6).toNat+1, ?_⟩
    omega
  · refine ⟨((-a)%6).toNat+1, ?_⟩
    omega


lemma encode (x : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))) (n : ℕ) (hn : 3 ≤ n) (s : ℤ) :
    ∃ a : ℤ, 2 ∣ a-s ∧ 3 ∣ a-s ∧
      ∀ i, 2 ≤ i → i < n → (a : ZMod ((Nat.nth Nat.Prime) i)) = -6*x i := by
  obtain ⟨a,ha⟩ := realize (fun i => if i < 2 then (s : ZMod ((Nat.nth Nat.Prime) i)) else -6*x i) n
  have aux : ∀ i, i < 2 → ((Nat.nth Nat.Prime) i : ℤ) ∣ a-s := by
    intro i hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,ha i (by omega),
      if_pos hi,sub_self]
  refine ⟨a,by simpa [P0] using aux 0 (by decide),by simpa [P1] using aux 1 (by decide),?_⟩
  exact fun i hi hin => (ha i hin).trans (if_neg (by omega))

lemma backward (n M : ℕ) (hn : 3 ≤ n)
    (h : ∀ a b : ℤ, 2 ∣ b-a → ∃ q : ℕ, 0 < q ∧ q ≤ M ∧
      (a+q).natAbs.Coprime (firstPrimesProduct n) ∧
      (b+q).natAbs.Coprime (firstPrimesProduct n)) :
    ∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ M/6 ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i := by
  intro x y
  obtain ⟨a,ha,ha',ax⟩ := encode x n hn 1
  obtain ⟨b,hb,hb',by'⟩ := encode y n hn (-1)
  obtain ⟨q,hq,hM,aq,bq⟩ := h a b (by omega)
  rw [good] at aq bq
  have h2 := aq 0 (by omega)
  have h3 := aq 1 (by omega)
  have h4 := bq 1 (by omega)
  simp only [P0,P1,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at h2 h3 h4
  have he : 2 ∣ q := by omega
  have ht : 3 ∣ q := by
    have hx : ¬ (3 : ℤ) ∣ 1+q := fun hh => h3 (by rw [show a+(q : ℤ) = a-1+(1+q) by ring]; exact dvd_add ha' hh)
    have hy : ¬ (3 : ℤ) ∣ -1+q := fun hh => h4 (by rw [show b+(q : ℤ) = b- -1+(-1+q) by ring]; exact dvd_add hb' hh)
    have mod3 : ∀ x : ZMod 3, 1+x ≠ 0 → -1+x ≠ 0 → x = 0 := by decide
    have step := mod3 (q : ZMod 3)
    rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast]
    apply step
    · simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (1+q) 3).mp (by simpa using hx)
    · simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (-1+q) 3).mp (by simpa using hy)
  have hd : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd he ht
  obtain ⟨k,rfl⟩ := hd
  refine ⟨k,by omega,by omega,fun i hi hin => ?_⟩
  constructor
  · intro e
    apply aq i hin
    rw [Int.cast_add,ax i hi hin,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,e]
    ring
  · intro e
    apply bq i hin
    rw [Int.cast_add,by' i hi hin,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,e]
    ring


lemma decode (n : ℕ) (a : ℤ) (r : ℕ)
    (ha : ¬ (2 : ℤ) ∣ a+r) (ha' : ¬ (3 : ℤ) ∣ a+r) :
    ∃ x : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∀ k : ℕ, 0 < k →
      (∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i) →
        (a + ((6*(k-1)+r : ℕ) : ℤ)).natAbs.Coprime (firstPrimesProduct n) := by
  refine ⟨fun i => (6 : ZMod ((Nat.nth Nat.Prime) i))⁻¹ * (6-r-a),fun k hk avoid => ?_⟩
  rw [good]
  intro i hin
  by_cases hi : 2 ≤ i
  · intro h
    have : Fact ((Nat.nth Nat.Prime) i).Prime := ⟨prime i⟩
    apply avoid i hi hin
    rw [Int.cast_add,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
      Nat.cast_one,Nat.cast_ofNat] at h
    apply mul_left_cancel₀ (six hi)
    rw [← mul_assoc,mul_inv_cancel₀ (six hi),one_mul]
    linear_combination h
  · have hl : i = 0 ∨ i = 1 := by omega
    rcases hl with rfl|rfl
    · rw [P0,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    · rw [P1,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega

lemma forward (n M : ℕ)
    (h : ∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ M/6 ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i) :
    ∀ a b : ℤ, 2 ∣ b-a → ∃ q : ℕ, 0 < q ∧ q ≤ M ∧
      (a+q).natAbs.Coprime (firstPrimesProduct n) ∧
      (b+q).natAbs.Coprime (firstPrimesProduct n) := by
  intro a b hab
  obtain ⟨r,hr,hr6,ha,hb,ha',hb'⟩ := choose_lane a b hab
  obtain ⟨x,hx⟩ := decode n a r ha ha'
  obtain ⟨y,hy⟩ := decode n b r hb hb'
  obtain ⟨k,hk,hbnd,avoid⟩ := h x y
  exact ⟨6*(k-1)+r,by omega,by omega,hx k hk (fun i hi hj => (avoid i hi hj).1),
    hy k hk (fun i hi hj => (avoid i hi hj).2)⟩


set_option maxHeartbeats 2000000 in
lemma eleven : ∀ a b : ZMod 5, ∀ c d : ZMod 7,
    3 ≤ ((Icc 1 11 : Finset ℕ).filter fun k : ℕ =>
      (k : ZMod 5) ≠ a ∧ (k : ZMod 5) ≠ b ∧
      (k : ZMod 7) ≠ c ∧ (k : ZMod 7) ≠ d).card := by
  decide +kernel

lemma rescue {p : ℕ} {S : Finset ℕ} (hS : 3 ≤ S.card) (h : ∀ k ∈ S, k ≤ p ∧ 0 < k)
    (a b : ZMod p) : ∃ k ∈ S, (k : ZMod p) ≠ a ∧ (k : ZMod p) ≠ b := by
  by_contra! hbad
  have hi : Set.InjOn (fun k : ℕ => (k : ZMod p)) (↑S : Set ℕ) := by
    intro k hk l hl he
    change (k : ZMod p) = (l : ZMod p) at he
    have h1 := h k hk
    have h2 := h l hl
    have heq : ((k-1 : ℕ) : ZMod p) = ↑(l-1 : ℕ) := by
      rw [Nat.cast_sub h1.2,Nat.cast_sub h2.2,he]
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (show k-1 < p by omega),
      Nat.mod_eq_of_lt (show l-1 < p by omega)] at heq
    omega
  have hs : S.image (fun k : ℕ => (k : ZMod p)) ⊆ {a,b} := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (hbad k hk)
  have hd := card_le_card hs
  rw [card_image_of_injOn hi] at hd
  have hj := card_insert_le a ({b} : Finset (ZMod p))
  rw [card_singleton] at hj
  omega


lemma P3 : (Nat.nth Nat.Prime) 3 = 7 := Nat.nth_prime_three_eq_seven
lemma P4 : (Nat.nth Nat.Prime) 4 = 11 := Nat.nth_prime_four_eq_eleven

lemma small (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ 5) (x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))) :
    ∃ k : ℕ, 0 < k ∧ k ≤ ((Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1)/6 ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i := by
  interval_cases n
  · obtain ⟨k,hk,hz⟩ := rescue (S := Icc 1 3) (by decide)
      (fun k hk => by rw [P2]; rw [mem_Icc] at hk; omega) (x 2) (y 2)
    rw [mem_Icc] at hk
    refine ⟨k,hk.1,?_,fun i hi hin => ?_⟩
    · norm_num [P2]; omega
    · obtain rfl : i = 2 := by omega
      exact hz
  · let S := (Icc 1 5).filter fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ x 2 ∧ (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ y 2
    have hc : 3 ≤ S.card := by
      suffices ∀ a b : ZMod ((Nat.nth Nat.Prime) 2), 3 ≤ ((Icc 1 5).filter fun k : ℕ =>
          (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ a ∧ (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ b).card from this _ _
      rw [P2]
      decide
    obtain ⟨k,hk,hz⟩ := rescue hc
      (fun k hk => by rw [P3]; simp [S] at hk; omega) (x 3) (y 3)
    simp only [S,mem_filter,mem_Icc] at hk
    refine ⟨k,hk.1.1,?_,fun i hi hin => ?_⟩
    · norm_num [P3]; omega
    · interval_cases i
      · exact hk.2
      · exact hz
  · let S := (Icc 1 11).filter fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ x 2 ∧
      (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ y 2 ∧ (k : ZMod ((Nat.nth Nat.Prime) 3)) ≠ x 3 ∧ (k : ZMod ((Nat.nth Nat.Prime) 3)) ≠ y 3
    have hc : 3 ≤ S.card := by
      suffices ∀ a b : ZMod ((Nat.nth Nat.Prime) 2), ∀ c d : ZMod ((Nat.nth Nat.Prime) 3), 3 ≤ ((Icc 1 11).filter fun k : ℕ =>
          (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ a ∧ (k : ZMod ((Nat.nth Nat.Prime) 2)) ≠ b ∧
          (k : ZMod ((Nat.nth Nat.Prime) 3)) ≠ c ∧ (k : ZMod ((Nat.nth Nat.Prime) 3)) ≠ d).card from this _ _ _ _
      rw [P2,P3]
      exact eleven
    obtain ⟨k,hk,hz⟩ := rescue hc
      (fun k hk => by rw [P4]; simp [S] at hk; omega) (x 4) (y 4)
    simp only [S,mem_filter,mem_Icc] at hk
    refine ⟨k,hk.1.1,?_,fun i hi hin => ?_⟩
    · norm_num [P4]; omega
    · interval_cases i
      · exact ⟨hk.2.1,hk.2.2.1⟩
      · exact hk.2.2.2
      · exact hz


lemma limit (n : ℕ) (x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))) :
    ∃ k : ℕ, 0 < k ∧ k ≤ firstPrimesProduct n ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i := by
  have choose : ∀ i, ∃ z : ZMod ((Nat.nth Nat.Prime) i), 2 ≤ i → z ≠ x i ∧ z ≠ y i := by
    intro i
    have : NeZero ((Nat.nth Nat.Prime) i) := ⟨(prime i).ne_zero⟩
    by_cases hi : 2 ≤ i
    · have hh := card_insert_le (x i) ({y i} : Finset (ZMod ((Nat.nth Nat.Prime) i)))
      rw [card_singleton] at hh
      have larger : ({x i,y i} : Finset (ZMod ((Nat.nth Nat.Prime) i))).card < (univ : Finset (ZMod ((Nat.nth Nat.Prime) i))).card := by
        rw [card_univ,ZMod.card]
        exact lt_of_le_of_lt hh (by have := five hi; omega)
      obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card larger
      exact ⟨z,fun _ => by simpa using hz⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using choose
  obtain ⟨a,ha⟩ := realize z n
  let m := firstPrimesProduct n
  have hp : 0 < m := prod_pos (fun i _ => (prime i).pos)
  refine ⟨((a-1)%m).toNat+1,by omega,?_,?_⟩
  · have := Int.emod_lt_of_pos (a-1) (show 0 < (m : ℤ) by omega)
    change _ ≤ m
    omega
  intro i hi hin
  have hd : ((Nat.nth Nat.Prime) i : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr
    (dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr hin))
  have he : (((a-1)%m).toNat+1 : ZMod ((Nat.nth Nat.Prime) i)) = z i := by
    rw [← ha i hin,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.emod_def,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_one,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd]
    ring
  rw [Nat.cast_add,Nat.cast_one,he]
  exact hz i hi


lemma extremum (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ firstPrimesProduct n ∧
    (∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i) ∧
    ∃ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∀ k : ℕ, 0 < k → k < D →
      ∃ i, 2 ≤ i ∧ i < n ∧ ((k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∨ (k : ZMod ((Nat.nth Nat.Prime) i)) = y i) := by
  classical
  let A : ℕ → Prop := fun D => ∃ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∀ k : ℕ, 0 < k → k < D →
      ∃ i, 2 ≤ i ∧ i < n ∧ ((k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∨ (k : ZMod ((Nat.nth Nat.Prime) i)) = y i)
  have bd : ∀ D, A D → D ≤ firstPrimesProduct n := by
    rintro D ⟨x,y,c⟩
    obtain ⟨k,hk,hm,h⟩ := limit n x y
    by_contra! he
    obtain ⟨i,hi,hj,e⟩ := c k hk (by omega)
    exact (h i hi hj).elim fun h1 h2 => e.elim h1 h2
  have a : A 1 := ⟨0,0,by intro k hk hk'; omega⟩
  let D := Nat.findGreatest A (firstPrimesProduct n)
  refine ⟨D,Nat.le_findGreatest (bd 1 a) a,Nat.findGreatest_le _,?_,
    Nat.findGreatest_spec (bd 1 a) a⟩
  intro x y
  by_contra! he
  have t : A (D+1) := by
    refine ⟨x,y,fun k hk hkd => ?_⟩
    obtain ⟨i,hi,hj,hh⟩ := he k hk (by omega)
    exact ⟨i,hi,hj,or_iff_not_imp_left.mpr hh⟩
  exact Nat.findGreatest_is_greatest (P := A) (Nat.lt_succ_self D) (bd _ t) t

lemma indispensable {n D : ℕ} {x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))}
    (ext : ∀ u v : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ u i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ v i)
    (cov : ∀ k : ℕ, 0 < k → k < D →
      ∃ i, 2 ≤ i ∧ i < n ∧ ((k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∨ (k : ZMod ((Nat.nth Nat.Prime) i)) = y i))
    (i : ℕ) (hi : 2 ≤ i) (hin : i < n) :
    ∃ k : ℕ, 0 < k ∧ k < D ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∧ x i ≠ y i ∧
      ∀ j, 2 ≤ j → j < n → j ≠ i → (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ x j ∧ (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ y j := by
  obtain ⟨k,hk,hD,h⟩ := ext (Function.update x i (D : ZMod ((Nat.nth Nat.Prime) i))) y
  have ha := h i hi hin
  rw [Function.update_self] at ha
  have lt : k < D := lt_of_le_of_ne hD (fun e => ha.1 (by rw [e]))
  have rest : ∀ j, 2 ≤ j → j < n → j ≠ i →
      (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ x j ∧ (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ y j := by
    intro j hj hnj he
    simpa only [Function.update_of_ne he] using h j hj hnj
  obtain ⟨j,hj,hnj,e⟩ := cov k hk lt
  by_cases hji : j = i
  · subst j
    have hx := e.resolve_right ha.2
    exact ⟨k,hk,lt,hx,hx ▸ ha.2,rest⟩
  · exact False.elim (e.elim (rest j hj hnj hji).1 (rest j hj hnj hji).2)


lemma ends {n D : ℕ} {x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))}
    (ext : ∀ u v : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ u i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ v i)
    (cov : ∀ k : ℕ, 0 < k → k < D →
      ∃ i, 2 ≤ i ∧ i < n ∧ ((k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∨ (k : ZMod ((Nat.nth Nat.Prime) i)) = y i))
    (i : ℕ) (hi : 2 ≤ i) (hin : i < n) :
    0 ≠ x i ∧ 0 ≠ y i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i := by
  obtain ⟨l,hl,hl',al⟩ := ext x y
  have eq : l = D := by
    by_contra he
    obtain ⟨j,hj,jn,e⟩ := cov l hl (lt_of_le_of_ne hl' he)
    exact e.elim (al j hj jn).1 (al j hj jn).2
  subst l
  obtain ⟨k,hk,hk',ak⟩ := ext (fun j => x j + 1) (fun j => y j + 1)
  have eq : k = 1 := by
    by_contra he
    obtain ⟨j,hj,jn,e⟩ := cov (k-1) (by omega) (by omega)
    rw [Nat.cast_sub hk,Nat.cast_one] at e
    exact e.elim (fun h => (ak j hj jn).1 (sub_eq_iff_eq_add.mp h))
      (fun h => (ak j hj jn).2 (sub_eq_iff_eq_add.mp h))
  have z := ak i hi hin
  rw [eq,Nat.cast_one] at z
  exact ⟨fun e => z.1 (by rw [← e,zero_add]), fun e => z.2 (by rw [← e,zero_add]),al i hi hin⟩

lemma needed {n D : ℕ} {x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))}
    (ext : ∀ u v : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ u i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ v i)
    (cov : ∀ k : ℕ, 0 < k → k < D →
      ∃ i, 2 ≤ i ∧ i < n ∧ ((k : ZMod ((Nat.nth Nat.Prime) i)) = x i ∨ (k : ZMod ((Nat.nth Nat.Prime) i)) = y i))
    (i : ℕ) (hi : 2 ≤ i) (hin : i < n-1) :
    x i ≠ y i ∧ ∀ z ∈ ({x i,y i} : Finset (ZMod ((Nat.nth Nat.Prime) i))),
      ∃ k : ℕ, 0 < k ∧ k < D ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) = z ∧
        ∀ j, 2 ≤ j → j < n-1 → j ≠ i → (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ x j ∧ (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ y j := by
  obtain ⟨k,hk,lk,ek,ne,rest⟩ := indispensable ext cov i hi (by omega)
  refine ⟨ne,fun z hz => ?_⟩
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ⟨k,hk,lk,ek,fun j hj hnj => rest j hj (by omega)⟩
  · obtain ⟨l,hl,ll,el,_,other⟩ := indispensable (x := y) (y := x) ext (by
      intro u hu lu
      obtain ⟨j,hj,hjn,e⟩ := cov u hu lu
      exact ⟨j,hj,hjn,e.symm⟩) i hi (by omega)
    exact ⟨l,hl,ll,el,fun j hj hnj ne' => (other j hj (by omega) ne').symm⟩

open scoped Classical

lemma triple {n D : ℕ} (hn : 3 ≤ n) (hD : ((Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1)/6 < D)
    (h : type_of% @OMA.S_oeis_a288815.main) (x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i))) :
    let S := ((Ico 1 D).filter fun k : ℕ => ∀ i : ℕ, 2 ≤ i → i < n-1 →
      (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i)
    3 ≤ (S.image fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) (n-1)))).card := by
  intro S
  let T := S.image fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) (n-1)))
  have avoid : ∀ a b : ZMod ((Nat.nth Nat.Prime) (n-1)), ∃ z ∈ T, z ≠ a ∧ z ≠ b := by
    intro a b
    have hh := backward n ((Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1) hn (by
      intro a b hba
      obtain ⟨q,hq,hu,good⟩ := h n hn a b hba
      exact ⟨q,hq,by omega,good⟩)
    obtain ⟨k,hk,hu,hv⟩ := hh (Function.update x (n-1) a) (Function.update y (n-1) b)
    refine ⟨k,mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,by omega⟩,?_⟩,rfl⟩,?_⟩
    · intro i hi hi2
      simpa only [Function.update_of_ne hi2.ne] using hv i hi (by omega)
    · simpa only [Function.update_self] using hv (n-1) (by omega) (by omega)
  obtain ⟨a,ha,_⟩ := avoid 0 0
  obtain ⟨b,hb,hba,_⟩ := avoid a a
  obtain ⟨c,hc,hca,hcb⟩ := avoid a b
  have sub : ({c,b,a} : Finset (ZMod ((Nat.nth Nat.Prime) (n-1)))) ⊆ T := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl|rfl <;> assumption
  exact le_trans (by simp [hca,hcb,hba]) (card_le_card sub)

open scoped Classical

/-- At least three positions survive the primes below the last one. -/
def H1 : Prop :=
    ∀ n D : ℕ, 6 ≤ n → ((Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1)/6 < D → D ≤ firstPrimesProduct n →
    ∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)),
    (∀ i, 2 ≤ i → i < n-1 →
      0 ≠ x i ∧ 0 ≠ y i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i) →
    (∀ i, 2 ≤ i → i < n-1 →
      x i ≠ y i ∧ ∀ z ∈ ({x i,y i} : Finset (ZMod ((Nat.nth Nat.Prime) i))),
        ∃ k : ℕ, 0 < k ∧ k < D ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) = z ∧
          ∀ j, 2 ≤ j → j < n-1 → j ≠ i → (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ x j ∧ (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ y j) →
    let S := ((Ico 1 D).filter fun k : ℕ => ∀ i : ℕ, 2 ≤ i → i < n-1 →
      (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i)
    3 ≤ S.card

/-- The surviving positions occupy at least three classes at the last prime. -/
def H2 : Prop :=
    ∀ n D : ℕ, 6 ≤ n → ((Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1)/6 < D → D ≤ firstPrimesProduct n →
    ∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)),
    (∀ i, 2 ≤ i → i < n-1 →
      0 ≠ x i ∧ 0 ≠ y i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (D : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i) →
    (∀ i, 2 ≤ i → i < n-1 →
      x i ≠ y i ∧ ∀ z ∈ ({x i,y i} : Finset (ZMod ((Nat.nth Nat.Prime) i))),
        ∃ k : ℕ, 0 < k ∧ k < D ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) = z ∧
          ∀ j, 2 ≤ j → j < n-1 → j ≠ i → (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ x j ∧ (k : ZMod ((Nat.nth Nat.Prime) j)) ≠ y j) →
    let S := ((Ico 1 D).filter fun k : ℕ => ∀ i : ℕ, 2 ≤ i → i < n-1 →
      (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i)
    3 ≤ S.card → 3 ≤ (S.image fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) (n-1)))).card

theorem necessary (h : type_of% @OMA.S_oeis_a288815.main) : H1 ∧ H2 := by
  constructor
  · intro n D hn hu _ x y _ _
    exact le_trans (triple (by omega : 3 ≤ n) hu h x y) card_image_le
  · intro n D hn hu _ x y _ _ _ _
    exact triple (by omega : 3 ≤ n) hu h x y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288815.main := by
  intro h1 h2 n hn a b hab
  let M := (Nat.nth Nat.Prime) (n-1)^2-(Nat.nth Nat.Prime) (n-1)-1
  suffices hh : ∀ x y : ((i : ℕ) → ZMod ((Nat.nth Nat.Prime) i)), ∃ k : ℕ, 0 < k ∧ k ≤ M/6 ∧
      ∀ i, 2 ≤ i → i < n → (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i by
    obtain ⟨q,hq,hu,h⟩ := forward n M hh a b hab
    refine ⟨q,hq,?_,h⟩
    unfold M at hu
    omega
  by_cases hl : n ≤ 5
  · exact small n hn hl
  obtain ⟨D,_,bd,ext,x,y,cov⟩ := extremum n
  suffices D ≤ M/6 by
    intro u v
    obtain ⟨k,hk,hD,h⟩ := ext u v
    exact ⟨k,hk,hD.trans this,h⟩
  by_contra! he
  have e := fun (i : ℕ) (hi : 2 ≤ i) (_h : i < n-1) => ends ext cov i hi (by omega)
  have cnt := h1 n D (by omega) he bd x y e (needed ext cov)
  have tri := h2 n D (by omega) he bd x y e (needed ext cov) cnt
  let S := ((Ico 1 D).filter fun k : ℕ => ∀ i : ℕ, 2 ≤ i → i < n-1 →
      (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ x i ∧ (k : ZMod ((Nat.nth Nat.Prime) i)) ≠ y i)
  have sub : (S.image fun k : ℕ => (k : ZMod ((Nat.nth Nat.Prime) (n-1)))) ⊆ {x (n-1),y (n-1)} := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simp only [S,mem_filter,mem_Ico] at hk
    obtain ⟨i,hi,hin,hit⟩ := cov k hk.1.1 hk.1.2
    by_cases heq : i = n-1
    · subst i
      simpa only [mem_insert,mem_singleton] using hit
    · have z := hk.2 i hi (by omega)
      exact False.elim (hit.elim z.1 z.2)
  have hh := le_trans tri (card_le_card sub)
  have hl' := card_insert_le (x (n-1)) ({y (n-1)} : Finset (ZMod ((Nat.nth Nat.Prime) (n-1))))
  rw [card_singleton] at hl'
  omega

end OMA.R_oeis_a288815_R1
