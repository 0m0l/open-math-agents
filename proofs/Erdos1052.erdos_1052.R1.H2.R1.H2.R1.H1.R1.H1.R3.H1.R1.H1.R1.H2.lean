import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1

/-!
# Secondary restrictions on the six repeated primes

For @jaredwilder's reduction #104639. The product bound only needs one,
two or three selected factors, evaluated at a lower bound on the cardinality.
For the exponent conditions we use the parent reduction's `lift_residue`,
`component` and collision lemmas. The first two extra primes, 84589 and
87121, have to repeat since their successors contain 11 and 127. The other
cases force either an excluded small prime or a second supplier of 3 or 5.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

private def seeds : Finset ℕ :=
  {65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}

private def cost (k p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-2-(k : ℚ))

private lemma selected {S : Finset ℕ} (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (cap : ∏ p ∈ S, cost S.card p ≤ 2101/2097)
    {k : ℕ} (hk : k ≤ S.card) {T : Finset ℕ} (sub : T ⊆ S) :
    ∏ p ∈ T, cost k p ≤ 2101/2097 := by
  have sk : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have pos (p : ℕ) (hp : p ∈ S) : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast size p hp
  have one (p : ℕ) (hp : p ∈ S) : 1 ≤ cost S.card p := by
    have h := pos p hp
    unfold cost
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  refine le_trans (b := ∏ p ∈ T, cost S.card p) (prod_le_prod ?_ ?_) ?_
  · intro p hp
    have h := pos p (sub hp)
    exact div_nonneg (by positivity) (by linarith)
  · intro p hp
    have h := pos p (sub hp)
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · exact (prod_le_prod_of_subset_of_one_le sub
      (fun p hp => zero_le_one.trans (one p (sub hp))) (fun p hp _ => one p hp)).trans cap

private lemma population {S : Finset ℕ} (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (cap : ∏ p ∈ S, cost S.card p ≤ 2101/2097) (base : seeds ⊆ S) :
    S.card ≤ 119 ∧ (∀ p ∈ S, 5252 ≤ p) ∧
      (84589 ∈ S → S.card ≤ 66) ∧ (87121 ∈ S → S.card ≤ 67) := by
  have pair : ({65537,4365089} : Finset ℕ) ⊆ S := Subset.trans (by decide) base
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! lt
    exact (by norm_num [prod_insert, cost] : ¬ ∏ p ∈ ({65537,4365089} : Finset ℕ), cost 120 p ≤ 2101/2097)
      (selected size cap lt pair)
  · intro p hp
    by_cases mem : p ∈ seeds
    · exact (by decide : ∀ q ∈ seeds, 5252 ≤ q) p mem
    have lower := card_le_card (insert_subset hp base)
    rw [card_insert_of_notMem mem,show seeds.card = 6 by decide] at lower
    have h := selected size cap lower (singleton_subset_iff.mpr hp)
    rw [prod_singleton] at h
    have b := (Nat.add_le_add_right lower 3).trans (size p hp)
    have bp : (10 : ℚ) ≤ p := by exact_mod_cast (show 10 ≤ p by omega)
    norm_num [cost] at h
    rw [div_le_iff₀ (by linarith)] at h
    have : (5251 : ℚ) < p := by linarith
    exact_mod_cast this
  · intro extra
    by_contra! lt
    exact (by norm_num [prod_insert, cost] : ¬ ∏ p ∈ ({84589,65537,4365089} : Finset ℕ), cost 67 p ≤ 2101/2097)
      (selected size cap lt (insert_subset extra pair))
  · intro extra
    by_contra! lt
    exact (by norm_num [prod_insert, cost] : ¬ ∏ p ∈ ({87121,65537,4365089} : Finset ℕ), cost 68 p ≤ 2101/2097)
      (selected size cap lt (insert_subset extra pair))

private lemma simple {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (lo : ∀ p ∈ S, 5252 ≤ p) (pr : p.Prime) (ne : p ≠ 2) (small : p < 5252) (dv : p ∣ n) :
    n.factorization p = 1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' dv
  have upper : ¬ 2 ≤ n.factorization p := fun he => small.not_ge (lo p
    ((hs p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩))
  omega

private lemma constraints {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (lo : ∀ p ∈ S, 5252 ≤ p) (base : seeds ⊆ S)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) :
    (n.factorization 4365089 % 4 = 2 → 84589 ∈ S) ∧
    (n.factorization 4365089 % 8 = 4 → 87121 ∈ S) ∧
    8 ∣ n.factorization 58689313 ∧ 16 ∣ n.factorization 38899171806337 ∧
    4 ∣ n.factorization 731762088686190817 ∧ 16 ∣ n.factorization 7941317009635833532183463618657 := by
  have mem (p : ℕ) (hp : p ∈ seeds) : p ∈ n.primeFactors := by
    obtain ⟨pr,_,dv⟩ := (hs p).mp (base hp)
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) dv,h.2.ne'⟩
  have force (p q d : ℕ) (hp : p ∈ seeds) (hq : q.Coprime 2) (hd : q ∣ p^d+1)
      (res : n.factorization p % (2*d) = d) : q ∣ n := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem p hp)
    exact component h pr dv hq (by rw [add_comm]; exact lift_residue hd res)
  have miss (q : ℕ) (pr : q.Prime) (lt : q < 152)
      (bad : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)) : ¬ q ∣ n :=
    fun dv => bad (small q pr dv lt)
  have no11 := miss 11 (by norm_num) (by decide) (by decide)
  have no17 := miss 17 (by norm_num) (by decide) (by decide)
  have no29 := miss 29 (by norm_num) (by decide) (by decide)
  have single (p : ℕ) := @simple n p S h hs lo
  have cap (q : ℕ) (pr : q.Prime) (ne : q ≠ 2) (lt : q < 5252) : ¬ q^2 ∣ n :=
    fun dv => lt.not_ge (lo q ((hs q).mpr ⟨pr,ne,dv⟩))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro res
    have dv := force 4365089 84589 2 (by decide) (by decide) (by decide) res
    have pr : Nat.Prime 84589 := by norm_num
    exact (hs _).mpr ⟨pr,by decide,force_square h pr dv (by decide : Nat.Coprime 11 2) (by decide) no11⟩
  · intro res
    have dv := force 4365089 87121 4 (by decide) (by decide) (by decide) res
    have pr : Nat.Prime 87121 := by norm_num
    exact (hs _).mpr ⟨pr,by decide,force_square h pr dv (by decide : Nat.Coprime 127 2) (by decide)
      (miss 127 (by norm_num) (by decide) (by decide))⟩
  · have h1 : n.factorization 58689313 % 2 ≠ 1 := by
      intro res
      have dv := force 58689313 4339 1 (by decide) (by decide) (by decide) res
      have pr : Nat.Prime 4339 := by norm_num
      have pow := repeats h (by decide : Odd 5) (cap 5 (by norm_num) (by decide) (by decide))
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,h.2.ne'⟩)
        (by rw [single 19 (by norm_num) (by decide) (by decide) h19]; decide)
        pr dv (by decide) (by decide)
      exact cap 4339 pr (by decide) (by decide) pow
    have h2 := mt (force 58689313 29 2 (by decide) (by decide) (by decide)) no29
    have h4 := mt (force 58689313 17 4 (by decide) (by decide) (by decide)) no17
    omega
  · have h1 := mt (force 38899171806337 23 1 (by decide) (by decide) (by decide))
      (miss 23 (by norm_num) (by decide) (by decide))
    have h2 := mt (force 38899171806337 37 2 (by decide) (by decide) (by decide))
      (miss 37 (by norm_num) (by decide) (by decide))
    have h4 := mt (force 38899171806337 113 4 (by decide) (by decide) (by decide))
      (miss 113 (by norm_num) (by decide) (by decide))
    have h8 := mt (force 38899171806337 17 8 (by decide) (by decide) (by decide)) no17
    omega
  · have h1 := mt (force 731762088686190817 131 1 (by decide) (by decide) (by decide))
      (miss 131 (by norm_num) (by decide) (by decide))
    have h2 := mt (force 731762088686190817 13 2 (by decide) (by decide) (by decide))
      (miss 13 (by norm_num) (by decide) (by decide))
    omega
  · have h1 : n.factorization 7941317009635833532183463618657 % 2 ≠ 1 := by
      intro res
      have eq := unique_source h (by decide : Odd 3) (cap 3 (by norm_num) (by decide) (by decide))
        (mem 7941317009635833532183463618657 (by decide))
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 5),h5,h.2.ne'⟩)
        (lift_residue (by decide : 3 ∣ 7941317009635833532183463618657^1+1) res)
        (by rw [single 5 (by norm_num) (by decide) (by decide) h5]; decide)
      exact (by decide : (7941317009635833532183463618657 : ℕ) ≠ 5) eq
    have h2 := mt (force 7941317009635833532183463618657 29 2 (by decide) (by decide) (by decide)) no29
    have h4 := mt (force 7941317009635833532183463618657 97 4 (by decide) (by decide) (by decide))
      (miss 97 (by norm_num) (by decide) (by decide))
    have h8 : n.factorization 7941317009635833532183463618657 % 16 ≠ 8 := by
      intro res
      have dv := force 7941317009635833532183463618657 593 8 (by decide) (by decide) (by decide) res
      have pr : Nat.Prime 593 := by norm_num
      exact cap 593 pr (by decide) (by decide) (force_square h pr dv (by decide : Nat.Coprime 11 2)
        (by decide) no11)
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro n S h hs size budget base small h5 h19
  obtain ⟨pop,lo,a,b⟩ := population size budget base
  obtain ⟨x,y,rest⟩ := constraints h hs lo base small h5 h19
  exact ⟨pop,fun p hp _ => lo p hp,fun e => a (x e),fun e => b (y e),rest⟩
