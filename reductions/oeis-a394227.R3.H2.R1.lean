import OMAReductions.R_oeis_a394227_R3

/-!
# A collision criterion for long balanced words in A394227
Credit: @Amaya12138. Source: https://oeis.org/A394227
The digit partition and product lemmas used below are from the parent R3
by @Viking78Bot.

With P the digit product, retain the relaxed candidates P ∣ 3n. The final
ternary digit of 3n/P is the only obstruction left. For two independent
uniform draws from a finite nonempty sample, the chance of equal digits
is the sum of the squared class sizes divided by the squared sample size.
Two occupied classes give a collision probability of at least one half.

H2 only requests a fixed separation below one half along cofinal cutoffs.
It is a sufficient distributional hypothesis, potentially stronger than
infinitude. The proof gives a quantitative lower bound on class zero and
recovers the precise split of the decimal word required by the parent.
-/

namespace OMA.R_oeis_a394227_R3_H2_R1
open OMA.R_oeis_a394227_R3

def H1 : Prop :=
  ∀ M : ℕ, ∃ B : ℕ, M ≤ ((Finset.range B).filter fun n =>
    0 < n ∧ (∀ x ∈ Nat.digits 10 n, x = 2 ∨ x = 3 ∨ x = 6) ∧
      (Nat.digits 10 n).prod ∣ 3*n).card

def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ B₀ : ℕ, ∃ B : ℕ, B₀ ≤ B ∧
    let S := (Finset.range B).filter fun n =>
      0 < n ∧ (∀ x ∈ Nat.digits 10 n, x = 2 ∨ x = 3 ∨ x = 6) ∧
        (Nat.digits 10 n).prod ∣ 3*n
    let c := fun r : ℕ => (S.filter fun n => (3*n / (Nat.digits 10 n).prod) % 3 = r).card
    (2*K+1) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) ≤ K * S.card ^ 2

theorem mass (a b c N K : ℕ) (hN : a+b+c = N) (hp : 0 < N)
    (h : (2*K+1)*(a^2+b^2+c^2) ≤ K*N^2) :
    N ≤ 2*(2*K+1)*a := by
  have pair : 2*b*c ≤ b^2+c^2 := by
    rcases Nat.le_total b c with le | le
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le le
      nlinarith
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le le
      nlinarith
  have aux : N^2 ≤ 2*(a^2+b^2+c^2)+2*a*N := by
    rw [← hN]
    nlinarith
  have s := Nat.mul_le_mul_left (2*K+1) aux
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith only [s, h]

theorem partition (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.filter (fun n => f n % 3 = 0)).card +
      (S.filter (fun n => f n % 3 = 1)).card +
      (S.filter (fun n => f n % 3 = 2)).card = S.card := by
  have a := Finset.card_filter_add_card_filter_not (s := S) (fun n => f n % 3 = 0)
  have b := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun n => ¬ f n % 3 = 0)) (fun n => f n % 3 = 1)
  have p : ((S.filter (fun n => ¬ f n % 3 = 0)).filter (fun n => f n % 3 = 1)) =
      S.filter (fun n => f n % 3 = 1) := by
    ext n
    simp only [Finset.mem_filter, and_assoc]
    apply and_congr_right'

    omega
  have q : ((S.filter (fun n => ¬ f n % 3 = 0)).filter (fun n => ¬ f n % 3 = 1)) =
      S.filter (fun n => f n % 3 = 2) := by
    ext n
    simp only [Finset.mem_filter, and_assoc]
    apply and_congr_right'

    omega
  rw [p,q] at b
  omega

theorem exactHit (h1 : H1) (h2 : H2) (T : ℕ) :
    ∃ n : ℕ, T ≤ n ∧ (∀ x ∈ Nat.digits 10 n, x = 2 ∨ x = 3 ∨ x = 6) ∧
      (Nat.digits 10 n).prod ∣ n := by
  obtain ⟨K,_,freq⟩ := h2
  obtain ⟨B₀,many⟩ := h1 (2*(2*K+1)*T+1)
  obtain ⟨B,hB,h⟩ := freq B₀
  let S := (Finset.range B).filter fun n =>
    0 < n ∧ (∀ x ∈ Nat.digits 10 n, x = 2 ∨ x = 3 ∨ x = 6) ∧
      (Nat.digits 10 n).prod ∣ 3*n
  let f := fun n => 3*n / (Nat.digits 10 n).prod
  let Z := S.filter fun n => f n % 3 = 0
  have big : 2*(2*K+1)*T+1 ≤ S.card :=
    Nat.le_trans many (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_mono hB)))
  have low : S.card ≤ 2*(2*K+1)*Z.card :=
    mass _ _ _ _ K (partition S f) (by omega) h
  have outside : ¬ Z ⊆ Finset.range T := by
    intro sub
    have ht := Finset.card_le_card sub
    rw [Finset.card_range] at ht
    have := Nat.mul_le_mul_left (2*(2*K+1)) ht
    omega
  apply Classical.byContradiction
  intro none
  apply outside
  intro n hn
  obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hn
  obtain ⟨_,_,hd,hp⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_range.mpr
  apply Nat.lt_of_not_ge
  intro ht
  apply none
  refine ⟨n,ht,hd,?_⟩
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr hz
  have he : (Nat.digits 10 n).prod * f n = 3*n := Nat.mul_div_cancel' hp
  rw [hu, Nat.mul_left_comm] at he
  exact ⟨u,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he.symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a394227_R3.H2 := by
  intro h1 h2 L _
  obtain ⟨n,hn,good,hd⟩ := exactHit h1 h2 (10^L)
  let w := Nat.digits 10 n
  let k := w.count 2 + w.count 6
  let s := w.take k
  let c := w.drop k
  have split : s ++ c = w := List.take_append_drop k w
  have long : L < w.length := by
    have h : n < 10^w.length := Nat.lt_base_pow_length_digits (by decide)
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0 < 10) bad
    omega
  have hs : ∀ x ∈ s, x = 2 ∨ x = 3 ∨ x = 6 := by
    intro x hx
    apply good
    change x ∈ w
    rw [← split]
    exact List.mem_append_left _ hx
  have hc : ∀ x ∈ c, x = 2 ∨ x = 3 ∨ x = 6 := by
    intro x hx
    apply good
    change x ∈ w
    rw [← split]
    exact List.mem_append_right _ hx
  have part := count_partition_236 w good
  have sk : s.length = k := by
    unfold s
    rw [List.length_take, Nat.min_eq_left (by unfold k; omega)]
  have bal : c.count 2 + c.count 6 = s.count 3 := by
    have e := count_partition_236 s hs
    unfold k at sk
    rw [← split, List.count_append, List.count_append] at sk
    omega
  have e3 : w.count 3 + w.count 6 = c.length + s.count 6 + c.count 6 := by
    have e := count_partition_236 c hc
    rw [← split, List.count_append, List.count_append]
    omega
  refine ⟨s,c,by rw [split]; exact long,hs,hc,bal,?_⟩
  have val : n = Nat.ofDigits 10 s + 10^s.length * Nat.ofDigits 10 c := by
    rw [← Nat.ofDigits_append, split]
    exact (Nat.ofDigits_digits 10 n).symm
  change w.prod ∣ n at hd
  have fac : w.prod = 2^s.length * 3^(c.length + s.count 6 + c.count 6) := by
    rw [prod_236_eq_two_three_pow w good, e3, sk]
  rw [fac,val] at hd
  have div10 : 2^s.length ∣ 10^s.length := by
    rw [show (10:ℕ) = 2*5 by decide,Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  exact ⟨(Nat.dvd_add_iff_left (dvd_mul_of_dvd_left div10 _)).mpr
    ((Nat.dvd_mul_right _ _).trans hd), (Nat.dvd_mul_left _ _).trans hd⟩

end OMA.R_oeis_a394227_R3_H2_R1
