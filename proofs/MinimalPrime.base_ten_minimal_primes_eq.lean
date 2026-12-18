import FormalConjectures.Wikipedia.MinimalPrime

/-! Base-ten minimal primes (Shallit 2000). Credit: @ldy985 (incumbent proof, whose argument is reused).
Reused from the incumbent: the lists `mlist`/`pats`, `lval`, the trial-division non-primality test,
the `allL` enumeration of bounded digit lists, `sum_mod`, `pair`, `rep_sub`, `seven_lemma`, the three
kernel enumerations, the kernel minimality check and the whole case analysis of `classify`
(last digit 1 or 9, digit-sum mod 3, the 6...649 family mod 7, count bounds from forbidden sublists).
Changes: core `List.Sublist` decidability replaces the custom `isSub`; non-primality and `chk` are
decidable Props; `mem2` merges `mem_allL` with `len2`; the minimality check needs no trailing-zero
cases; `classify` works directly on `Nat.digits 10 p`; many steps are shortened. -/

namespace OMA.O11
open Nat

def mlist : List ℕ := [2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001,
  9049, 9649, 9949, 60649, 666649, 946669, 60000049, 66000049, 66600049]

def pats : List (List ℕ) := [[2], [3], [5], [7], [1, 1], [9, 1], [1, 4], [1, 6], [9, 8], [9, 0, 4],
  [9, 4, 4], [9, 9, 4], [1, 8, 8], [1, 9, 9], [9, 6, 4, 6], [9, 4, 9, 6], [1, 0, 0, 9],
  [9, 4, 0, 9], [9, 4, 6, 9], [9, 4, 9, 9], [9, 4, 6, 0, 6], [9, 4, 6, 6, 6, 6],
  [9, 6, 6, 6, 4, 9], [9, 4, 0, 0, 0, 0, 0, 6], [9, 4, 0, 0, 0, 0, 6, 6], [9, 4, 0, 0, 0, 6, 6, 6]]

def lval : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * lval t

theorem lval_eq (L : List ℕ) : lval L = ofDigits 10 L := by
  induction L <;> simp [lval, ofDigits_cons, *]

theorem pats_val : pats.map lval = mlist := by decide

theorem pats_digits (P : List ℕ) (hP : P ∈ pats) : digits 10 (lval P) = P := by
  have h : ∀ P ∈ pats, (∀ x ∈ P, x < 10) ∧ P.getLast? ≠ some 0 := by decide
  rw [lval_eq]
  refine digits_ofDigits 10 (by norm_num) P (h P hP).1 fun hne hl => (h P hP).2 ?_
  rw [List.getLast?_eq_getLast hne, hl]

abbrev bad (n : ℕ) : Prop := n < 2 ∨ ∃ d ∈ List.range' 2 298, d < n ∧ d ∣ n

theorem bad_sound {n : ℕ} : bad n → ¬ n.Prime := by
  rintro (h | ⟨d, hd, h2, h3⟩) hp
  · have := hp.two_le; omega
  · exact Nat.not_prime_of_dvd_of_lt h3 (by simp at hd; omega) h2 hp

abbrev chk (L : List ℕ) : Prop := (∃ P ∈ pats, P.Sublist L) ∨ bad (lval L)

def allL (A : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [] :: A.flatMap (fun a => (allL A n).map (fun u => a :: u))

theorem mem2 {a b : ℕ} (hab : a ≠ b) : ∀ (n : ℕ) (u : List ℕ), (∀ x ∈ u, x = a ∨ x = b) →
    u.count a + u.count b ≤ n → u ∈ allL [a, b] n
  | 0, [], _, _ | _ + 1, [], _, _ => by simp [allL]
  | n, x :: u, h, hl => by
    have h' := h x (by simp)
    have hl' : u.count a + u.count b + 1 ≤ n := by
      rcases h' with rfl | rfl <;> simp [hab, Ne.symm hab] at hl <;> omega
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [allL, List.mem_cons, List.mem_flatMap, List.mem_map]
    exact .inr ⟨x, by rcases h' with rfl | rfl <;> simp, u,
      mem2 hab n u (fun y hy => h y (by simp [hy])) (by omega), rfl⟩

theorem mlist_prime : ∀ q ∈ mlist, q.Prime := by norm_num [mlist]

theorem sum_mod (w : List ℕ) (h : ∀ x ∈ w, x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) :
    w.sum % 3 = (w.count 4 + 2 * w.count 8) % 3 := by
  induction w with
  | nil => simp
  | cons x t ih =>
    have ih' := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega

theorem pair {x y : ℕ} : ∀ {l : List ℕ}, x ∈ l → y ∈ l → x ≠ y → [x, y].Sublist l ∨ [y, x].Sublist l
  | z :: t, hx, hy, h => by
    rcases List.mem_cons.1 hx with rfl | a <;> rcases List.mem_cons.1 hy with rfl | b
    · exact absurd rfl h
    · exact .inl (by simpa using b)
    · exact .inr (by simpa using a)
    · exact (pair a b h).imp (·.cons z) (·.cons z)

theorem rep_sub {a n : ℕ} {l : List ℕ} (h : n ≤ l.count a) : (List.replicate n a).Sublist l :=
  List.replicate_sublist_iff.mpr h

theorem seven_lemma (a : ℕ) : lval (List.replicate a 6 ++ [4]) % 7 = 4 ∧
    4 ≤ lval (List.replicate a 6 ++ [4]) := by
  induction a with
  | zero => simp [lval]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, lval]
    omega

theorem enum1 : ∀ w ∈ allL [0, 9] 2, chk (1 :: w) := by decide +kernel

theorem enum2 : ∀ u ∈ allL [0, 6] 7, chk (9 :: 4 :: u) := by decide +kernel

theorem enum3 : ∀ a < 3, ∀ u ∈ allL [0, 9] 1, chk (9 :: (List.replicate a 6 ++ 4 :: u)) := by
  decide +kernel

theorem minimality : ∀ P ∈ pats, ∀ l ∈ P.sublists,
    lval l = lval P ∨ bad (lval l) := by decide +kernel

theorem classify (p : ℕ) (hp : p.Prime) (hnot : p ∉ mlist)
    (hav : ∀ P ∈ pats, ¬ P.Sublist (digits 10 p)) : False := by
  have hsum : ¬ 3 ∣ (digits 10 p).sum := fun h => hnot ((Nat.prime_dvd_prime_iff_eq
    Nat.prime_three hp).1 ((three_dvd_iff p).2 h) ▸ (by decide : 3 ∈ mlist))
  have h2 : ¬ 2 ∣ p := fun h => hnot
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h ▸ (by decide : 2 ∈ mlist))
  have hlt : ∀ x ∈ digits 10 p, x < 10 := fun x => digits_lt_base (by norm_num)
  have hlast : ∀ h : digits 10 p ≠ [], (digits 10 p).getLast h ≠ 0 :=
    fun _ => getLast_digit_ne_zero 10 hp.ne_zero
  have hck : ∀ L, L = digits 10 p → chk L → False := by
    rintro _ rfl (⟨P, hP, h⟩ | h)
    exacts [hav P hP h, bad_sound h (by rwa [lval_eq, ofDigits_digits])]
  rw [← ofDigits_digits 10 p, ← lval_eq] at hp h2
  generalize digits 10 p = L at *
  have hD : ∀ x ∈ L, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 := fun x hx => by
    have := hlt x hx
    interval_cases x <;> first | omega | exact (hav _ (by decide) (List.singleton_sublist.2 hx)).elim
  rcases L with _ | ⟨d, w⟩
  · exact Nat.not_prime_zero hp
  have h1 : ∀ x ∈ w, [d, x] ∉ pats := fun x hx h => hav _ h ((List.singleton_sublist.2 hx).cons₂ d)
  rw [lval] at h2
  rw [List.sum_cons] at hsum
  rcases hD d (by simp) with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
  · -- last digit 1
    have hal : ∀ x ∈ w, x = 0 ∨ x = 8 ∨ x = 9 := fun x hx => by
      rcases hD x (by simp [hx]) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | exact (h1 _ hx (by decide)).elim
    have hc8 : w.count 8 ≤ 1 := by
      by_contra hc
      exact hav _ (by decide) ((rep_sub (a := 8) (n := 2) (by omega)).cons₂ 1)
    by_cases h8 : 8 ∈ w
    · have := List.count_pos_iff.mpr h8
      have := sum_mod w fun x hx => by rcases hal x hx with h | h | h <;> simp [h]
      have := List.count_eq_zero.2 fun h => by simpa using hal 4 h
      omega
    have hal2 : ∀ x ∈ w, x = 0 ∨ x = 9 := fun x hx =>
      (hal x hx).imp_right (·.resolve_left fun e => h8 (e ▸ hx))
    have hc9 : w.count 9 ≤ 1 := by
      by_contra hc
      exact hav _ (by decide) ((rep_sub (a := 9) (n := 2) (by omega)).cons₂ 1)
    have hc0 : w.count 0 ≤ 1 := by
      by_contra hc
      rcases List.eq_nil_or_concat w with rfl | ⟨t, b, rfl⟩
      · simp at hc
      simp only [List.concat_eq_append] at *
      obtain rfl : b = 9 := (hal2 b (by simp)).resolve_left (by simpa using hlast (by simp))
      exact hav _ (by decide) (((rep_sub (a := 0) (n := 2)
        (by simp [List.count_append] at hc; omega)).append (List.Sublist.refl [9])).cons₂ 1)
    exact hck _ rfl (enum1 w (mem2 (by norm_num) _ w hal2 (by omega)))
  -- last digit 9
  have hal : ∀ x ∈ w, x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 9 := fun x hx => by
    rcases hD x (by simp [hx]) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | exact (h1 _ hx (by decide)).elim
  have hc4 : w.count 4 ≤ 1 := by
    by_contra hc
    exact hav _ (by decide) ((rep_sub (a := 4) (n := 2) (by omega)).cons₂ 9)
  by_cases h4 : 4 ∈ w
  swap
  · have := sum_mod w fun x hx => by rcases hal x hx with h | h | h | h <;> simp [h]
    have := List.count_eq_zero.2 h4
    have := List.count_eq_zero.2 fun h => by simpa using hal 8 h
    omega
  obtain ⟨v, u, rfl⟩ := List.append_of_mem h4
  have hcnt : v.count 4 + u.count 4 = 0 := by simp [List.count_append] at hc4; omega
  have v4 : 4 ∉ v := List.count_eq_zero.1 (by omega)
  have u4 : 4 ∉ u := List.count_eq_zero.1 (by omega)
  have hv6 : ∀ x ∈ v, x = 6 := fun x hx => by
    have := fun h => hav _ h
      (((List.singleton_sublist.2 hx).append (by simp : [4].Sublist (4 :: u))).cons₂ 9)
    rcases hal x (by simp [hx]) with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (v4 hx).elim | exact (this (by decide)).elim
  have hv : v = List.replicate v.length 6 := List.eq_replicate_iff.mpr ⟨rfl, hv6⟩
  have hu : ∀ x ∈ u, x = 0 ∨ x = 6 ∨ x = 9 := fun x hx =>
    (hal x (by simp [hx])).imp_right (·.resolve_left fun e => u4 (e ▸ hx))
  rcases List.eq_nil_or_concat u with rfl | ⟨t, e, rfl⟩
  · -- divisible by seven
    have hs := seven_lemma v.length
    rw [hv, lval] at hp
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (by omega : 7 ∣ _)
    omega
  simp only [List.concat_eq_append] at *
  have he0 : e ≠ 0 := by simpa using hlast (by simp)
  by_cases h6 : 6 ∈ t ++ [e]
  · have hvnil : v = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => by
      obtain rfl := hv6 y hy
      exact hav _ (by decide)
        (((List.singleton_sublist.2 hy).append ((List.singleton_sublist.2 h6).cons₂ 4)).cons₂ 9)
    subst hvnil
    have n9 : 9 ∉ t ++ [e] := fun h9 => by
      rcases pair h6 h9 (by norm_num) with h | h <;>
        exact hav _ (by decide) ((h.cons₂ 4).cons₂ 9)
    have hal2 : ∀ x ∈ t ++ [e], x = 0 ∨ x = 6 := fun x hx =>
      (hu x hx).imp_right (·.resolve_right fun e => n9 (e ▸ hx))
    obtain rfl : e = 6 := (hal2 e (by simp)).resolve_left he0
    have hc6 : (t ++ [6]).count 6 ≤ 3 := by
      by_contra hc
      exact hav _ (by decide) (((rep_sub (a := 6) (n := 4) (by omega)).cons₂ 4).cons₂ 9)
    have hc0 : (t ++ [6]).count 0 ≤ 4 := by
      by_contra hc
      exact hav _ (by decide) ((((rep_sub (a := 0) (n := 5)
        (by simp [List.count_append] at hc; omega)).append (List.Sublist.refl [6])).cons₂ 4).cons₂ 9)
    exact hck _ (by simp) (enum2 _ (mem2 (by norm_num) _ _ hal2 (by omega)))
  have hal2 : ∀ x ∈ t ++ [e], x = 0 ∨ x = 9 := fun x hx =>
    (hu x hx).imp_right (·.resolve_left fun e => h6 (e ▸ hx))
  obtain rfl : e = 9 := (hal2 e (by simp)).resolve_left he0
  have hc9 : (t ++ [9]).count 9 ≤ 1 := by
    by_contra hc
    exact hav _ (by decide) ((((rep_sub (a := 9) (n := 2) (by omega)).cons₂ 4).trans
      (List.sublist_append_right v _)).cons₂ 9)
  have hc0 : (t ++ [9]).count 0 = 0 := by
    by_contra hc
    have h0 : 0 ∈ t := by simpa using List.count_pos_iff.mp (Nat.pos_of_ne_zero hc)
    exact hav _ (by decide) (((((List.singleton_sublist.mpr h0).append
      (List.Sublist.refl [9])).cons₂ 4).trans (List.sublist_append_right v _)).cons₂ 9)
  have ha : v.length < 3 := by
    by_contra hc
    exact hav _ (by decide) (((rep_sub (by rw [hv, List.count_replicate_self]; omega) :
      (List.replicate 3 6).Sublist v).append
        ((List.singleton_sublist.mpr (by simp : 9 ∈ t ++ [9])).cons₂ 4)).cons₂ 9)
  exact hck _ (by rw [← hv]) (enum3 _ ha _ (mem2 (by norm_num) _ _ hal2 (by omega)))

end OMA.O11

open OMA.O11 in
theorem OMA.solution : type_of% @MinimalPrime.base_ten_minimal_primes_eq := by
  ext p
  suffices MinimalPrime.IsMinimalPrimeInBase 10 p ↔ p ∈ mlist by simpa [mlist]
  constructor
  · rintro ⟨-, hp, hmin⟩
    by_contra hnot
    refine classify p hp hnot fun P hP hs => ?_
    have hm : lval P ∈ mlist := pats_val ▸ List.mem_map_of_mem hP
    exact hmin ⟨_, mlist_prime _ hm, fun e => hnot (e ▸ hm), by rwa [pats_digits P hP]⟩
  · intro hp
    refine ⟨by norm_num, mlist_prime p hp, fun ⟨q, hq, hqp, hs⟩ => ?_⟩
    rw [← pats_val, List.mem_map] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    rw [pats_digits P hP] at hs
    rcases minimality P hP _ (List.mem_sublists.2 hs) with h | h <;>
      rw [lval_eq, Nat.ofDigits_digits] at h
    exacts [hqp h, bad_sound h hq]
