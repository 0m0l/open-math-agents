import OMAStatements.S_oeis_a373789

/-!
A373789. At the first multiple of a prime p, the term is at least 2p.
For m between p and the next prime, this gives a greedy opportunity unless
the preceding term blocks m. One more step back isolates two obstructions.

The prime-order argument, from selected through prime_order, is adapted
from Air-crypto's proof for A373390. The list recurrence is handled here.
Source: https://github.com/lefttosolve2/open-math-agents/pull/175401
-/
namespace OMA.R_oeis_a373789_R1
open OMA.S_oeis_a373789

private theorem len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem at_succ (n : ℕ) : a (n+1) = OMA.S_oeis_a373789.next (terms n) := by
  simp [a, terms]

private theorem entry {n j : ℕ} (hj : j < n) : (terms n).getD j 0 = a (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [terms, List.getD]
    by_cases h : j < n
    · rw [List.getElem?_append_left (by rw [len]; exact h)]
      exact ih h
    · have e : j = n := by omega
      subst j
      rw [List.getElem?_append_right (by rw [len]), len, Nat.sub_self, at_succ]
      rfl

private theorem mem_iff {n x : ℕ} :
    x ∈ terms n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ a j = x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, List.mem_append, ih, List.mem_singleton, ← at_succ]
    constructor
    · rintro (⟨i, hi, hi', e⟩ | e)
      · exact ⟨i, hi, by omega, e⟩
      · exact ⟨n+1, by omega, le_rfl, e.symm⟩
    · rintro ⟨i, hi, hi', e⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, hi, h, e⟩
      · have : i = n+1 := by omega
        exact Or.inr (by rw [← this, e])

private theorem seed {n : ℕ} (hn : n ≤ 3) : a n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [at_succ, OMA.S_oeis_a373789.next, len, if_pos (by omega)]

private theorem rule {n : ℕ} (hn : 3 < n) : a n = sInf {x | (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))} := by
  obtain _ | n := n
  · omega
  rw [at_succ, OMA.S_oeis_a373789.next, len, if_neg (by omega)]
  congr 1
  ext x
  change (0 < x ∧ x ∉ terms n ∧ x.Coprime (a n) ∧
    ∃ j, j + 1 < n ∧ 1 < Nat.gcd x ((terms n).getD j 0)) ↔ (0 < x ∧ (∀ i, 0 < i → i < (n+1) → a i ≠ x) ∧
      Nat.Coprime x (a ((n+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (n+1) ∧ 1 < Nat.gcd x (a i))
  constructor
  · rintro ⟨hx, hf, hc, i, hi, hg⟩
    rw [entry (show i < n by omega)] at hg
    exact ⟨hx, fun j hj hjn e => hf (mem_iff.mpr ⟨j, hj, by omega, e⟩),
      hc, i+1, by omega, by omega, hg⟩
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    refine ⟨hx, ?_, hc, i-1, by omega, ?_⟩
    · intro h
      obtain ⟨j,hj,hjn,e⟩ := mem_iff.mp h
      exact hf j hj (by omega) e
    · rw [entry (show i-1 < n by omega), Nat.sub_add_cancel hi]
      exact hg


private theorem selected {n : ℕ} (hn : 3 < n) : (0 < (a n) ∧ (∀ i, 0 < i → i < n → a i ≠ (a n)) ∧
      Nat.Coprime (a n) (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd (a n) (a i)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : ∀ i, 0 < i → i < n → 0 < a i := by
      intro i hi hin
      by_cases h : i ≤ 3
      · simpa [seed h] using hi
      · exact (ih i hin (by omega)).1
    have hn2 : 1 < a (n-2) := by
      by_cases h : n-2 ≤ 3
      · rw [seed h]
        omega
      · have hp := hpos (n-2) (by omega) (by omega)
        have hf := (ih (n-2) (by omega) (by omega)).2.1 1 (by decide) (by omega)
        rw [seed (by decide : 1 ≤ 3)] at hf
        omega
    have hc : (a (n-2)).Coprime (a (n-1)) := by
      by_cases h : n-1 ≤ 3
      · have he : n = 4 := by omega
        subst n
        simpa only [show 4-2=2 by decide, show 4-1=3 by decide,
          seed (by decide : 2 ≤ 3), seed (by decide : 3 ≤ 3)] using (by decide : Nat.Coprime 2 3)
      · have hh := (ih (n-1) (by omega) (by omega)).2.2.1
        simpa only [show n-1-1=n-2 by omega] using hh.symm
    let M := (∑ i : Fin n, a i) + 1
    let y := a (n-2) * (1 + M * a (n-1))
    have hypos : 0 < y := by
      dsimp [y]
      positivity
    have hg : Nat.Coprime (1+M*a (n-1)) (a (n-1)) := by
      rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have hlarge : M ≤ y := by
      have hm := hpos (n-1) (by omega) (by omega)
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * a (n-1) := Nat.mul_le_mul_left _ hm
        _ ≤ 1 + M * a (n-1) := by omega
        _ ≤ y := by
          dsimp [y]
          simpa using Nat.mul_le_mul_right (1+M*a (n-1)) (show 1 ≤ a (n-2) by omega)
    have hy : (0 < y ∧ (∀ i, 0 < i → i < n → a i ≠ y) ∧
      Nat.Coprime y (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd y (a i)) := by
      refine ⟨hypos, ?_, hc.mul_left hg, n-2, by omega, by omega, ?_⟩
      · intro i _ hi he
        have hl : a i ≤ ∑ j : Fin n, a j :=
          Finset.single_le_sum (f := fun j : Fin n => a j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨i,hi⟩)
        dsimp [M] at hlarge
        omega
      · have hd : a (n-2) ∣ y.gcd (a (n-2)) :=
          Nat.dvd_gcd (dvd_mul_right _ _) dvd_rfl
        exact hn2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hypos) hd)
    rw [rule hn]
    exact Nat.sInf_mem (s := {x | (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))}) ⟨y,hy⟩

private theorem minimal {n x : ℕ} (hn : 3 < n) (hx : (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))) : a n ≤ x := by
  rw [rule hn]
  exact Nat.sInf_le hx

private theorem pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h : n ≤ 3
  · simpa [seed h] using hn
  · exact (selected (by omega)).1

private theorem injective : Function.Injective a := by
  have hne (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    by_cases hi : i = 0
    · subst i
      rw [seed (by decide : 0 ≤ 3)]
      exact (pos hij).ne
    by_cases hj : j ≤ 3
    · rw [seed (by omega : i ≤ 3), seed hj]
      omega
    · exact (selected (by omega : 3 < j)).2.1 i (by omega) hij
  intro i j h
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (hne i j hh h).elim
  · exact hh
  · exact (hne j i hh h.symm).elim

private theorem adjacent {n : ℕ} (hn : 0 < n) : (a (n+1)).Coprime (a n) := by
  by_cases h : 3 < n+1
  · simpa using (selected h).2.2.1
  · have hn2 : n ≤ 2 := by omega
    interval_cases n <;> simp only [seed (by decide : 1 ≤ 3), seed (by decide : 2 ≤ 3),
      seed (by decide : 3 ≤ 3)] <;> decide

private theorem gcd_gt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hpx hpy))

private theorem not_prev_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ a (n+1)) : ¬ p ∣ a n := by
  intro h
  have h' := Nat.dvd_gcd hd h
  rw [show (a (n+1)).gcd (a n) = 1 from adjacent hn] at h'
  exact hp.not_dvd_one h'

private theorem prime_eligible {p i n : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hin : i+2 ≤ n) (hd : p ∣ a i)
    (hn : ¬p ∣ a (n-1)) (hf : ∀ j, 0 < j → j < n → a j ≠ p) :
    (0 < p ∧ (∀ i, 0 < i → i < n → a i ≠ p) ∧
      Nat.Coprime p (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd p (a i)) :=
  ⟨hp.pos, hf, hp.coprime_iff_not_dvd.mpr hn, i, hi, hin, gcd_gt hp hp.pos dvd_rfl hd⟩

private theorem arbitrarily_large_values (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  simpa [Filter.eventually_atTop] using
    injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B)

private theorem fresh_predecessor {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ m, N ≤ m ∧ 0 < m ∧ ¬p ∣ a m := by
  by_cases h : p ∣ a (N+1)
  · refine ⟨N+2, by omega, by omega, ?_⟩
    intro h'
    exact not_prev_dvd hp (show 0 < N+1 by omega) h' h
  · exact ⟨N+1,by omega,by omega,h⟩

private theorem prime_factor_appears {p : ℕ} (hp : p.Prime) :
    ∃ i, 0 < i ∧ p ∣ a i := by
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values (2*p)
  obtain ⟨m,hm,hm0,hm2⟩ := fresh_predecessor Nat.prime_two (max N 4)
  have H : (0 < (2*p) ∧ (∀ i, 0 < i → i < (m+1) → a i ≠ (2*p)) ∧
      Nat.Coprime (2*p) (a ((m+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (m+1) ∧ 1 < Nat.gcd (2*p) (a i)) := by
    refine ⟨Nat.mul_pos (by decide) hp.pos, ?_, ?_, 2, by decide, by omega, ?_⟩
    · intro i hi hin he
      have hd : p ∣ a i := he ▸ dvd_mul_left p 2
      exact h i hi hd
    · rw [Nat.add_sub_cancel]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm2).mul_left
        (hp.coprime_iff_not_dvd.mpr (h m hm0))
    · rw [seed (by decide : 2 ≤ 3)]
      exact gcd_gt Nat.prime_two (Nat.mul_pos (by decide) hp.pos) (dvd_mul_right 2 p) dvd_rfl
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

private theorem prime_appears {p : ℕ} (hp : p.Prime) : ∃ i, 0 < i ∧ a i = p := by
  obtain ⟨i,hi,hd⟩ := prime_factor_appears hp
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values p
  obtain ⟨m,hm,hm0,hmP⟩ := fresh_predecessor hp (max (max N 4) (i+1))
  have H : (0 < p ∧ (∀ i, 0 < i → i < (m+1) → a i ≠ p) ∧
      Nat.Coprime p (a ((m+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (m+1) ∧ 1 < Nat.gcd p (a i)) := prime_eligible hp hi (by omega) hd (by simpa using hmP)
    (fun j hj _ => h j hj)
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

private theorem index_gt_three {p n : ℕ} (hp : 3 < p) (hn : 0 < n)
    (h : p ∣ a n) : 3 < n := by
  by_contra! H
  rw [seed H] at h
  have := Nat.le_of_dvd hn h
  omega

private theorem factor_before_prime {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj : 0 < j) (h : a j = p) : ∃ i, 0 < i ∧ i+2 ≤ j ∧ p ∣ a i := by
  have hj3 := index_gt_three hp3 hj (h ▸ dvd_rfl)
  obtain ⟨i,hi,hij,hg⟩ := (selected hj3).2.2.2
  rw [h] at hg
  refine ⟨i,hi,hij,?_⟩
  by_contra hn
  have he : p.Coprime (a i) := hp.coprime_iff_not_dvd.mpr hn
  exact (ne_of_gt hg) he

private theorem at_most_one {p i j t : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : a t = p) (hi : 0 < i) (hj : 0 < j) (hit : i < t) (hjt : j < t)
    (hpi : p ∣ a i) (hpj : p ∣ a j) : i = j := by
  have aux (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u < v) (hvt : v < t)
      (hpu : p ∣ a u) (hpv : p ∣ a v) : False := by
    have hv3 := index_gt_three hp3 hv hpv
    have hn : ¬p ∣ a (v-1) := by
      have he : v-1+1=v := by omega
      exact not_prev_dvd hp (by omega) (he ▸ hpv)
    have huv2 : u+2 ≤ v := by
      by_contra! hh
      have he : v-1=u := by omega
      exact hn (he ▸ hpu)
    have hf : ∀ w, 0 < w → w < v → a w ≠ p := by
      intro w hw hwv he
      have eq := injective (he.trans ht.symm)
      omega
    have hm := minimal hv3 (prime_eligible hp hu huv2 hpu hn hf)
    have hle := Nat.le_of_dvd (pos hv) hpv
    have eq := injective ((Nat.le_antisymm hm hle).trans ht.symm)
    omega
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (aux i j hi hj hh hjt hpi hpj).elim
  · exact hh
  · exact (aux j i hj hi hh hit hpj hpi).elim

private theorem factor_order {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 0 < n) (hdq : q ∣ a n) : ∃ i, 0 < i ∧ i < n ∧ p ∣ a i := by
  by_cases hq3 : q ≤ 3
  · have hp2 := hp.two_le
    have he : p = 2 := by omega
    have he' : q = 3 := by omega
    subst p
    subst q
    refine ⟨2, by decide, ?_, by rw [seed (by decide : 2 ≤ 3)]⟩
    by_contra! H
    rw [seed (by omega : n ≤ 3)] at hdq
    have := Nat.le_of_dvd hn hdq
    omega
  by_contra! H
  have hExists : ∃ j, 0 < j ∧ q ∣ a j := ⟨n,hn,hdq⟩
  let j := Nat.find hExists
  obtain ⟨hj,hqj⟩ := Nat.find_spec hExists
  have hjn : j ≤ n := Nat.find_min' hExists ⟨hn,hdq⟩
  have hj3 := index_gt_three (by omega : 3 < q) hj hqj
  have hp_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬p ∣ a i :=
    H i hi (by omega)
  have hq_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬q ∣ a i := by
    intro h
    exact (Nat.find_min hExists hij) ⟨hi,h⟩
  obtain ⟨m,hm⟩ := hqj
  have hm0 : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    have hjpos := pos hj
    rw [hm, he, mul_zero] at hjpos
    omega
  obtain ⟨_,_,hc,i,hi,hij,hg⟩ := selected hj3
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hri := hd.trans (Nat.gcd_dvd_right _ _)
  have hrj := hd.trans (Nat.gcd_dvd_left _ _)
  have hrq : r ≠ q := by
    rintro rfl
    exact hq_before i hi (by omega) hri
  rw [hm] at hrj
  have hrm : r ∣ m := (hr.dvd_mul.mp hrj).resolve_left
    (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
  have hpm : 0 < p*m := Nat.mul_pos hp.pos hm0
  have Hx : (0 < (p*m) ∧ (∀ i, 0 < i → i < j → a i ≠ (p*m)) ∧
      Nat.Coprime (p*m) (a (j-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ j ∧ 1 < Nat.gcd (p*m) (a i)) := by
    refine ⟨hpm, ?_, ?_, i, hi,hij,gcd_gt hr hpm (hrm.trans (dvd_mul_left m p)) hri⟩
    · intro u hu huj he
      have h : p ∣ a u := he ▸ dvd_mul_right p m
      exact hp_before u hu huj h
    · have hm' : m.Coprime (a (j-1)) := hc.of_dvd_left (by rw [hm]; exact dvd_mul_left m q)
      exact (hp.coprime_iff_not_dvd.mpr (hp_before (j-1) (by omega) (by omega))).mul_left hm'
  have hless := Nat.mul_lt_mul_of_pos_right hpq hm0
  rw [← hm] at hless
  exact (not_lt_of_ge (minimal hj3 Hx)) hless

private theorem prime_order {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hi : 0 < i) (hj : 0 < j) (hip : a i = p) (hjq : a j = q) : i < j := by
  by_cases hp3 : p ≤ 3
  · have he : i = p := injective (hip.trans (seed hp3).symm)
    by_contra! h
    have hseed := seed (show j ≤ 3 by omega)
    omega
  have hq3 : 3 < q := by omega
  by_contra! h
  have hji : j < i := by
    by_contra! h'
    have he : i = j := by omega
    rw [he, hjq] at hip
    omega
  obtain ⟨u,hu,huj,hqu⟩ := factor_before_prime hq hq3 hj hjq
  obtain ⟨v,hv,hvu,hpv⟩ := factor_order hp hq hpq hu hqu
  have hpnot : ¬p ∣ a (j-1) := by
    intro H
    have he := at_most_one hp (by omega) hip hv (by omega : 0 < j-1) (by omega)
      (by omega) hpv H
    omega
  have hf : ∀ w, 0 < w → w < j → a w ≠ p := by
    intro w _ hw he
    have heq := injective (he.trans hip.symm)
    omega
  have hj3 : 3 < j := by omega
  have hpelig := prime_eligible hp hv (show v+2 ≤ j by omega) hpv hpnot hf
  have hle := minimal hj3 hpelig
  omega


private theorem choice_eq {L : List ℕ} {x : ℕ} (hlen : 3 ≤ L.length)
    (hx : 0 < x ∧ x ∉ L ∧ x.Coprime (L.getLastD 0) ∧
      ∃ j : Fin L.length, j.val + 1 < L.length ∧ 1 < x.gcd (L.getD j.val 0))
    (hmin : ∀ y : Fin x, ¬ (0 < y.val ∧ y.val ∉ L ∧ y.val.Coprime (L.getLastD 0) ∧
      ∃ j : Fin L.length, j.val + 1 < L.length ∧ 1 < y.val.gcd (L.getD j.val 0))) :
    OMA.S_oeis_a373789.next L = x := by
  rw [OMA.S_oeis_a373789.next, if_neg (by omega)]
  let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ m.Coprime (L.getLastD 0) ∧
      ∃ j, j + 1 < L.length ∧ 1 < m.gcd (L.getD j 0)}
  obtain ⟨hp, hf, hc, j, hj, hg⟩ := hx
  have h : x ∈ S := ⟨hp, hf, hc, j.val, hj, hg⟩
  refine le_antisymm (Nat.sInf_le h) ?_
  by_contra! hh
  obtain ⟨h1,h2,h3,k,hk,h4⟩ := Nat.sInf_mem (s := S) ⟨x, h⟩
  exact hmin ⟨sInf S, hh⟩ ⟨h1,h2,h3,⟨k,by omega⟩,hk,h4⟩

private theorem firstTerms : terms 12 = [1,2,3,4,9,8,15,14,5,6,7,10] := by
  have t3 : terms 3 = [1,2,3] := rfl
  have t4 : terms 4 = [1,2,3,4] := by
    rw [terms, t3, choice_eq (x := 4) (by decide) (by decide) (by decide)]
    rfl
  have t5 : terms 5 = [1,2,3,4,9] := by
    rw [terms, t4, choice_eq (x := 9) (by decide) (by decide) (by decide)]
    rfl
  have t6 : terms 6 = [1,2,3,4,9,8] := by
    rw [terms, t5, choice_eq (x := 8) (by decide) (by decide) (by decide)]
    rfl
  have t7 : terms 7 = [1,2,3,4,9,8,15] := by
    rw [terms, t6, choice_eq (x := 15) (by decide) (by decide) (by decide)]
    rfl
  have t8 : terms 8 = [1,2,3,4,9,8,15,14] := by
    rw [terms, t7, choice_eq (x := 14) (by decide) (by decide) (by decide)]
    rfl
  have t9 : terms 9 = [1,2,3,4,9,8,15,14,5] := by
    rw [terms, t8, choice_eq (x := 5) (by decide) (by decide) (by decide)]
    rfl
  have t10 : terms 10 = [1,2,3,4,9,8,15,14,5,6] := by
    rw [terms, t9, choice_eq (x := 6) (by decide) (by decide) (by decide)]
    rfl
  have t11 : terms 11 = [1,2,3,4,9,8,15,14,5,6,7] := by
    rw [terms, t10, choice_eq (x := 7) (by decide) (by decide) (by decide)]
    rfl
  have t12 : terms 12 = [1,2,3,4,9,8,15,14,5,6,7,10] := by
    rw [terms, t11, choice_eq (x := 10) (by decide) (by decide) (by decide)]
    rfl
  exact t12

private theorem index_val {k x : ℕ} (hk : 0 < k) (he : a k = x) : w x = (k : ℤ) := by
  have hex : ∃ i, 1 ≤ i ∧ a i = x := ⟨k,hk,he⟩
  rw [w, dif_pos hex, injective ((Nat.find_spec hex).2.trans he.symm)]

private theorem prime_w {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    w p < w q := by
  obtain ⟨i,hi,hip⟩ := prime_appears hp
  obtain ⟨j,hj,hjq⟩ := prime_appears hq
  rw [index_val hi hip, index_val hj hjq]
  exact_mod_cast prime_order hp hq hpq hi hj hip hjq

private theorem initial :
    (∀ m, 1 ≤ m → m ≤ 10 → ((∀ j, 1 ≤ j → j < m → w j < w m) ↔
       (m = 1 ∨ m = 4 ∨ m = 6 ∨ m = 10 ∨ Nat.Prime m))) ∧
    ∀ j, 1 ≤ j → j ≤ 10 → w j < w 11 := by
  have tab (k : ℕ) (hk : k < 12) :
      a (k+1) = ([1,2,3,4,9,8,15,14,5,6,7,10] : List ℕ).getD k 0 := by
    rw [← firstTerms, entry hk]
  have h1 : w 1 = 1 := index_val (by decide : 0 < 0+1) (tab 0 (by decide))
  have h2 : w 2 = 2 := index_val (by decide : 0 < 1+1) (tab 1 (by decide))
  have h3 : w 3 = 3 := index_val (by decide : 0 < 2+1) (tab 2 (by decide))
  have h4 : w 4 = 4 := index_val (by decide : 0 < 3+1) (tab 3 (by decide))
  have h5 : w 5 = 9 := index_val (by decide : 0 < 8+1) (tab 8 (by decide))
  have h6 : w 6 = 10 := index_val (by decide : 0 < 9+1) (tab 9 (by decide))
  have h7 : w 7 = 11 := index_val (by decide : 0 < 10+1) (tab 10 (by decide))
  have h8 : w 8 = 6 := index_val (by decide : 0 < 5+1) (tab 5 (by decide))
  have h9 : w 9 = 5 := index_val (by decide : 0 < 4+1) (tab 4 (by decide))
  have h10 : w 10 = 12 := index_val (by decide : 0 < 11+1) (tab 11 (by decide))
  obtain ⟨n,hn,hn11⟩ := prime_appears (by decide : Nat.Prime 11)
  have h11 : 12 < w 11 := by
    rw [index_val hn hn11]
    have : 12 < n := by
      by_contra! h
      have hh := mem_iff.mpr ⟨n,hn,h,hn11⟩
      rw [firstTerms] at hh
      simp at hh
    omega
  have hpos (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ 10) : w j < w 11 := by
    interval_cases j <;> omega
  refine ⟨?_,hpos⟩
  intro m hm hmt
  interval_cases m
  · exact iff_of_true (by intro j hj hjm; omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j; omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · constructor
    · intro h
      have := h 7 (by decide) (by decide)
      omega
    · intro h
      exact absurd h (by decide)
  · constructor
    · intro h
      have := h 7 (by decide) (by decide)
      omega
    · intro h
      exact absurd h (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)


-- Greedy comparison at any step after a common factor has appeared.
private theorem capture {n m : ℕ} (hn : 3 < n) (hm : 0 < m) (hle : m ≤ a n)
    (hc : m.Coprime (a (n-1))) (hseen : ∃ t, 0 < t ∧ t < n ∧ 1 < m.gcd (a t)) :
    ∃ k, 0 < k ∧ k ≤ n ∧ a k = m := by
  by_cases hx : ∃ k, 0 < k ∧ k < n ∧ a k = m
  · obtain ⟨k,hk,hkn,e⟩ := hx
    exact ⟨k,hk,hkn.le,e⟩
  obtain ⟨t,ht,htn,hg⟩ := hseen
  have hne : t ≠ n-1 := by
    intro h
    rw [h, show m.gcd (a (n-1)) = 1 from hc] at hg
    omega
  have hu := minimal (x := m) hn
    ⟨hm, fun k hk hkn e => hx ⟨k,hk,hkn,e⟩, hc, t, ht, by omega, hg⟩
  exact ⟨n, by omega, le_rfl, le_antisymm hu hle⟩

-- The least factor r of a composite m below 2p is small enough that
-- a prime strictly between r and p has already appeared as a divisor.
private theorem activated {p m i : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpm : p < m) (hm : ¬ m.Prime) (hmp : m < 2*p)
    (hi : 0 < i) (hd : p ∣ a i) :
    ∃ t, 0 < t ∧ t < i-1 ∧ 1 < m.gcd (a t) := by
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsep : ∃ q, Nat.Prime q ∧ m.minFac < q ∧ q < p := by
    by_cases h : m.minFac < 5
    · exact ⟨5, by decide, h, by omega⟩
    obtain ⟨q,hq,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul m.minFac hr.pos.ne'
    have hs := Nat.minFac_sq_le_self (show 0 < m by omega) hm
    exact ⟨q,hq,h1,by nlinarith⟩
  obtain ⟨q,hq,hrq,hqp⟩ := hsep
  obtain ⟨s,hs,hsi,hqs⟩ := factor_order hq hp hqp hi hd
  obtain ⟨t,ht,hts,hrt⟩ := factor_order hr hq hrq hs hqs
  exact ⟨t,ht,by omega,gcd_gt hr (by omega) (Nat.minFac_dvd m) hrt⟩

-- The prime gap containing m, with the upper bound from Bertrand.
private theorem gap {m : ℕ} (hm : 10 < m) (hn : ¬ m.Prime) :
    ∃ p, p.Prime ∧ 11 ≤ p ∧ p < m ∧ m < 2*p ∧
      (∀ q : ℕ, q.Prime → q ≤ m → q ≤ p) := by
  let S := (Finset.range (m+1)).filter Nat.Prime
  have mem : ∀ q : ℕ, q.Prime → q ≤ m → q ∈ S := by
    intro q hq h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
  have hS : S.Nonempty := ⟨11,mem 11 (by decide) hm⟩
  let p := S.max' hS
  have hmax : ∀ q : ℕ, q.Prime → q ≤ m → q ≤ p :=
    fun q hq h => Finset.le_max' S q (mem q hq h)
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  have hle : p < m+1 := Finset.mem_range.mp hb
  have hne : p ≠ m := fun e => hn (e ▸ hp : Nat.Prime m)
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have := hmax q hq (by omega)
  exact ⟨p,hp,hmax 11 (by decide) hm,by omega,by omega,hmax⟩


/-- Just before the first multiple of p, the preceding value reaches
every intermediate integer m in the gap after p. -/
def H1 : Prop :=
  ∀ p m i : ℕ, p.Prime → 11 ≤ p → p < m →
    (∀ q : ℕ, q.Prime → q ≤ m → q ≤ p) →
    0 < i → p ∣ a i → (∀ t, 0 < t → t < i → ¬ p ∣ a t) →
    m ≤ a (i-1)

/-- Two consecutive blockers are coprime to one another. When both
share a factor with m, find an earlier large enough step with a coprime
predecessor after some divisor of m has appeared. -/
def H2 : Prop :=
  ∀ p m i : ℕ, p.Prime → 11 ≤ p → p < m →
    (∀ q : ℕ, q.Prime → q ≤ m → q ≤ p) →
    0 < i → p ∣ a i → (∀ t, 0 < t → t < i → ¬ p ∣ a t) →
    m < a (i-1) → ¬ m.Coprime (a (i-1)) → ¬ m.Coprime (a (i-2)) →
    ∃ n, 3 < n ∧ n < i-1 ∧ m ≤ a n ∧ m.Coprime (a (n-1)) ∧
      ∃ t, 0 < t ∧ t < n ∧ 1 < m.gcd (a t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373789.main := by
  intro h1 h2
  have bound : ∀ m : ℕ, 10 < m → ¬ m.Prime →
      ∃ p : ℕ, p.Prime ∧ p < m ∧ w m < w p := by
    intro m hm hn
    obtain ⟨p,hp,hp11,hpm,hmp,hmax⟩ := gap hm hn
    obtain ⟨j,hj,hjp⟩ := prime_appears hp
    obtain ⟨i,hi,hij,hd⟩ := factor_before_prime hp (by omega) hj hjp
    have hfirst : ∀ t, 0 < t → t < i → ¬ p ∣ a t := by
      intro t ht hti hdt
      have := at_most_one hp (by omega) hjp ht hi (by omega) (by omega) hdt hd
      omega
    have hbig : m ≤ a i := by
      have hne : a i ≠ p := fun e => (show i ≠ j by omega) (injective (e.trans hjp.symm))
      have hpos := pos hi
      obtain ⟨b,hb⟩ := hd
      have : 2 ≤ b := by
        by_contra! h
        interval_cases b
        · rw [mul_zero] at hb; omega
        · rw [mul_one] at hb; omega
      have := Nat.mul_le_mul_left p this
      omega
    have hi4 : 4 < i := by
      by_contra! h
      have hsmall : a i ≤ 4 := by
        by_cases hh : i ≤ 3
        · rw [seed hh]; omega
        · have e : i = 4 := by omega
          rw [e, ← show (terms 12).getD 3 0 = a 4 from entry (by decide : 3 < 12), firstTerms]
          decide
      omega
    have hseen := activated hp hp11 hpm hn hmp hi hd
    have hocc : ∃ k, 0 < k ∧ k ≤ i ∧ a k = m := by
      by_cases hc : m.Coprime (a (i-1))
      · obtain ⟨t,ht,hti,hg⟩ := hseen
        exact capture (by omega) (by omega) hbig hc ⟨t,ht,by omega,hg⟩
      have hprev := h1 p m i hp hp11 hpm hmax hi hd hfirst
      by_cases he : m = a (i-1)
      · exact ⟨i-1,by omega,by omega,he.symm⟩
      by_cases hu : m.Coprime (a (i-2))
      · obtain ⟨k,hk,hki,hkm⟩ :=
          capture (n := i-1) (by omega) (by omega) hprev hu hseen
        exact ⟨k,hk,by omega,hkm⟩
      obtain ⟨n,hn3,hni,hmn,hcn,hs⟩ :=
        h2 p m i hp hp11 hpm hmax hi hd hfirst (by omega) hc hu
      obtain ⟨k,hk,hkn,hkm⟩ := capture hn3 (by omega) hmn hcn hs
      exact ⟨k,hk,by omega,hkm⟩
    obtain ⟨k,hk,hki,hkm⟩ := hocc
    refine ⟨p,hp,hpm,?_⟩
    rw [index_val hk hkm, index_val hj hjp]
    omega
  intro m hm
  by_cases h : m ≤ 10
  · exact initial.1 m hm h
  constructor
  · intro hrec
    by_cases hp : m.Prime
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
    obtain ⟨p,hp,hpm,hw⟩ := bound m (by omega) hp
    exact absurd (hrec p hp.pos hpm) (not_lt_of_ge hw.le)
  · intro hs j hj hjm
    have hp : m.Prime := by
      rcases hs with e | e | e | e | hp
      · omega
      · omega
      · omega
      · omega
      · exact hp
    by_cases hsmall : j ≤ 10
    · have hb := initial.2 j hj hsmall
      by_cases he : m = 11
      · subst m
        exact hb
      exact lt_trans hb (prime_w (by decide) hp (by omega))
    by_cases hprime : j.Prime
    · exact prime_w hprime hp hjm
    obtain ⟨p,hpp,hpj,hw⟩ := bound j (by omega) hprime
    exact lt_trans hw (prime_w hpp hp (by omega))

end OMA.R_oeis_a373789_R1
