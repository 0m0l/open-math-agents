/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 16ea3c94f97c8aab549ae2c21e720b446c8dd5d4).
Proof from @bufoproover (PR #226799, commit 4c9b1b201496237c8ae07e54b1cfd899a20ffa60).
Source: https://github.com/bufoproover/open-math-agents/blob/4c9b1b201496237c8ae07e54b1cfd899a20ffa60/proofs/oeis-a376839.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a376839

namespace OMA.S_oeis_a376839

noncomputable abbrev b (n : ℕ) := a (n + 1)
noncomputable def miss (x : ℕ) := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
noncomputable def freshPrime (l : List ℕ) := sInf {p : ℕ | p.Prime ∧ p ∉ l}
noncomputable def freshMult (p : ℕ) (l : List ℕ) := sInf {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l}

lemma len_tab (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma b_next (n : ℕ) : b n = next (tab n) := by
  change (tab (n + 1)).getD n 0 = _
  rw [tab, List.getD_append_right _ _ _ _ (by simp [len_tab])]
  simp [len_tab]

lemma tab_step (n : ℕ) : tab (n + 1) = tab n ++ [b n] := by
  rw [b_next, tab]

lemma b_zero : b 0 = 1 := by rw [b_next]; rfl

open Classical in
lemma step_eq (n : ℕ) : b (n+1) = if KernelPrimorial (b n) then freshPrime (tab (n+1))
    else freshMult (miss (b n)) (tab (n+1)) := by
  rw [b_next (n+1)]
  simp only [next, len_tab, Nat.succ_ne_zero, if_false]
  rfl

lemma step_prime {n : ℕ} (h : KernelPrimorial (b n)) :
    b (n+1) = freshPrime (tab (n+1)) := by rw [step_eq, if_pos h]

lemma step_mult {n : ℕ} (h : ¬ KernelPrimorial (b n)) :
    b (n+1) = freshMult (miss (b n)) (tab (n+1)) := by rw [step_eq, if_neg h]

lemma mem_tab {x n : ℕ} : x ∈ tab n ↔ ∃ i < n, b i = x := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab_step, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, he⟩
      by_cases hin : i < n
      · exact Or.inl ⟨i, hin, he⟩
      · exact Or.inr (by simpa [show i = n by omega] using he.symm)

lemma list_bound (l : List ℕ) : ∃ B : ℕ, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max y B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left ..
    · exact (hB x hx).trans (le_max_right ..)

lemma freshPrime_spec (l : List ℕ) : (freshPrime l).Prime ∧ freshPrime l ∉ l := by
  obtain ⟨B, hB⟩ := list_bound l
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B+1)
  apply Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ p ∉ l})
  exact ⟨q, hqp, fun h => by have := hB q h; omega⟩

lemma freshPrime_le {l : List ℕ} {p : ℕ} (hp : p.Prime) (hm : p ∉ l) : freshPrime l ≤ p :=
  Nat.sInf_le (show p ∈ {p : ℕ | p.Prime ∧ p ∉ l} from ⟨hp, hm⟩)

lemma miss_spec {x : ℕ} (hx : 0 < x) : (miss x).Prime ∧ ¬ miss x ∣ x := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (x+1)
  apply Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ x})
  exact ⟨q, hqp, fun h => by have := Nat.le_of_dvd hx h; omega⟩

lemma miss_le {x p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ x) : miss x ≤ p :=
  Nat.sInf_le (show p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ x} from ⟨hp, hd⟩)

lemma dvd_of_lt_miss {x p : ℕ} (hp : p.Prime) (h : p < miss x) : p ∣ x := by
  by_contra hn
  exact (not_le_of_gt h) (miss_le hp hn)

lemma big_factor {x : ℕ} (h : ¬ KernelPrimorial x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ miss x < q := by
  unfold KernelPrimorial at h
  push Not at h
  obtain ⟨q, hq, hd, p, hp, hpq, hnd⟩ := h
  exact ⟨q, hq, hd, (miss_le hp hnd).trans_lt hpq⟩

lemma freshMult_spec {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    1 ≤ freshMult p l ∧ p ∣ freshMult p l ∧ freshMult p l ∉ l := by
  obtain ⟨B, hB⟩ := list_bound l
  have hg : B+1 ≤ p*(B+1) := by nlinarith
  apply Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l})
  exact ⟨p*(B+1), by omega, dvd_mul_right .., fun h => by
    have := hB _ h
    omega⟩

lemma freshMult_le {p m : ℕ} {l : List ℕ} (hm : 1 ≤ m) (hd : p ∣ m) (hn : m ∉ l) :
    freshMult p l ≤ m :=
  Nat.sInf_le (show m ∈ {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l} from ⟨hm, hd, hn⟩)

lemma b_spec (n : ℕ) : 0 < b n ∧ b n ∉ tab n := by
  induction n with
  | zero => simp [b_zero, tab]
  | succ n ih =>
    by_cases h : KernelPrimorial (b n)
    · rw [step_prime h]
      exact ⟨(freshPrime_spec _).1.pos, (freshPrime_spec _).2⟩
    · rw [step_mult h]
      exact ⟨(freshMult_spec (miss_spec ih.1).1.pos _).1,
        (freshMult_spec (miss_spec ih.1).1.pos _).2.2⟩

lemma b_inj : Function.Injective b := by
  have h : ∀ i j : ℕ, i < j → b i ≠ b j := fun i j hij he =>
    (b_spec j).2 (mem_tab.mpr ⟨i, hij, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

lemma mult_mem_of_not_prime {p : ℕ} {l : List ℕ} (hp : p.Prime)
    (h : ¬ (freshMult p l).Prime) : p ∈ l := by
  by_contra hn
  have hl := freshMult_le (l := l) hp.pos (dvd_refl p) hn
  have hg := Nat.le_of_dvd (freshMult_spec hp.pos l).1 (freshMult_spec hp.pos l).2.1
  apply h
  rw [le_antisymm hl hg]
  exact hp

open scoped BigOperators

abbrev primesBelow (r : ℕ) := (Finset.range r).filter Nat.Prime

def coreProd (r : ℕ) := ∏ p ∈ primesBelow r, p

lemma core_pos (r : ℕ) : 0 < coreProd r :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma prime_dvd_core {r p : ℕ} (hp : p.Prime) : p ∣ coreProd r ↔ p < r := by
  constructor
  · intro hd
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun n : ℕ => n) |>.mp hd
    obtain ⟨hr, hqp⟩ := Finset.mem_filter.mp hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq]
    exact Finset.mem_range.mp hr
  · intro h
    exact Finset.dvd_prod_of_mem (fun n : ℕ => n)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩)

lemma core_dvd {r x : ℕ} (h : ∀ p : ℕ, p.Prime → p < r → p ∣ x) : coreProd r ∣ x := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2
  · intro p hp
    exact h p (Finset.mem_filter.mp hp).2 (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)

lemma kernel_core_mul {r k : ℕ} (hk : 0 < k) (hkr : k < r) :
    KernelPrimorial (coreProd r * k) := by
  intro q hq hd p hp hpq
  have hqr : q < r := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact (prime_dvd_core hq).mp h
    · exact (Nat.le_of_dvd hk h).trans_lt hkr
  exact dvd_trans ((prime_dvd_core hp).mpr (hpq.trans hqr)) (dvd_mul_right ..)

lemma checkpoints {N r : ℕ} (hb : ∀ i ≤ N, (b i).Prime → b i < r)
    (S : Finset ℕ) (hs : ∀ y ∈ S, KernelPrimorial y ∧ y ∈ tab N) :
    S.card ≤ (primesBelow r).card := by
  classical
  have hidx (y : {y // y ∈ S}) : ∃ i < N, b i = y := mem_tab.mp (hs y y.2).2
  have hf (y : {y // y ∈ S}) : b ((hidx y).choose + 1) ∈ primesBelow r := by
    obtain ⟨hi, he⟩ := (hidx y).choose_spec
    have hk : KernelPrimorial (b ((hidx y).choose)) := by rw [he]; exact (hs y y.2).1
    have hp : (b ((hidx y).choose + 1)).Prime := by
      rw [step_prime hk]
      exact (freshPrime_spec _).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb _ (by omega) hp), hp⟩
  apply Finset.card_le_card_of_injective (f := fun y => ⟨_, hf y⟩)
  intro y z he
  have hh : b ((hidx y).choose + 1) = b ((hidx z).choose + 1) := congrArg Subtype.val he
  have hi := b_inj hh
  have he' : (hidx y).choose = (hidx z).choose := by omega
  apply Subtype.ext
  exact ((hidx y).choose_spec.2).symm.trans (he' ▸ (hidx z).choose_spec.2)

lemma miss_lt_frontier {N r : ℕ} (hr : r.Prime) (hb : ∀ i ≤ N, (b i).Prime → b i < r)
    (hk : ¬ KernelPrimorial (b N)) : miss (b N) < r := by
  by_contra h
  have hge : r ≤ miss (b N) := by omega
  obtain ⟨q, hqp, hqd, hql⟩ := big_factor hk
  have hqr : r < q := hge.trans_lt hql
  obtain ⟨k, he⟩ := core_dvd (r := r) (x := b N)
    (fun p hp hp' => dvd_of_lt_miss hp (hp'.trans_le hge))
  have hkp : 0 < k := by
    by_contra hz
    have hbN := (b_spec N).1
    rw [show k = 0 by omega, mul_zero] at he
    omega
  have hqk : q ∣ k := by
    rw [he] at hqd
    exact (hqp.dvd_mul.mp hqd).resolve_left (fun h' => by
      have := (prime_dvd_core hqp).mp h'
      omega)
  have hlarge : coreProd r * r ≤ b N := by
    rw [he]
    exact Nat.mul_le_mul_left _ (hqr.le.trans (Nat.le_of_dvd hkp hqk))
  have hnot : ¬ (b N).Prime := fun hp => by
    have hqq := Nat.le_of_dvd (b_spec N).1 hqd
    have hlt := hb N le_rfl hp
    omega
  cases N with
  | zero => exact hk (by rw [b_zero]; exact fun p hp hd => (hp.not_dvd_one hd).elim)
  | succ n =>
    have hprev : ¬ KernelPrimorial (b n) := fun h' =>
      hnot (by rw [step_prime h']; exact (freshPrime_spec _).1)
    let p := miss (b n)
    have hp : p.Prime := (miss_spec (b_spec n).1).1
    have hbval : b (n+1) = freshMult p (tab (n+1)) := step_mult hprev
    have hpseen : p ∈ tab (n+1) := mult_mem_of_not_prime hp (hbval ▸ hnot)
    obtain ⟨i, hi, hie⟩ := mem_tab.mp hpseen
    have hpr : p < r := by
      have hh := hb i hi.le (hie.symm ▸ hp)
      rwa [hie] at hh
    let S := (Finset.Ico 1 r).image (fun k => coreProd r * k)
    have hS := checkpoints hb S (by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hj1, hjr⟩ := Finset.mem_Ico.mp hj
      refine ⟨kernel_core_mul hj1 hjr, ?_⟩
      by_contra hn
      have hd : p ∣ coreProd r * j := dvd_trans ((prime_dvd_core hp).mpr hpr) (dvd_mul_right ..)
      have hle := freshMult_le (p := p) (Nat.mul_pos (core_pos r) hj1) hd hn
      rw [← hbval] at hle
      have hlt := Nat.mul_lt_mul_of_pos_left hjr (core_pos r)
      omega)
    have hcard : S.card = r - 1 := by
      dsimp [S]
      rw [Finset.card_image_of_injective _ (fun _ _ h' => Nat.eq_of_mul_eq_mul_left (core_pos r) h')]
      simp
    have hsmall : (primesBelow r).card ≤ r - 2 := by
      rw [← Nat.card_Ico 2 r]
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzr, hzp⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_Ico.mpr ⟨hzp.two_le, Finset.mem_range.mp hzr⟩
    have hr2 := hr.two_le
    omega

lemma primes_down (n : ℕ) : ∀ i < n, (b i).Prime → ∀ p < b i, p.Prime → p ∈ tab n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi hbi p hlt hp
    by_cases hin : i < n
    · obtain ⟨j, hj, he⟩ := mem_tab.mp (ih i hin hbi p hlt hp)
      exact mem_tab.mpr ⟨j, by omega, he⟩
    have hei : i = n := by omega
    subst i
    suffices p ∈ tab n by
      obtain ⟨j, hj, he⟩ := mem_tab.mp this
      exact mem_tab.mpr ⟨j, by omega, he⟩
    by_contra hn
    cases n with
    | zero => exact Nat.not_prime_one (b_zero ▸ hbi)
    | succ k =>
      by_cases hk : KernelPrimorial (b k)
      · have := freshPrime_le hp hn
        rw [← step_prime hk] at this
        omega
      · have hprior : ∀ j ≤ k, (b j).Prime → b j < p := by
          intro j hj hpj
          rcases lt_trichotomy (b j) p with h | h | h
          · exact h
          · exact (hn (mem_tab.mpr ⟨j, by omega, h⟩)).elim
          · exact (hn (ih j (by omega) hpj p h hp)).elim
        have hml := miss_lt_frontier hp hprior hk
        have hmp := (miss_spec (b_spec k).1).1
        have hd : miss (b k) ∣ b (k+1) := by
          rw [step_mult hk]
          exact (freshMult_spec hmp.pos _).2.1
        have := (Nat.prime_dvd_prime_iff_eq hmp hbi).mp hd
        omega

lemma eventually_large (B : ℕ) : ∃ N : ℕ, ∀ n ≥ N, B < b n := by
  induction B with
  | zero => exact ⟨0, fun n _ => (b_spec n).1⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, b j = B+1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max N (j+1), fun n hn => ?_⟩
      have h1 := hN n ((le_max_left ..).trans hn)
      have h2 : j+1 ≤ n := (le_max_right ..).trans hn
      have h3 : b n ≠ B+1 := fun he => by have := b_inj (he.trans hj.symm); omega
      omega
    · exact ⟨N, fun n hn => by have := hN n hn; have hn' : b n ≠ B+1 := fun he => h ⟨n, he⟩; omega⟩

lemma cofinal_primes (N : ℕ) : ∃ n ≥ N, (b n).Prime := by
  by_contra h
  have hn : ∀ n ≥ N, ¬ (b n).Prime := fun n hn hp => h ⟨n, hn, hp⟩
  obtain ⟨B, hB⟩ := list_bound (tab N)
  let y := (B+1).factorial
  have hypos : 0 < y := Nat.factorial_pos _
  have hylarge : B < y := lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.self_le_factorial _)
  have hyk : KernelPrimorial y := by
    intro q hq hqd p hp hpq
    exact hp.dvd_factorial.mpr (hpq.le.trans (hq.dvd_factorial.mp hqd))
  have hymissing : ∀ n, y ∉ tab n := by
    intro n hy
    obtain ⟨i, _, hi⟩ := mem_tab.mp hy
    by_cases hir : i < N
    · have := hB y (mem_tab.mpr ⟨i, hir, hi⟩)
      omega
    · have hk : KernelPrimorial (b i) := hi.symm ▸ hyk
      exact hn (i+1) (by omega) (by rw [step_prime hk]; exact (freshPrime_spec _).1)
  obtain ⟨L, hL⟩ := eventually_large y
  let j := max L N
  have hjN : N ≤ j := le_max_right ..
  have hjL : L ≤ j := le_max_left ..
  have hjk : ¬ KernelPrimorial (b j) := fun hk =>
    hn (j+1) (by omega) (by rw [step_prime hk]; exact (freshPrime_spec _).1)
  have hp := (miss_spec (b_spec j).1).1
  have hjval := step_mult hjk
  have hpseen := mem_tab.mp (mult_mem_of_not_prime hp (hjval ▸ hn (j+1) (by omega)))
  obtain ⟨i, _, hi⟩ := hpseen
  have hil : i < N := by
    by_contra hiN
    exact hn i (by omega) (hi.symm ▸ hp)
  have hpB := hB _ (mem_tab.mpr ⟨i, hil, hi⟩)
  have hd : miss (b j) ∣ y := hp.dvd_factorial.mpr (by omega)
  have hle := freshMult_le hypos hd (hymissing (j+1))
  rw [← hjval] at hle
  have := hL (j+1) (by omega)
  omega

lemma covered_of_uses {p m : ℕ} (hm : 0 < m) (hd : p ∣ m)
    (h : ∀ N : ℕ, ∃ n ≥ N, ¬ KernelPrimorial (b n) ∧ miss (b n) = p) : ∃ n, b n = m := by
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_large m
  obtain ⟨n, hnl, hk, he⟩ := h N
  have hval : b (n+1) = freshMult p (tab (n+1)) := by rw [step_mult hk, he]
  have hl := freshMult_le hm hd (l := tab (n+1)) (fun hx => by
    obtain ⟨i, _, hi⟩ := mem_tab.mp hx
    exact hn ⟨i, hi⟩)
  rw [← hval] at hl
  have := hN (n+1) (by omega)
  omega

lemma miss_two_of_prime {x : ℕ} (hp : x.Prime) (hlt : 2 < x) :
    ¬ KernelPrimorial x ∧ miss x = 2 := by
  have hnd : ¬ 2 ∣ x := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  exact ⟨fun hk => hnd (hk x hp (dvd_refl _) 2 Nat.prime_two hlt),
    le_antisymm (miss_le Nat.prime_two hnd) (miss_spec hp.pos).1.two_le⟩

lemma covered_even {m : ℕ} (hm : 0 < m) (hd : 2 ∣ m) : ∃ n, b n = m := by
  apply covered_of_uses hm hd
  intro N
  obtain ⟨K, hK⟩ := eventually_large 2
  obtain ⟨n, hn, hp⟩ := cofinal_primes (max N K)
  have h1 : N ≤ n := (le_max_left ..).trans hn
  have h2 : K ≤ n := (le_max_right ..).trans hn
  exact ⟨n, h1, miss_two_of_prime hp (hK n h2)⟩

lemma covered_all {m : ℕ} (hm : 0 < m) : ∃ n, b n = m := by
  by_cases h1 : m = 1
  · exact ⟨0, b_zero.trans h1.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  by_cases h2 : p = 2
  · exact covered_even hm (h2 ▸ hd)
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  apply covered_of_uses hm hd
  intro N
  obtain ⟨B, hB⟩ := list_bound (tab N)
  obtain ⟨q, hqg, hq⟩ := Nat.exists_infinite_primes (max B p + 1)
  have hqmax : max B p < q := by omega
  have hqp : p < q := (le_max_right B p).trans_lt hqmax
  have hqB : B < q := (le_max_left B p).trans_lt hqmax
  let x := coreProd p * q
  have hxp : 0 < x := Nat.mul_pos (core_pos p) hq.pos
  have hqd : q ∣ x := dvd_mul_left ..
  have hxd : 2 ∣ x := dvd_trans ((prime_dvd_core Nat.prime_two).mpr hp2) (dvd_mul_right ..)
  obtain ⟨n, hn⟩ := covered_even hxp hxd
  have hnl : N ≤ n := by
    by_contra hh
    have hle := hB x (mem_tab.mpr ⟨n, by omega, hn⟩)
    have := Nat.le_of_dvd hxp hqd
    omega
  have hpnd : ¬ p ∣ x := fun h => by
    rcases hp.dvd_mul.mp h with hl | hr
    · exact (lt_irrefl p) ((prime_dvd_core hp).mp hl)
    · exact (ne_of_lt hqp) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hr)
  refine ⟨n, hnl, ?_, ?_⟩
  · rw [hn]
    exact fun hk => hpnd (hk q hq hqd p hp hqp)
  · rw [hn]
    apply le_antisymm (miss_le hp hpnd)
    by_contra hh
    have hl : miss x < p := by omega
    exact (miss_spec hxp).2 (dvd_trans ((prime_dvd_core (miss_spec hxp).1).mpr hl) (dvd_mul_right ..))

end OMA.S_oeis_a376839

open OMA.S_oeis_a376839 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376839.main := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn
      change 1 ≤ n at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      exact (b_spec k).1
    · intro i hi j hj he
      change 1 ≤ i at hi
      change 1 ≤ j at hj
      obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, j = l+1 := ⟨j-1, by omega⟩
      exact congrArg (fun n : ℕ => n+1) (b_inj he)
    · intro m hm
      obtain ⟨n, hn⟩ := covered_all hm
      exact ⟨n+1, Nat.succ_pos _, hn⟩
  · intro i j hi hj hpi hpj hlt
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l+1 := ⟨j-1, by omega⟩
    have hmem := primes_down (l+1) l (by omega) hpj (b k) hlt hpi
    obtain ⟨v, hv, he⟩ := mem_tab.mp hmem
    have hvk : v = k := b_inj he
    change b k < b l at hlt
    have hne : k ≠ l := fun h => by rw [h] at hlt; exact (lt_irrefl _) hlt
    omega