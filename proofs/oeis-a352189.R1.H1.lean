import OMAReductions.R_oeis_a352189_R1

-- Credit: @eltociear
/-! For a prime fresh as a divisor, multiplying it by a common prime factor
of the two consecutive terms produces an unused competitor. Minimality
forces equality, and the resulting prime is chosen at the next step.
If any prime were absent forever, the same competitors would put a
uniform bound on all later terms, contradicting injectivity. -/
open OMA.S_oeis_a352189

private def preferred (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  Eligible a n m ∧ ((∃ u, Eligible a n u ∧ u.Coprime (a n)) → m.Coprime (a n))

private noncomputable def next (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m | preferred a n m}

private lemma next_least (a : ℕ → ℕ) (n : ℕ) (h : 1 < a (n+1)) :
    IsLeast {m | preferred a n m} (next a n) := by
  classical
  have least {S : Set ℕ} (hne : S.Nonempty) : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  by_cases hc : ∃ u, Eligible a n u ∧ u.Coprime (a n)
  · obtain ⟨u,hu,hcop⟩ := hc
    exact least ⟨u,hu,fun _ => hcop⟩
  · let B := (Finset.range (n+2)).sup a + 1
    have hB : ∀ i < n+2, a i < B := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_range.mpr hi))
    have hBm : B ≤ a (n+1)*B := Nat.le_mul_of_pos_left _ (by omega)
    apply least
    refine ⟨a (n+1)*B, ⟨by dsimp [B] at *; omega,
      fun i hi he => (hB i hi).not_ge (he ▸ hBm), ?_⟩, fun h' => (hc h').elim⟩
    rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]

private noncomputable def greedyTerms : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => next (fun i => if _hi : i < n+2 then greedyTerms i else 0) n
termination_by n => n

private lemma pref_congr {a b : ℕ → ℕ} {n : ℕ}
    (he : ∀ i < n+2, a i = b i) (m : ℕ) : preferred a n m ↔ preferred b n m := by
  have eligible (m : ℕ) : Eligible a n m ↔ Eligible b n m := by
    unfold Eligible
    rw [he (n+1) (by omega)]
    constructor <;> rintro ⟨hp, hu, hg⟩ <;> refine ⟨hp, ?_, hg⟩
    · intro i hi
      rw [← he i hi]
      exact hu i hi
    · intro i hi
      rw [he i hi]
      exact hu i hi
  unfold preferred
  simp only [eligible, he n (by omega)]

private lemma prefix_least (n : ℕ) (h : 1 < greedyTerms (n+1)) :
    IsLeast {m | preferred greedyTerms n m} (greedyTerms (n+2)) := by
  let a := fun i => if i < n+2 then greedyTerms i else 0
  have ha : ∀ i < n+2, a i = greedyTerms i := fun i hi => if_pos hi
  rw [greedyTerms]
  change IsLeast {m | preferred greedyTerms n m} (next a n)
  have eq : {m | preferred a n m} = {m | preferred greedyTerms n m} :=
    Set.ext (pref_congr ha)
  rw [← eq]
  apply next_least
  rwa [ha (n+1) (by omega)]

private lemma seq_more (n : ℕ) : 1 < greedyTerms (n+1) := by
  induction n with
  | zero => rw [greedyTerms]; decide
  | succ n ih =>
    have hh := (prefix_least n ih).1.1.2.2
    have hle := Nat.gcd_le_left (greedyTerms (n+1)) (show 0 < greedyTerms (n+2) from (prefix_least n ih).1.1.1)
    exact lt_of_lt_of_le hh hle

private lemma greedySeq : Greedy greedyTerms :=
  ⟨by rw [greedyTerms], by rw [greedyTerms], fun n => prefix_least n (seq_more n)⟩

namespace GreedyFactors

variable {a : ℕ → ℕ} (g : Greedy a)

include g in
private lemma unused {i j : ℕ} (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      simp [hi, g.1, g.2.1]
    | succ n => exact (g.2.2 n).1.1.2.1 i h

include g in
private lemma inj : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact ((unused g h) e).elim
  · exact h
  · exact ((unused g h) e.symm).elim

private lemma eligiblePrime {n m : ℕ} (hm : Eligible a n m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ∣ a (n+1) := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm.2.2)
  exact ⟨q,hq,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

private lemma fresh_candidate {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ i < n+2, ¬ p ∣ a i) (hlast : q ∣ a (n+1)) :
    Eligible a n (p*q) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, fun i hi he => fresh i hi (he ▸ dvd_mul_right p q), ?_⟩
  exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
    (Nat.dvd_gcd (dvd_mul_left q p) hlast))

private lemma fresh_preferred {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ i < n+2, ¬ p ∣ a i) (hlast : q ∣ a (n+1))
    (hc : (∃ u, Eligible a n u ∧ u.Coprime (a n)) → q.Coprime (a n)) :
    preferred a n (p*q) :=
  ⟨fresh_candidate hp hq fresh hlast,
    fun h => (hp.coprime_iff_not_dvd.mpr (fresh n (by omega))).mul_left (hc h)⟩

include g in
/-- A prime's first occurrence as a divisor forces it to be the next term.
Any smaller prime must already have divided an earlier term. -/
private lemma first {p n : ℕ} (hp : p.Prime) (hd : p ∣ a (n+2))
    (fresh : ∀ i < n+2, ¬ p ∣ a i) :
    a (n+3) = p ∧ ∀ r, r.Prime → r < p → ∃ i < n+2, r ∣ a i := by
  have hg : IsLeast {m | preferred a n m} (a (n+2)) := g.2.2 n
  obtain ⟨q,hq,hqm,hql⟩ := eligiblePrime hg.1.1
  have hpc : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    fun h => fresh (n+1) (by omega) (h.trans hql)
  have cop (h : ∃ m, Eligible a n m ∧ m.Coprime (a n)) : q.Coprime (a n) :=
    (hg.1.2 h).coprime_dvd_left hqm
  have eq : a (n+2) = p*q := le_antisymm
    (hg.2 (fresh_preferred hp hq fresh hql cop))
    (Nat.le_of_dvd hg.1.1.1 (hpc.mul_dvd_of_dvd_of_dvd hd hqm))
  constructor
  · have pp : Eligible a (n+1) p := by
      refine ⟨hp.pos, ?_, ?_⟩
      · intro i hi he
        by_cases heq : i = n+2
        · subst i
          rw [eq] at he
          have := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
          omega
        · exact fresh i (by omega) (he ▸ dvd_refl p)
      · rw [Nat.gcd_eq_left hd]
        exact hp.one_lt
    have cp := hp.coprime_iff_not_dvd.mpr (fresh (n+1) (by omega))
    have hg' : IsLeast {m | preferred a (n+1) m} (a (n+3)) := g.2.2 (n+1)
    apply le_antisymm (hg'.2 ⟨pp,fun _ => cp⟩)
    have hEl : Eligible a (n+1) (a (n+3)) := hg'.1.1
    obtain ⟨r,hr,hrm,hrl⟩ := eligiblePrime hEl
    change r ∣ a (n+2) at hrl
    rw [eq] at hrl
    rcases hr.dvd_mul.mp hrl with hh | hh
    · have er := (Nat.dvd_prime hp).mp hh
      have : r = p := er.resolve_left hr.ne_one
      exact Nat.le_of_dvd hEl.1 (this ▸ hrm)
    · have er := (Nat.dvd_prime hq).mp hh
      have : r = q := er.resolve_left hr.ne_one
      have hcop := hg'.1.2 ⟨p,pp,cp⟩
      exact ((hq.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (this ▸ hrm))) hql).elim
  · intro r hr hrp
    by_contra! hn
    have hle := hg.2 (fresh_preferred hr hq hn hql cop)
    rw [eq] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrp hq.pos)) hle

include g in
private lemma occurs_before {p j : ℕ} (hp : p.Prime) (hd : p ∣ a j) :
    ∃ i ≤ j+1, a i = p := by
  let h : ∃ i, p ∣ a i := ⟨j,hd⟩
  have hs := Nat.find_spec h
  have hmin := Nat.find_min' h hd
  have ff (k : ℕ) (hk : k < Nat.find h) : ¬p ∣ a k := Nat.find_min h hk
  generalize Nat.find h = k at hs hmin ff
  cases k with
  | zero => exact (hp.not_dvd_one (g.1 ▸ hs)).elim
  | succ k =>
    cases k with
    | zero =>
      rw [g.2.1] at hs
      exact ⟨1,by omega, g.2.1.trans (((Nat.dvd_prime Nat.prime_two).mp hs).resolve_left hp.ne_one).symm⟩
    | succ k =>
      exact ⟨k+3,by omega,(first g hp hs ff).1⟩

include g in
private lemma order {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hi : a i = p) (hj : a j = q) : i < j := by
  let h : ∃ k, q ∣ a k := ⟨j,hj ▸ dvd_refl q⟩
  have hs := Nat.find_spec h
  have ff (k : ℕ) (hk : k < Nat.find h) : ¬q ∣ a k := Nat.find_min h hk
  generalize Nat.find h = k at hs ff
  cases k with
  | zero => exact (hq.not_dvd_one (g.1 ▸ hs)).elim
  | succ k =>
    cases k with
    | zero =>
      rw [g.2.1] at hs
      have hq2 := ((Nat.dvd_prime Nat.prime_two).mp hs).resolve_left hq.ne_one
      have := hp.two_le
      omega
    | succ k =>
      obtain ⟨eq,old⟩ := first g hq hs ff
      obtain ⟨u,hu,hpu⟩ := old p hp hpq
      obtain ⟨v,hv,ev⟩ := occurs_before g hp hpu
      have ei := inj g (hi.trans ev.symm)
      have ej := inj g (hj.trans eq.symm)
      omega

include g in
private lemma every (p : ℕ) (hp : p.Prime) : ∃ i, a i = p := by
  by_contra! habs
  have nodvd (i : ℕ) : ¬p ∣ a i := fun hd => by
    obtain ⟨j,_,hj⟩ := occurs_before g hp hd
    exact habs j hj
  have small_factor {n} {q : ℕ} (hq : q.Prime) (hd : q ∣ a (n+1)) : q < p := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hlt
    · exact nodvd (n+1) (he ▸ hd)
    · let h : ∃ k, q ∣ a k := ⟨n+1,hd⟩
      have hs := Nat.find_spec h
      have ff (k : ℕ) (hk : k < Nat.find h) : ¬q ∣ a k := Nat.find_min h hk
      generalize Nat.find h = k at hs ff
      cases k with
      | zero => exact (hq.not_dvd_one (g.1 ▸ hs)).elim
      | succ k =>
        cases k with
        | zero =>
          rw [g.2.1] at hs
          have := ((Nat.dvd_prime Nat.prime_two).mp hs).resolve_left hq.ne_one
          have := hp.two_le
          omega
        | succ k =>
          obtain ⟨i,_,hi⟩ := (first g hq hs ff).2 p hp hlt
          exact nodvd i hi
  have bounded (n : ℕ) : a (n+2) ≤ p*p := by
    have hg : IsLeast {m | preferred a n m} (a (n+2)) := g.2.2 n
    obtain ⟨q,hq,hd,hl⟩ := eligiblePrime hg.1.1
    have cp (h : ∃ m, Eligible a n m ∧ m.Coprime (a n)) : q.Coprime (a n) :=
      (hg.1.2 h).coprime_dvd_left hd
    exact (hg.2 (fresh_preferred hp hq (fun i _ => nodvd i) hl cp)).trans
      (Nat.mul_le_mul_left p (small_factor hq hl).le)
  let f : Fin (p*p+2) → Fin (p*p+1) := fun i => ⟨a (i.val+2), Nat.lt_succ_of_le (bounded i)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Fin.ext
    have hh := inj g (congrArg Fin.val h)
    omega
  have hc := Fintype.card_le_of_injective f hf
  simp at hc

end GreedyFactors

theorem OMA.solution : OMA.R_oeis_a352189_R1.H1 := by
  exact ⟨greedyTerms,greedySeq,GreedyFactors.inj greedySeq,
    GreedyFactors.every greedySeq, fun _ _ _ _ => GreedyFactors.order greedySeq⟩
