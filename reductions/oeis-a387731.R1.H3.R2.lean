import OMAReductions.R_oeis_a387731_R1

-- Reduction oeis-a387731.R1.H3.R2 of step oeis-a387731.R1.H3
-- Credit: @TheBeems

namespace OMA.R_oeis_a387731_R1_H3_R2

open OMA.S_oeis_a387731

/-- The sequence has the same parity as its positive index. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → a n % 2 = n % 2

/-- Prime terms at odd indices followed immediately by an ascent are unbounded. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ,
    M < a (2 * n + 5) ∧ Nat.Prime (a (2 * n + 5)) ∧ a (2 * n + 5) < a (2 * n + 6)

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L17-L47 (via LTS Wiki)
private theorem next_admissible {p q : ℕ} {t : List ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) :
    ok (p :: q :: t) p q (next (p :: q :: t)) := by
  classical
  let l := p :: q :: t
  let M := l.sum + 1
  have hM : M ≤ p * M + 1 := by
    have hpM := Nat.mul_le_mul_right M (show 1 ≤ p by omega)
    simpa using hpM.trans (Nat.le_succ _)
  have hk : M ≤ q * (p * M + 1) := by
    exact hM.trans (by
      simpa using Nat.mul_le_mul_right (p * M + 1) (show 1 ≤ q by omega))
  have hlt {u : ℕ} (hu : u ∈ l) : u < q * (p * M + 1) :=
    (Nat.lt_succ_of_le (List.le_sum_of_mem hu)).trans_le hk
  have hcop : (q * (p * M + 1)).Coprime p := by
    apply Nat.Coprime.mul_left hpq.symm
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left p
  have hgcd : 1 < Nat.gcd (q * (p * M + 1)) q := by
    rw [Nat.gcd_eq_right (dvd_mul_right q _)]
    omega
  have havail : {k : ℕ | p < k ∧ ok l p q k}.Nonempty := by
    have hpk := hlt (u := p) (by simp [l])
    exact ⟨_, hpk, by omega, fun h => (hlt h).false, hcop, hgcd⟩
  change ok l p q
    (if h : ((Finset.range p).filter (fun k => ok l p q k)).Nonempty then
      ((Finset.range p).filter (fun k => ok l p q k)).max' h
    else sInf {k | p < k ∧ ok l p q k})
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · exact (Nat.sInf_mem havail).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L49-L61 (via LTS Wiki)
private theorem history_structure (m : ℕ) :
    ∃ p q t, hist m = p :: q :: t ∧ 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q := by
  induction m with
  | zero => exact ⟨3, 2, [1], rfl, by decide, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨p, q, t, h, hp, hq, hpq⟩ := ih
    let k := next (p :: q :: t)
    have hk : ok (p :: q :: t) p q k := next_admissible hp hq hpq
    have h2 : 2 ≤ k :=
      (show 2 ≤ Nat.gcd k q from hk.2.2.2).trans
        (Nat.le_of_dvd hk.1 (Nat.gcd_dvd_left k q))
    refine ⟨k, p, q :: t, ?_, h2, hp, hk.2.2.1⟩
    simp only [hist, h, k]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L68-L71 (via LTS Wiki)
private theorem value_at_step (m : ℕ) : a (m + 4) = next (hist m) := by
  unfold a
  rw [if_neg (by omega), show m + 4 - 3 = m + 1 by omega]
  rfl

private theorem history_value (m : ℕ) : hist (m + 1) = a (m + 4) :: hist m := by
  simp only [hist, value_at_step]

private theorem fresh_value (m : ℕ) : a (m + 4) ∉ hist m := by
  obtain ⟨p, q, t, h, hp, hq, hpq⟩ := history_structure m
  rw [value_at_step, h]
  exact (next_admissible hp hq hpq).2.1

private theorem head_ge_two {m p : ℕ} {t : List ℕ} (h : hist m = p :: t) : 2 ≤ p := by
  obtain ⟨q, r, s, h', hq, _, _⟩ := history_structure m
  have heq : p = q := (List.cons.inj (h.symm.trans h')).1
  rwa [heq]

private theorem occurs_of_mem (m : ℕ) {e : ℕ} (he : e ∈ hist m) :
    ∃ n : ℕ, 0 < n ∧ a n = e := by
  induction m with
  | zero =>
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · exact ⟨3, by omega, by simpa [a] using he.symm⟩
    · exact ⟨2, by omega, by simpa [a] using he.symm⟩
    · exact ⟨1, by omega, by simpa [a] using he.symm⟩
  | succ m ih =>
    rw [history_value m, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨m + 4, by omega, he.symm⟩
    · exact ih he

private theorem prefix_heads (n : ℕ) :
    hist (2 * n + 1) = a (2 * n + 4) :: hist (2 * n) ∧
      hist (2 * n + 2) = a (2 * n + 5) :: a (2 * n + 4) :: hist (2 * n) := by
  have he := history_value (2 * n)
  have ho := history_value (2 * n + 1)
  exact ⟨he, ho.trans (congrArg (List.cons _) he)⟩

private theorem even_admissible {p q e : ℕ} {t : List ℕ}
    (he : 0 < e) (heven : e % 2 = 0) (hqeven : q % 2 = 0)
    (hcop : e.Coprime p) (hfresh : e ∉ p :: q :: t) :
    ok (p :: q :: t) p q e := by
  have hdvd : 2 ∣ Nat.gcd e q :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (Nat.dvd_of_mod_eq_zero hqeven)
  have hge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q he) hdvd
  exact ⟨he, hfresh, hcop, by omega⟩

private theorem bounds_of_candidate {p q e : ℕ} {t : List ℕ}
    (he : e < p) (hok : ok (p :: q :: t) p q e) :
    e ≤ next (p :: q :: t) ∧ next (p :: q :: t) < p := by
  classical
  let s := (Finset.range p).filter (fun k => ok (p :: q :: t) p q k)
  have hm : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, hok⟩
  have hn : s.Nonempty := ⟨e, hm⟩
  have hnext : next (p :: q :: t) = s.max' hn := by
    change (if h : s.Nonempty then s.max' h else sInf {k | p < k ∧ ok (p :: q :: t) p q k})
      = s.max' hn
    rw [dif_pos hn]
  rw [hnext]
  exact ⟨Finset.le_max' s e hm,
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem s hn)).1⟩

private theorem predecessor_drop {p q : ℕ} {t : List ℕ}
    (hp : 2 ≤ p) (hpodd : p % 2 = 1) (hqeven : q % 2 = 0)
    (hfresh : p - 1 ∉ p :: q :: t) : next (p :: q :: t) = p - 1 := by
  have hcop' : (1 + (p - 1) * 1).Coprime (p - 1) := by
    rw [Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  have heq : 1 + (p - 1) * 1 = p := by omega
  rw [heq] at hcop'
  have hok := even_admissible (by omega) (by omega) hqeven hcop'.symm hfresh
  have h := bounds_of_candidate (by omega) hok
  omega

private theorem predecessor_unused {p u : ℕ} {l : List ℕ}
    (hp : 2 ≤ p) (hpodd : p % 2 = 1) (hfresh : p ∉ l)
    (hpairs : ∀ e : ℕ, e % 2 = 0 → e ∈ l → e = u ∨ e + 1 ∈ l)
    (hne : p - 1 ≠ u) : p - 1 ∉ p :: l := by
  intro hm
  rcases List.mem_cons.mp hm with heq | hm
  · omega
  · rcases hpairs (p - 1) (by omega) hm with h | h
    · exact hne h
    · have heq : p - 1 + 1 = p := by omega
      exact hfresh (heq ▸ h)

/-- At an even index, all earlier even terms except at most one have their successor in the history. -/
private theorem paired_evens (hpar : H1) (n : ℕ) :
    ∃ u : ℕ, ∀ e : ℕ, e % 2 = 0 → e ∈ hist (2 * n + 1) →
      e = u ∨ e + 1 ∈ hist (2 * n + 1) := by
  induction n with
  | zero =>
    refine ⟨a 4, ?_⟩
    intro e he hm
    have hbase : hist (2 * 0 + 1) = a 4 :: [3, 2, 1] := history_value 0
    rw [hbase] at hm ⊢
    rcases List.mem_cons.mp hm with hm | hm
    · exact Or.inl hm
    · have heq : e = 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      exact Or.inr (by simp [heq])
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    let p := a (2 * n + 5)
    let q := a (2 * n + 4)
    obtain ⟨he, ho⟩ : hist (2 * n + 1) = q :: hist (2 * n) ∧
        hist (2 * n + 2) = p :: q :: hist (2 * n) := prefix_heads n
    have hp2 := head_ge_two ho
    have hpf : p ∉ hist (2 * n + 1) := fresh_value (2 * n + 1)
    have hpodd : p % 2 = 1 := (hpar (2 * n + 5) (by omega)).trans (by omega)
    have hqeven : q % 2 = 0 := (hpar (2 * n + 4) (by omega)).trans (by omega)
    have hpo : hist (2 * n + 2) = p :: hist (2 * n + 1) := history_value (2 * n + 1)
    have htwo : hist (2 * (n + 1) + 1) = a (2 * n + 6) :: p :: hist (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, history_value (2 * n + 2), hpo]
    by_cases hpu : p - 1 = u
    · refine ⟨a (2 * n + 6), ?_⟩
      intro e hev hem
      rw [htwo] at hem ⊢
      rcases List.mem_cons.mp hem with hy | hem
      · exact Or.inl hy
      rcases List.mem_cons.mp hem with hp | hem
      · omega
      · right
        apply List.mem_cons_of_mem
        rcases hu e hev hem with heu | hpair
        · exact List.mem_cons.mpr (Or.inl (by omega))
        · exact List.mem_cons_of_mem _ hpair
    · have hpred : p - 1 ∉ p :: q :: hist (2 * n) := by
        rw [← he]
        exact predecessor_unused hp2 hpodd hpf hu hpu
      have hstep : a (2 * n + 6) = p - 1 := calc
        a (2 * n + 6) = next (hist (2 * n + 2)) := value_at_step (2 * n + 2)
        _ = p - 1 := by
          simpa only [ho] using predecessor_drop hp2 hpodd hqeven hpred
      refine ⟨u, ?_⟩
      intro e hev hem
      rw [htwo] at hem ⊢
      rcases List.mem_cons.mp hem with hy | hem
      · have hpair : e + 1 ∈ p :: hist (2 * n + 1) :=
          List.mem_cons.mpr (Or.inl (by omega))
        exact Or.inr (List.mem_cons_of_mem _ hpair)
      rcases List.mem_cons.mp hem with hp | hem
      · omega
      · rcases hu e hev hem with heu | hpair
        · exact Or.inl heu
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpair))

end

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1.H3 := by
  intro hpar hasAscents m hm
  by_cases hm1 : m = 1
  · subst m
    exact ⟨1, by omega, by simp [a]⟩
  obtain ⟨n, hbound, hprime, hrise⟩ := hasAscents m
  let p := a (2 * n + 5)
  let q := a (2 * n + 4)
  change m < p at hbound
  change Nat.Prime p at hprime
  obtain ⟨he, ho⟩ : hist (2 * n + 1) = q :: hist (2 * n) ∧
      hist (2 * n + 2) = p :: q :: hist (2 * n) := prefix_heads n
  have hp2 := head_ge_two ho
  have hpf : p ∉ hist (2 * n + 1) := fresh_value (2 * n + 1)
  have hpodd : p % 2 = 1 := (hpar (2 * n + 5) (by omega)).trans (by omega)
  have hqeven : q % 2 = 0 := (hpar (2 * n + 4) (by omega)).trans (by omega)
  have hstep : p < next (p :: q :: hist (2 * n)) := by
    change p < a ((2 * n + 2) + 4) at hrise
    rwa [value_at_step, ho] at hrise
  obtain ⟨u, hu⟩ := paired_evens hpar n
  have huval : p - 1 = u := by
    by_contra hnu
    have hpred : p - 1 ∉ p :: q :: hist (2 * n) := by
      rw [← he]
      exact predecessor_unused hp2 hpodd hpf hu hnu
    have hdrop := predecessor_drop hp2 hpodd hqeven hpred
    omega
  have even_mem (e : ℕ) (hepos : 0 < e) (hev : e % 2 = 0) (hep : e < p) :
      e ∈ hist (2 * n + 1) := by
    by_contra hnone
    have hef : e ∉ p :: q :: hist (2 * n) := by
      rw [List.mem_cons, ← he]
      exact fun h => h.elim (fun hEq => by omega) hnone
    have hpndvd : ¬ p ∣ e := fun hdvd => (not_le_of_gt hep) (Nat.le_of_dvd hepos hdvd)
    have hcop : e.Coprime p := ((Nat.coprime_or_dvd_of_prime hprime e).resolve_right hpndvd).symm
    have hsmall := (bounds_of_candidate hep (even_admissible hepos hev hqeven hcop hef)).2
    omega
  by_cases hme : m % 2 = 0
  · exact occurs_of_mem _ (even_mem m hm hme hbound)
  · have hpred := even_mem (m - 1) (by omega) (by omega) (by omega)
    rcases hu (m - 1) (by omega) hpred with hu' | hpair
    · omega
    · have hm' : m - 1 + 1 = m := by omega
      exact occurs_of_mem _ (hm' ▸ hpair)

end OMA.R_oeis_a387731_R1_H3_R2
