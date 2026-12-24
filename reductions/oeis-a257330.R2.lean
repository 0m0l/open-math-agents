import OMAStatements.S_oeis_a257330

-- Reduction oeis-a257330.R2 of oeis-a257330.
-- Constructs the greedy four-arm coprime spiral sequence, proves existence, uniqueness,
-- injectivity, strict lower bound (> 1), and the Radical Dominance Theorem:
--   if `1 < v < a n` and every prime factor of `v` divides `a n`, then `v` appears before `n`.
-- Using Radical Dominance and Euclid's infinitude of primes, surjectivity onto all `v > 1`
-- reduces to occurrence of all squarefree `s > 1`, which splits cleanly by parity into:
--   H1: every odd squarefree `s > 1` occurs in `a`;
--   H2: whenever an odd squarefree `s > 1` occurs in `a`, `2 * s` also occurs in `a`.

namespace OMA.R_oeis_a257330_R2

open OMA.S_oeis_a257330

private def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)

private theorem exists_eligible_step (n : ℕ) (f : ∀ j < n, ℕ)
    (hf : ∀ j (hj : j < n), 0 < f j hj) :
    ∃ v : ℕ, 1 < v ∧ (∀ j (hj : j < n), f j hj ≠ v) ∧
      ∀ j (hj : j < n), Adjacent (position j) (position n) → Nat.Coprime v (f j hj) := by
  let M : ℕ := (Finset.range n).attach.sup (fun x => f x.1 (Finset.mem_range.mp x.2)) + 2
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
  refine ⟨p, hp.one_lt, ?_, ?_⟩
  · intro j hj
    have hle : f j hj ≤ (Finset.range n).attach.sup
        (fun x => f x.1 (Finset.mem_range.mp x.2)) :=
      Finset.le_sup
        (f := fun x : {x // x ∈ Finset.range n} => f x.1 (Finset.mem_range.mp x.2))
        (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr hj⟩)
    omega
  · intro j hj _
    have hle : f j hj ≤ (Finset.range n).attach.sup
        (fun x => f x.1 (Finset.mem_range.mp x.2)) :=
      Finset.le_sup
        (f := fun x : {x // x ∈ Finset.range n} => f x.1 (Finset.mem_range.mp x.2))
        (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr hj⟩)
    have hlt : f j hj < p := by omega
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have := Nat.le_of_dvd (hf j hj) hdvd
    omega

open Classical in
private noncomputable def seqSub : ℕ → {v : ℕ // 1 < v} :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if _ : n = 0 then ⟨2, by omega⟩
    else if _ : n = 1 then ⟨3, by omega⟩
    else if _ : n = 2 then ⟨5, by omega⟩
    else if _ : n = 3 then ⟨7, by omega⟩
    else
      let hex : ∃ v : ℕ, 1 < v ∧ (∀ j (hj : j < n), (rec j hj).1 ≠ v) ∧
          ∀ j (hj : j < n), Adjacent (position j) (position n) → Nat.Coprime v (rec j hj).1 :=
        exists_eligible_step n (fun j hj => (rec j hj).1)
          (fun j hj => lt_trans Nat.zero_lt_one (rec j hj).2)
      ⟨Nat.find hex, (Nat.find_spec hex).1⟩

private noncomputable def seq (n : ℕ) : ℕ := (seqSub n).1

private theorem seq_zero : seq 0 = 2 := by
  rw [seq, seqSub, WellFounded.fix_eq]; simp

private theorem seq_one : seq 1 = 3 := by
  rw [seq, seqSub, WellFounded.fix_eq]; simp

private theorem seq_two : seq 2 = 5 := by
  rw [seq, seqSub, WellFounded.fix_eq]; simp

private theorem seq_three : seq 3 = 7 := by
  rw [seq, seqSub, WellFounded.fix_eq]; simp

open Classical in
private theorem seq_isLeast {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {v : ℕ | Eligible seq n v} (seq n) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have hdef : seq n = Nat.find (exists_eligible_step n (fun j _ => seq j)
      (fun j _ => lt_trans Nat.zero_lt_one (seqSub j).2)) := by
    conv_lhs => rw [seq, seqSub, WellFounded.fix_eq]
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    rfl
  constructor
  · rw [hdef]
    exact Nat.find_spec (exists_eligible_step n (fun j _ => seq j)
      (fun j _ => lt_trans Nat.zero_lt_one (seqSub j).2))
  · intro v hv
    rw [hdef]
    exact Nat.find_min' (exists_eligible_step n (fun j _ => seq j)
      (fun j _ => lt_trans Nat.zero_lt_one (seqSub j).2)) hv

private theorem greedy_exists : ∃ a : ℕ → ℕ, Greedy a :=
  ⟨seq, seq_zero, seq_one, seq_two, seq_three, fun _ hn => seq_isLeast hn⟩

private theorem greedy_unique {a b : ℕ → ℕ} (ha : Greedy a) (hb : Greedy b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : 4 ≤ n
    · have hset : {v : ℕ | Eligible a n v} = {v : ℕ | Eligible b n v} := by
        ext v
        simp only [Set.mem_ofPred_eq, Eligible]
        constructor <;> rintro ⟨hv, hne, hcop⟩ <;> refine ⟨hv, ?_, ?_⟩
        · intro j hj; rw [← ih j hj]; exact hne j hj
        · intro j hj hadj; rw [← ih j hj]; exact hcop j hj hadj
        · intro j hj; rw [ih j hj]; exact hne j hj
        · intro j hj hadj; rw [ih j hj]; exact hcop j hj hadj
      have ha_least := ha.2.2.2.2 n hn4
      have hb_least := hb.2.2.2.2 n hn4
      rw [hset] at ha_least
      exact ha_least.unique hb_least
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ha.1.trans hb.1.symm
      · exact ha.2.1.trans hb.2.1.symm
      · exact ha.2.2.1.trans hb.2.2.1.symm
      · exact ha.2.2.2.1.trans hb.2.2.2.1.symm

private theorem greedy_gt_one {a : ℕ → ℕ} (ha : Greedy a) : ∀ n : ℕ, 1 < a n := by
  intro n
  by_cases hn4 : 4 ≤ n
  · exact (ha.2.2.2.2 n hn4).1.1
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [ha.1]; omega
    · rw [ha.2.1]; omega
    · rw [ha.2.2.1]; omega
    · rw [ha.2.2.2.1]; omega

private theorem greedy_injective {a : ℕ → ℕ} (ha : Greedy a) : Function.Injective a := by
  obtain ⟨h0, h1, h2, h3, hleast⟩ := ha
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hj4 : 4 ≤ j
    · exact (hleast j hj4).1.2.1 i hlt hij
    · have : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2 ∨ j = 3) := by omega
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> omega
  · by_cases hi4 : 4 ≤ i
    · exact (hleast i hi4).1.2.1 j hgt hij.symm
    · have : (j = 0 ∨ j = 1 ∨ j = 2) ∧ (i = 1 ∨ i = 2 ∨ i = 3) := by omega
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> omega

/-- Radical Dominance: if `1 < v < a n` (`n ≥ 4`) and every prime factor of `v` divides `a n`,
then `v` must already have appeared at some index `j < n`. -/
private theorem radical_dominance {a : ℕ → ℕ} (ha : Greedy a) {n v : ℕ}
    (hn : 4 ≤ n) (hv : 1 < v) (hlt : v < a n)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ a n) : ∃ j < n, a j = v := by
  by_contra hmiss
  have hne : ∀ j < n, a j ≠ v := fun j hj h => hmiss ⟨j, hj, h⟩
  have hleast := ha.2.2.2.2 n hn
  have helig : Eligible a n v := by
    refine ⟨hv, hne, ?_⟩
    intro j hj hadj
    have hcop_an : Nat.Coprime (a n) (a j) := hleast.1.2.2 j hj hadj
    by_contra hncop
    have hg_ne1 : Nat.gcd v (a j) ≠ 1 := hncop
    let p : ℕ := (Nat.gcd v (a j)).minFac
    have hp : p.Prime := Nat.minFac_prime hg_ne1
    have hp_gcd : p ∣ Nat.gcd v (a j) := Nat.minFac_dvd _
    have hp_v : p ∣ v := hp_gcd.trans (Nat.gcd_dvd_left v (a j))
    have hp_aj : p ∣ a j := hp_gcd.trans (Nat.gcd_dvd_right v (a j))
    have hp_an : p ∣ a n := hrad p hp hp_v
    have hp_one : p ∣ 1 := hcop_an.gcd_eq_one ▸ Nat.dvd_gcd hp_an hp_aj
    exact hp.not_dvd_one hp_one
  have hle : a n ≤ v := hleast.2 helig
  omega

private theorem squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs_prime q hq
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hpq ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

/-- Surjectivity onto all integers `v > 1` reduces to occurrence of all squarefree `s > 1`. -/
private theorem surjective_of_squarefree_occurs {a : ℕ → ℕ} (ha : Greedy a)
    (hsf_occ : ∀ s : ℕ, 1 < s → Squarefree s → ∃ n : ℕ, a n = s) :
    ∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v := by
  intro v hv
  let s : ℕ := ∏ p ∈ v.primeFactors, p
  have hs_pos : 0 < s := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hs_sf : Squarefree s := squarefree_prod_primes v.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max v 7 + 1)
  have hq_gt_v : v < q := by omega
  have hq_gt_7 : 7 < q := by omega
  have hcop_sq : Nat.Coprime s q := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ v := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hlt : p < q := by omega
    exact (hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd hp_prime.pos hdvd; omega).symm
  have hs'_sf : Squarefree (s * q) :=
    (Nat.squarefree_mul hcop_sq).mpr ⟨hs_sf, hq_prime.squarefree⟩
  have hs'_gt_seven : 7 < s * q := by nlinarith
  obtain ⟨n, hn⟩ := hsf_occ (s * q) (by omega) hs'_sf
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [ha.1] at hn; omega
    · rw [ha.2.1] at hn; omega
    · rw [ha.2.2.1] at hn; omega
    · rw [ha.2.2.2.1] at hn; omega
  have hv_lt : v < a n := by rw [hn]; nlinarith
  have hrad : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ a n := by
    intro p hp hdv
    rw [hn]
    have hmem : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdv, by omega⟩
    exact (Finset.dvd_prod_of_mem _ hmem).trans (dvd_mul_right s q)
  obtain ⟨j, _, hj⟩ := radical_dominance ha hn4 hv hv_lt hrad
  exact ⟨j, hj⟩

/-- Every odd squarefree integer greater than 1 occurs in the greedy sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ s : ℕ, 1 < s → Odd s → Squarefree s → ∃ n : ℕ, a n = s

/-- Whenever an odd squarefree integer `s > 1` occurs in the greedy sequence, `2 * s` also occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ s : ℕ, 1 < s → Odd s → Squarefree s → (∃ n : ℕ, a n = s) → ∃ n : ℕ, a n = 2 * s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257330.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := greedy_exists
  refine ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ?_⟩
  refine surjective_of_squarefree_occurs ha ?_
  intro s hs hsf
  by_cases hs2 : s = 2
  · exact ⟨0, by rw [ha.1, hs2]⟩
  · by_cases hodd : Odd s
    · exact h1 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 s hs hodd hsf
    · have heven : Even s := Nat.not_odd_iff_even.mp hodd
      obtain ⟨t, ht⟩ := heven
      have ht_eq : s = 2 * t := by omega
      have ht_gt : 1 < t := by omega
      have ht_sf : Squarefree t := by
        rw [ht_eq] at hsf
        exact hsf.of_mul_right
      have ht_odd : Odd t := by
        by_contra hnot
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
        have h4 : 2 * 2 ∣ s := ⟨k, by omega⟩
        have hunit : IsUnit (2 : ℕ) := hsf 2 h4
        rw [Nat.isUnit_iff] at hunit
        omega
      have ht_occ : ∃ n : ℕ, a n = t :=
        h1 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 t ht_gt ht_odd ht_sf
      rw [ht_eq]
      exact h2 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 t ht_gt ht_odd ht_sf ht_occ

end OMA.R_oeis_a257330_R2
