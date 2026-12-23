import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1_H1_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  let F : ℕ := 17 ^ 512 + 1
  let step := fun p r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ p + 1
  let reached := fun p : ℕ =>
    ∃ b : ℕ, (b = 5 ∨ b.Prime ∧ b ≠ 2 ∧ b ≠ 17 ∧ b ∣ F) ∧
      Relation.ReflTransGen step b p
  let term := fun i : ℕ => if i = 0 then F else i + 1
  (∃ i j r : ℕ, (i = 0 ∨ reached i) ∧ (j = 0 ∨ reached j) ∧
    r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧
    ((i = j ∧ r ^ 2 ∣ term i) ∨ (i ≠ j ∧ r ∣ term i ∧ r ∣ term j))) ∨
  (∃ S : Finset ℕ, (∀ p ∈ S, reached p) ∧
    2 * (∏ p ∈ S, p) < (∏ p ∈ S, (p + 1)))

def H2 : Prop :=
  let F : ℕ := 17 ^ 1024 + 1
  let step := fun p r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ p + 1
  let reached := fun p : ℕ =>
    ∃ b : ℕ, (b = 5 ∨ b.Prime ∧ b ≠ 2 ∧ b ≠ 17 ∧ b ∣ F) ∧
      Relation.ReflTransGen step b p
  let term := fun i : ℕ => if i = 0 then F else i + 1
  (∃ i j r : ℕ, (i = 0 ∨ reached i) ∧ (j = 0 ∨ reached j) ∧
    r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧
    ((i = j ∧ r ^ 2 ∣ term i) ∨ (i ≠ j ∧ r ∣ term i ∧ r ∣ term j))) ∨
  (∃ S : Finset ℕ, (∀ p ∈ S, reached p) ∧
    2 * (∏ p ∈ S, p) < (∏ p ∈ S, (p + 1)))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1.H1 := by
  intro h512 h1024
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1.H1
  refine ⟨0, ?_⟩
  intro n t m hn rep
  dsimp only
  intro _ _ _ five eq om tt _
  exfalso
  let F : ℕ := 17 ^ (2 ^ t) + 1
  let step := fun p r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ p + 1
  let reached := fun p : ℕ =>
    ∃ b : ℕ, (b = 5 ∨ b.Prime ∧ b ≠ 2 ∧ b ≠ 17 ∧ b ∣ F) ∧
      Relation.ReflTransGen step b p
  let term := fun i : ℕ => if i = 0 then F else i + 1
  have cert :
      (∃ i j r : ℕ, (i = 0 ∨ reached i) ∧ (j = 0 ∨ reached j) ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧
        ((i = j ∧ r ^ 2 ∣ term i) ∨ (i ≠ j ∧ r ∣ term i ∧ r ∣ term j))) ∨
      (∃ S : Finset ℕ, (∀ p ∈ S, reached p) ∧
        2 * (∏ p ∈ S, p) < (∏ p ∈ S, (p + 1))) := by
    rcases tt with ht | ht
    · have f : F = 17 ^ 512 + 1 := by
        dsimp only [F]
        rw [ht, show (2 : ℕ) ^ 9 = 512 by decide]
      simpa only [H1, reached, step, term, f] using h512
    · have f : F = 17 ^ 1024 + 1 := by
        dsimp only [F]
        rw [ht, show (2 : ℕ) ^ 10 = 1024 by decide]
      simpa only [H2, reached, step, term, f] using h1024
  have lift : F ∣ 1 + 17 ^ n.factorization 17 := by
    dsimp only [F]
    rw [eq, pow_mul, add_comm 1]
    simpa using om.nat_add_dvd_pow_add_pow (17 ^ (2 ^ t)) 1
  have h17 := (rep 17).mpr rfl
  obtain ⟨d17, hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  have p17 := Nat.mem_primeFactors.mpr ⟨h17.1, d17, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn p17 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun _ pr d =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr h17.1).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨close, _, unique, _, _, _, seed, out17⟩ := facts hP hK E
  have mem5 : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, five, hn.2.ne'⟩⟩, by decide⟩
  have inP {p : ℕ} (hp : reached p) : p ∈ P := by
    obtain ⟨b, hb, path⟩ := hp
    have start : b ∈ P := by
      rcases hb with rfl | ⟨bp, b2, b17, bd⟩
      · exact mem5
      · exact seed b bp b2 (by simpa using b17) (bd.trans lift)
    induction path with
    | refl => exact start
    | tail _ edge ih =>
      obtain ⟨rp, r2, r17, d⟩ := edge
      exact close _ rp r2 (by simpa using r17) _ ih d
  have info {p : ℕ} (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 17 := by
    have hf := Finset.mem_filter.mp hp
    have he := Finset.mem_erase.mp hf.1
    exact ⟨he.2, he.1, fun h => hf.2 (Finset.mem_singleton.mpr h)⟩
  have one {p : ℕ} (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨pm, p2, p17'⟩ := info hp
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp pm
    have lower : 1 ≤ n.factorization p :=
      (pp.pow_dvd_iff_le_factorization hn.2.ne').mp (by simpa only [pow_one] using pd)
    have upper : ¬ 2 ≤ n.factorization p := by
      intro bound
      exact p17' ((rep p).mp ⟨pp, p2, (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr bound⟩)
    omega
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have termDvd {i : ℕ} (hi : i = 0 ∨ reached i) : term i ∣ 2 * n := by
    rcases hi with rfl | hi
    · have hit : 1 + 17 ^ n.factorization 17 ∣ 2 * n := by
        rw [← balance]
        exact Finset.dvd_prod_of_mem _ p17
      simpa only [term, if_pos rfl] using lift.trans hit
    · have ip := inP hi
      have i0 : i ≠ 0 := (Nat.mem_primeFactors.mp (info ip).1).1.ne_zero
      have d : 1 + i ^ n.factorization i ∣ 2 * n := by
        rw [← balance]
        exact Finset.dvd_prod_of_mem _ (info ip).1
      simpa only [term, if_neg i0, one ip, pow_one, Nat.add_comm 1 i] using d
  rcases cert with ⟨i, j, r, hi, hj, rp, r2, r17, collision⟩ | ⟨S, hS, large⟩
  · rcases collision with ⟨_, dsq⟩ | ⟨hij, di, dj⟩
    · have noTwo : ¬ 2 ∣ r := fun d =>
        r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp d).symm
      have cop : Nat.Coprime (r ^ 2) 2 := by
        apply Nat.Coprime.symm
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        rw [pow_two]
        exact fun d => (Nat.prime_two.dvd_mul.mp d).elim noTwo noTwo
      exact r17 ((rep r).mp ⟨rp, r2, cop.dvd_of_dvd_mul_left (dsq.trans (termDvd hi))⟩)
    · have rr : r ∉ ({17} : Finset ℕ) := by simpa using r17
      have supplier {k : ℕ} (hk : k = 0 ∨ reached k) (k0 : k ≠ 0)
          (d : r ∣ term k) : k ∈ P ∧ r ∣ k + 1 := by
        exact ⟨inP (hk.resolve_left k0), by simpa only [term, if_neg k0] using d⟩
      by_cases i0 : i = 0
      · subst i
        obtain ⟨jm, jd⟩ := supplier hj hij.symm dj
        have df : r ∣ F := by simpa only [term, if_pos rfl] using di
        exact out17 r rp r2 rr (df.trans lift) j jm jd
      · by_cases j0 : j = 0
        · subst j
          obtain ⟨im, id⟩ := supplier hi i0 di
          have df : r ∣ F := by simpa only [term, if_pos rfl] using dj
          exact out17 r rp r2 rr (df.trans lift) i im id
        · obtain ⟨im, id⟩ := supplier hi i0 di
          obtain ⟨jm, jd⟩ := supplier hj j0 dj
          exact hij (unique r rp r2 rr i im j jm id jd)
  · have sub : S ⊆ n.primeFactors := fun p hp => (info (inP (hS p hp))).1
    have power (p : ℕ) (hp : p ∈ S) : p ^ n.factorization p = p := by
      rw [one (inP (hS p hp)), pow_one]
    let D := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    let N := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
    have split (f : ℕ → ℕ) :
        (∏ p ∈ n.primeFactors \ S, f p) * (∏ p ∈ S, f p) =
          ∏ p ∈ n.primeFactors, f p := by
      first
      | exact Finset.prod_sdiff sub
      | exact Finset.prod_sdiff sub f
      | simpa only [mul_comm] using (Finset.prod_sdiff (f := f) sub)
    have prodn : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      first
      | exact Nat.prod_factorization_pow_eq_self hn.2.ne'
      | exact Nat.factorization_prod_pow_eq_self hn.2.ne'
      | simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.factorization_prod_pow_eq_self hn.2.ne')
      | exact?
    have dS : (∏ p ∈ S, p ^ n.factorization p) = (∏ p ∈ S, p) :=
      Finset.prod_congr rfl power
    have nS : (∏ p ∈ S, (1 + p ^ n.factorization p)) = (∏ p ∈ S, (p + 1)) :=
      Finset.prod_congr rfl (fun p hp => by rw [power p hp, Nat.add_comm 1 p])
    have dtotal : D * (∏ p ∈ S, p) = n := by
      have h := split (fun p => p ^ n.factorization p)
      rw [dS] at h
      exact h.trans prodn
    have ntotal : N * (∏ p ∈ S, (p + 1)) = 2 * n := by
      have h := split (fun p => 1 + p ^ n.factorization p)
      rw [nS] at h
      exact h.trans balance
    have dpos : 0 < D := by
      dsimp only [D]
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1.pos _
    have dle : D ≤ N := by
      dsimp only [D, N]
      first
      | exact Finset.prod_le_prod' (fun p _ => by omega)
      | exact Finset.prod_le_prod (fun p _ => Nat.zero_le _) (fun p _ => by omega)
    have impossible : 2 * n < 2 * n := calc
      2 * n = D * (2 * (∏ p ∈ S, p)) := by rw [← dtotal] <;> ac_rfl
      _ < D * (∏ p ∈ S, (p + 1)) := mul_lt_mul_of_pos_left large dpos
      _ ≤ N * (∏ p ∈ S, (p + 1)) := Nat.mul_le_mul_right _ dle
      _ = 2 * n := ntotal
    exact (lt_irrefl _) impossible

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1_H1_R2
