import OMAStatements.S_mo_71364

open OMA.S_mo_71364

namespace OMA.Mo71364

lemma identity (a b n : ℤ) (h : a ∣ b^2 - n) :
    ∃ c : ℤ, ∀ x : ℤ, (a*x + b)^2 - n = a * (a*x^2 + 2*b*x + c) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x => by linarith⟩

lemma scale (n : ℕ) (h₁ : 2^276 ≤ n) (h₂ : n < 2^277) :
    (196608 * 4364^10)^2 < 2*n ∧ 2*n < (196608 * 4519^10)^2 := by
  exact ⟨lt_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_left 2 h₁),
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 h₂.le) (by decide +kernel)⟩

lemma error_bound (t p l r : ℕ) (hp : 0 < p) (hl : l ≤ t / p) (hr : t / p ≤ r) :
    2*t ≤ 2*(p * nearer (t / p) l r) + p*(r - l + 2) ∧
    2*(p * nearer (t / p) l r) ≤ 2*t + p*(r - l) := by
  have h : 2*(t / p) ≤ 2*nearer (t / p) l r + (r - l) ∧
      2*nearer (t / p) l r ≤ 2*(t / p) + (r - l) := by
    unfold nearer
    split <;> omega
  have h₁ := Nat.mul_le_mul_left p h.1
  have h₂ := Nat.mul_le_mul_left p h.2
  have hd := Nat.mod_add_div t p
  have hm := Nat.mod_lt t hp
  have h₀ := Nat.zero_le (t % p)
  constructor <;> linarith

lemma products (s : Finset ℕ) (k : ℕ) (h : ∀ q ∈ s, Nat.Prime q) :
    ((s.powersetCard k).image fun u => ∏ q ∈ u, q).card = s.card.choose k := by
  refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_powersetCard k s)
  intro u hu v hv he
  have hu' := (Finset.mem_powersetCard.mp hu).1
  have hv' := (Finset.mem_powersetCard.mp hv).1
  exact (Nat.primeFactors_prod (s := u) fun q hq => h q (hu' hq)).symm.trans
    ((congrArg Nat.primeFactors he).trans
      (Nat.primeFactors_prod fun q hq => h q (hv' hq)))

lemma sqfree {s : Finset ℕ} (h : ∀ q ∈ s, Nat.Prime q) : Squarefree (∏ q ∈ s, q) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun q hq => (h q hq).prime.squarefree
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h _ hp) (h _ hq)).mpr hpq)

def N : ℕ := 170167272626579743541101915074614877035356138088094804762797158274886963477961138709

def B : ℕ := 1253747860046527938460755125202944816635776871716376755944693548940

def Q : ℕ := 2070986440133590158762896804506239588137618780225631062373218536331

def core : Finset ℕ := {3203, 3209, 3217, 3221}

def pool : Finset ℕ := {4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023}

def P (s : Finset ℕ) : ℕ := ∏ p ∈ core ∪ s, p

lemma separate : Disjoint core pool := by decide

lemma core_prod : ∏ p ∈ core, p = 106504618601639 := by decide

def allPrimes : Finset ℕ := insert 8707 (insert 9311 (core ∪ pool))

lemma full : ∏ p ∈ allPrimes, p = Q := by decide

lemma core_props : ∀ p ∈ core, Nat.Prime p ∧ 2^11 ≤ p ∧ p < 2^14 := by
  norm_num [core]

lemma pool_props : ∀ p ∈ pool, Nat.Prime p ∧ 4957 ≤ p ∧ p ≤ 5023 := by
  norm_num [pool]

lemma residues : N.Coprime Q ∧ B^2 ≡ N [MOD Q] := by decide

lemma target_eq : target N = 2967234238383918650716578534950589052 := by
  have h : 583381989140185478080085072599565412447305 = Nat.sqrt (2*N) :=
    Nat.eq_sqrt.mpr (by decide)
  rw [target, ← h]

def lastPrime (s : Finset ℕ) := nearer (target N / P s) 8707 9311

def A (s : Finset ℕ) : ℕ := ∏ p ∈ insert (lastPrime s) (core ∪ s), p

lemma last_cases (s : Finset ℕ) : lastPrime s = 8707 ∨ lastPrime s = 9311 := by
  unfold lastPrime nearer
  split <;> simp

lemma last_props (s : Finset ℕ) :
    (lastPrime s).Prime ∧ 2^11 ≤ lastPrime s ∧ lastPrime s < 2^14 := by
  rcases last_cases s with h | h <;> rw [h] <;> norm_num

lemma fresh {s : Finset ℕ} (hs : s ⊆ pool) :
    8707 ∉ core ∪ s ∧ 9311 ∉ core ∪ s := by
  have h : 8707 ∉ core ∪ pool ∧ 9311 ∉ core ∪ pool := by decide
  have hs' : core ∪ s ⊆ core ∪ pool := Finset.union_subset_union (fun _ h => h) hs
  exact ⟨fun h₁ => h.1 (hs' h₁), fun h₂ => h.2 (hs' h₂)⟩

lemma unused {s : Finset ℕ} (hs : s ⊆ pool) : lastPrime s ∉ core ∪ s := by
  rcases last_cases s with h | h
  · rw [h]; exact (fresh hs).1
  · rw [h]; exact (fresh hs).2

lemma A_eq {s : Finset ℕ} (hs : s ⊆ pool) : A s = P s * lastPrime s := by
  rw [A, Finset.prod_insert (unused hs), mul_comm, P]

lemma facts {s : Finset ℕ} (hs : s ⊆ pool) :
    ∀ q ∈ core ∪ s, Nat.Prime q ∧ 2^11 ≤ q ∧ q < 2^14 := by
  intro q hq
  rcases Finset.mem_union.mp hq with hc | hu
  · exact core_props _ hc
  · obtain ⟨hp, hl, hr⟩ := pool_props q (hs hu)
    exact ⟨hp, by omega, by omega⟩

lemma factors {s : Finset ℕ} (hs : s ⊆ pool) : (P s).primeFactors = core ∪ s :=
  Nat.primeFactors_prod fun p hp => (facts hs p hp).1

lemma bound {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) :
    106504618601639 * 4957^5 ≤ P s ∧ P s ≤ 106504618601639 * 5023^5 := by
  have hl := Finset.prod_le_prod (s := s) (f := fun _ => 4957) (g := fun p => p)
    (fun _ _ => Nat.zero_le _) (fun q hq => (pool_props q (hs hq)).2.1)
  have hr := Finset.prod_le_prod (s := s) (f := fun p => p) (g := fun _ => 5023)
    (fun _ _ => Nat.zero_le _) (fun q hq => (pool_props q (hs hq)).2.2)
  rw [Finset.prod_const, hc] at hl hr
  rw [P, Finset.prod_union (Finset.disjoint_of_subset_right hs separate), core_prod]
  exact ⟨Nat.mul_le_mul_left _ hl, Nat.mul_le_mul_left _ hr⟩

lemma bracket {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) :
    0 < P s ∧ 8707 ≤ target N / P s ∧ target N / P s ≤ 9311 := by
  obtain ⟨hl, hr⟩ := bound hs hc
  have hp : 0 < P s := lt_of_lt_of_le (by decide) hl
  rw [target_eq]
  refine ⟨hp, (Nat.le_div_iff_mul_le hp).mpr ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul_left _ hr) (by decide)
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr
      (lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ hl)))

lemma size {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) :
    2864000000000000000000000000000000000 ≤ A s ∧ A s ≤ 3071000000000000000000000000000000000 := by
  obtain ⟨hp, h₁, h₂⟩ := bracket hs hc
  have h := error_bound _ _ _ _ hp h₁ h₂
  change 2 * target N ≤ 2 * (P s * lastPrime s) + P s * 606 ∧
    2 * (P s * lastPrime s) ≤ 2 * target N + P s * 604 at h
  rw [← A_eq hs, target_eq] at h
  have hr : P s ≤ 340552703477383118058114063941177 := (bound hs hc).2
  omega

lemma all_facts {s : Finset ℕ} (hs : s ⊆ pool) :
    ∀ q ∈ insert (lastPrime s) (core ∪ s), Nat.Prime q ∧ 2^11 ≤ q ∧ q < 2^14 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with he | h
  · rw [he]; exact last_props s
  · exact facts hs _ h

lemma factors_A {s : Finset ℕ} (hs : s ⊆ pool) :
    (A s).primeFactors = insert (lastPrime s) (core ∪ s) :=
  Nat.primeFactors_prod fun p hp => (all_facts hs p hp).1

lemma card_nine {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) : (core ∪ s).card = 9 := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hs separate),
    hc, show core.card = 4 by decide]

lemma complete {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) : Completed N (A s) := by
  obtain ⟨_, hl, hr⟩ := bracket hs hc
  refine ⟨P s, 8707, 9311, ?_, by norm_num, by norm_num, by decide,
    ?_, ?_, by decide, ⟨B, by decide⟩, hl, hr, A_eq hs⟩
  · rw [factors hs]; exact card_nine hs hc
  · rw [factors hs]; exact (fresh hs).1
  · rw [factors hs]; exact (fresh hs).2

lemma good {s : Finset ℕ} (hs : s ⊆ pool) (hc : s.card = 5) : Candidate N (A s) := by
  have hd : A s ∣ Q := by
    rw [← full]
    refine Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset ?_ ?_)
    · rcases last_cases s with h | h <;> rw [h] <;> decide
    · have hs' : core ∪ s ⊆ core ∪ pool := Finset.union_subset_union (fun _ h => h) hs
      exact hs'.trans (by decide : core ∪ pool ⊆ allPrimes)
  have hsq : Squarefree (A s) := sqfree fun p hp => (all_facts hs p hp).1
  obtain ⟨hl, hr⟩ := size hs hc
  refine ⟨hsq, ?_, ?_, ?_, residues.1.of_dvd_right hd,
    ⟨B, Nat.ModEq.of_dvd hd residues.2⟩, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b = 1 := Nat.isUnit_iff.mp (hsq b (by rw [hb]))
    rw [hb, hb'] at hl
    exact (by decide : ¬ (2864000000000000000000000000000000000 ≤ 1 * 1 : Prop)) hl
  · rw [factors_A hs, Finset.card_insert_of_notMem (unused hs), card_nine hs hc]
  · rw [factors_A hs]
    exact fun p hp => (all_facts hs p hp).2
  · exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) 2)
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) 2) (by decide)

lemma recover {s : Finset ℕ} (hs : s ⊆ pool) : (A s).primeFactors ∩ pool = s := by
  rw [factors_A hs]
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨h, hp⟩
    rcases h with he | h' | h'
    · rw [he] at hp
      have hn : lastPrime s ∉ pool := by
        rcases last_cases s with hk | hk <;> rw [hk] <;> decide
      exact False.elim (hn hp)
    · exact False.elim (Finset.disjoint_left.mp separate h' hp)
    · exact h'
  · exact fun h => ⟨Or.inr (Or.inr h), hs h⟩

lemma count : ((pool.powersetCard 5).image A).card = 792 := by
  have hinj : Set.InjOn A ↑(pool.powersetCard 5) := by
    intro s hs t ht he
    have h := congrArg (fun x : ℕ => x.primeFactors ∩ pool) he
    exact (recover (Finset.mem_powersetCard.mp hs).1).symm.trans
      (h.trans (recover (Finset.mem_powersetCard.mp ht).1))
  rw [Finset.card_image_iff.mpr hinj, Finset.card_powersetCard, show pool.card = 12 by decide]
  decide

end OMA.Mo71364

open OMA.Mo71364

theorem OMA.solution : type_of% @OMA.S_mo_71364.main := by
  refine ⟨identity, scale, error_bound, products, N, by decide +kernel, by decide +kernel,
    ⟨348449143727040986586495598010140525074217, 488356122234815846931057489331842500472077,
      by decide, by decide, by decide⟩, (pool.powersetCard 5).image A, count, ?_⟩
  intro a ha
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hs', hc⟩ := Finset.mem_powersetCard.mp hs
  exact ⟨good hs' hc, complete hs' hc⟩
