import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41

theorem L1_aux1 (n : ℕ) (f : ℕ → ℕ → ℕ) :
    n.factorization.prod f =
      n.primeFactors.prod (fun q => f q (n.factorization q)) := by
  simp only [Finsupp.prod, Nat.support_factorization]

theorem L1_aux2 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (s : Finset ℕ)
    (hs : ∀ d, d ∈ s ↔ (1 ≤ d ∧ d ≤ n) ∧ d ∣ n ∧ d.Coprime (n / d)) :
    s.sum (fun d => d) = 2 * n := by
  have hp : 0 < n := hn.2
  have hdiv : n / n = 1 := Nat.div_self hp
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
  have he : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    rw [hs d]
    simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hd, hc⟩
      by_cases h : d = n
      · exact Or.inl h
      · exact Or.inr ⟨⟨hd1, by omega⟩, hd, hc⟩
    · rintro (rfl | ⟨⟨hd1, hdn⟩, hd, hc⟩)
      · exact ⟨⟨by omega, le_rfl⟩, dvd_rfl, by simp [hdiv]⟩
      · exact ⟨⟨hd1, by omega⟩, hd, hc⟩
  have hproper : (Erdos1052.properUnitaryDivisors n).sum (fun d => d) = n := hn.1
  rw [he, Finset.sum_insert hnot, hproper, two_mul]

set_option maxHeartbeats 2000000 in
theorem L1_aux3 {m : ℕ} (hm : m ≠ 0) :
    m.primeFactors.prod (fun p => p ^ m.factorization p) = m := by
  rw [← L1_aux1 m (fun p e => p ^ e)]
  first
  | exact Nat.factorization_prod_pow_eq_self hm
  | exact Nat.prod_factorization_pow_eq_self hm
  | exact?

theorem L1_aux4 {p m : ℕ} (hm : m ≠ 0) :
    p ∈ m.primeFactors ↔ p.Prime ∧ p ∣ m := by
  first
  | rw [Nat.mem_primeFactors]
    tauto
  | simp [Nat.mem_primeFactors, hm, and_comm, and_left_comm, and_assoc]

theorem L1_aux5 {s : Finset ℕ} {e : ℕ → ℕ}
    (hs : ∀ q ∈ s, q.Prime) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ s.prod (fun q => q ^ e q)) : p ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
      have h : p ∣ 1 := by simpa using hd
      exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      rcases hp.dvd_mul.mp hd with hd | hd
      · have hap : a.Prime := hs a (Finset.mem_insert_self _ _)
        have hpow : ∀ k : ℕ, p ∣ a ^ k → p ∣ a := by
          intro k
          induction k with
          | zero =>
              intro hk
              have h : p ∣ 1 := by simpa using hk
              exact (hp.ne_one (Nat.dvd_one.mp h)).elim
          | succ k ihk =>
              intro hk
              rw [pow_succ] at hk
              exact (hp.dvd_mul.mp hk).elim ihk (fun h => h)
        have he : p = 1 ∨ p = a := by
          have hpa := hpow _ hd
          first
          | exact (Nat.dvd_prime hap).mp hpa
          | exact?
        rcases he with h | h
        · exact (hp.ne_one h).elim
        · subst p
          exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hd)

theorem L1_aux6 (s : Finset ℕ) (F : ℕ → ℕ) :
    s.powerset.sum (fun t => t.prod F) = s.prod (fun p => 1 + F p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      let T := s.powerset.image (fun t => insert a t)
      have hdis : Disjoint s.powerset T := by
        apply Finset.disjoint_left.mpr
        intro t ht hT
        change t ∈ s.powerset.image (fun u => insert a u) at hT
        obtain ⟨u, _, he⟩ := Finset.mem_image.mp hT
        have hta : a ∈ t := by
          rw [← he]
          exact Finset.mem_insert_self _ _
        exact ha (Finset.mem_powerset.mp ht hta)
      have heq : (insert a s).powerset = s.powerset ∪ T := by
        ext t
        change t ∈ (insert a s).powerset ↔
          t ∈ s.powerset ∪ s.powerset.image (fun u => insert a u)
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
        constructor
        · intro ht
          by_cases hat : a ∈ t
          · refine Or.inr ⟨t.erase a, ?_, Finset.insert_erase hat⟩
            intro b hb
            have hb' := Finset.mem_erase.mp hb
            rcases Finset.mem_insert.mp (ht hb'.2) with he | hm
            · exact (hb'.1 he).elim
            · exact hm
          · refine Or.inl ?_
            intro b hb
            rcases Finset.mem_insert.mp (ht hb) with he | hm
            · subst b
              exact (hat hb).elim
            · exact hm
        · rintro (ht | ⟨u, hu, rfl⟩)
          · exact fun _ hb => Finset.mem_insert_of_mem (ht hb)
          · intro b hb
            rcases Finset.mem_insert.mp hb with he | hm
            · exact Finset.mem_insert.mpr (Or.inl he)
            · exact Finset.mem_insert_of_mem (hu hm)
      have hsum : T.sum (fun t => t.prod F) =
          s.powerset.sum (fun t => F a * t.prod F) := by
        change (s.powerset.image (fun t => insert a t)).sum (fun t => t.prod F) = _
        calc
          _ = s.powerset.sum (fun t => (insert a t).prod F) := by
            rw [Finset.sum_image]
            intro t ht u hu he
            change t ∈ s.powerset at ht
            change u ∈ s.powerset at hu
            change insert a t = insert a u at he
            have hnt : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
            have hnu : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
            ext b
            by_cases hb : b = a
            · subst b
              simp [hnt, hnu]
            · have hm : b ∈ insert a t ↔ b ∈ insert a u := by rw [he]
              simpa only [Finset.mem_insert, hb, false_or] using hm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro t ht
            have hnt : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
            rw [Finset.prod_insert hnt]
      rw [heq, Finset.sum_union hdis, hsum, ← Finset.mul_sum, ih,
        Finset.prod_insert ha, add_mul, one_mul]

set_option maxHeartbeats 2000000 in
theorem L1 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.prod (fun q => 1 + q ^ n.factorization q) = 2 * n := by
  intro n hn
  have hnpos : 0 < n := hn.2
  have hnzero : n ≠ 0 := Nat.ne_of_gt hnpos
  let F : ℕ → ℕ := fun q => q ^ n.factorization q
  let P : Finset ℕ → ℕ := fun t => t.prod F
  let D := n.divisors.filter (fun d => d.Coprime (n / d))
  have hprime {p : ℕ} (hp : p ∈ n.primeFactors) : p.Prime :=
    ((L1_aux4 hnzero).mp hp).1
  have hmemdvd (t : Finset ℕ) (ht : t ⊆ n.primeFactors)
      {p : ℕ} (hp : p ∈ t) : p ∣ P t := by
    have hps : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact ht hp
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hps
    have hpF : p ∣ F p := by
      change p ∣ p ^ n.factorization p
      cases he : n.factorization p with
      | zero => exact (hne he).elim
      | succ k =>
          rw [pow_succ]
          exact ⟨p ^ k, Nat.mul_comm _ _⟩
    refine dvd_trans hpF ?_
    change F p ∣ t.prod F
    have he : (insert p (t.erase p)).prod F = t.prod F := by
      rw [Finset.insert_erase hp]
    rw [Finset.prod_insert (by simp : p ∉ t.erase p)] at he
    rw [← he]
    exact ⟨_, rfl⟩
  have himage : n.primeFactors.powerset.image P = D := by
    ext d
    change d ∈ n.primeFactors.powerset.image P ↔
      d ∈ n.divisors.filter (fun d => d.Coprime (n / d))
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨t, ht, rfl⟩
      let u := n.primeFactors \ t
      have hu : u ⊆ n.primeFactors := by
        intro p hp
        exact (Finset.mem_sdiff.mp hp).1
      have hdis : Disjoint t u := by
        apply Finset.disjoint_left.mpr
        intro p hp hpu
        exact (Finset.mem_sdiff.mp hpu).2 hp
      have hun : t ∪ u = n.primeFactors := by
        ext p
        simp only [u, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hp | ⟨hp, _⟩)
          · exact ht hp
          · exact hp
        · intro hp
          by_cases hpt : p ∈ t
          · exact Or.inl hpt
          · exact Or.inr ⟨hp, hpt⟩
      have hmul : P t * P u = n := by
        change t.prod F * u.prod F = n
        rw [← Finset.prod_union hdis, hun]
        exact L1_aux3 hnzero
      have hd : P t ∣ n := ⟨P u, hmul.symm⟩
      have hpos : 0 < P t := by
        apply Nat.pos_of_ne_zero
        intro h
        rw [h, zero_mul] at hmul
        exact hnzero hmul.symm
      have hquot : n / P t = P u := by
        calc
          n / P t = (P t * P u) / P t := congrArg (fun x => x / P t) hmul.symm
          _ = P u := by
            first
            | exact Nat.mul_div_cancel_left _ hpos
            | rw [Nat.mul_comm (P t) (P u)]
              exact Nat.mul_div_cancel _ hpos
            | exact?
      refine ⟨⟨hd, hnzero⟩, ?_⟩
      rw [hquot]
      change Nat.gcd (P t) (P u) = 1
      by_contra hg
      have hex : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.gcd (P t) (P u) := by
        first
        | exact Nat.exists_prime_and_dvd hg
        | exact ⟨_, Nat.minFac_prime hg, Nat.minFac_dvd _⟩
        | exact?
      obtain ⟨p, hp, hpd⟩ := hex
      have hpt : p ∈ t :=
        L1_aux5 (e := n.factorization) (fun q hq => hprime (ht hq)) hp
          (dvd_trans hpd (Nat.gcd_dvd_left _ _))
      have hpu : p ∈ u :=
        L1_aux5 (e := n.factorization) (fun q hq => hprime (hu hq)) hp
          (dvd_trans hpd (Nat.gcd_dvd_right _ _))
      exact Finset.disjoint_left.mp hdis hpt hpu
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by
        intro h
        subst d
        exact hnzero (by simpa using hd)
      let b := n / d
      have hm : d * b = n := by
        change d * (n / d) = n
        rw [Nat.mul_comm, Nat.div_mul_cancel hd]
      have hb : b ≠ 0 := by
        intro h
        rw [h, mul_zero] at hm
        exact hnzero hm.symm
      have hsub : d.primeFactors ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hpp, hpd⟩ := (L1_aux4 hd0).mp hp
        exact (L1_aux4 hnzero).mpr ⟨hpp, dvd_trans hpd hd⟩
      have hfac : n.factorization = d.factorization + b.factorization := by
        calc
          n.factorization = (d * b).factorization := congrArg Nat.factorization hm.symm
          _ = _ := by
            first
            | exact Nat.factorization_mul hd0 hb
            | exact?
      refine ⟨d.primeFactors, hsub, ?_⟩
      change d.primeFactors.prod (fun q => q ^ n.factorization q) = d
      calc
        _ = d.primeFactors.prod (fun q => q ^ d.factorization q) := by
          apply Finset.prod_congr rfl
          intro p hp
          obtain ⟨hpp, hpd⟩ := (L1_aux4 hd0).mp hp
          have hnpb : ¬ p ∣ b := by
            intro hpb
            have he : Nat.gcd d b = 1 := hc
            have hpg := Nat.dvd_gcd hpd hpb
            rw [he] at hpg
            exact hpp.ne_one (Nat.dvd_one.mp hpg)
          have hz : b.factorization p = 0 := by
            by_contra h
            have hps : p ∈ b.factorization.support := Finsupp.mem_support_iff.mpr h
            rw [Nat.support_factorization] at hps
            exact hnpb ((L1_aux4 hb).mp hps).2
          have he : n.factorization p = d.factorization p := by
            rw [hfac, Finsupp.add_apply, hz, add_zero]
          rw [he]
        _ = d := L1_aux3 hd0
  have hsum : (n.primeFactors.powerset.image P).sum (fun d => d) =
      n.primeFactors.powerset.sum P := by
    rw [Finset.sum_image]
    intro t ht u hu he
    change t ∈ n.primeFactors.powerset at ht
    change u ∈ n.primeFactors.powerset at hu
    change P t = P u at he
    have ht' := Finset.mem_powerset.mp ht
    have hu' := Finset.mem_powerset.mp hu
    ext p
    constructor
    · intro hp
      have hpd : p ∣ P u := he ▸ hmemdvd t ht' hp
      exact L1_aux5 (e := n.factorization) (fun q hq => hprime (hu' hq))
        (hprime (ht' hp)) hpd
    · intro hp
      have hpd : p ∣ P t := he.symm ▸ hmemdvd u hu' hp
      exact L1_aux5 (e := n.factorization) (fun q hq => hprime (ht' hq))
        (hprime (hu' hp)) hpd
  have hD : D.sum (fun d => d) = 2 * n := by
    apply L1_aux2 n hn D
    intro d
    change d ∈ n.divisors.filter (fun d => d.Coprime (n / d)) ↔ _
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by
        intro h
        subst d
        exact hnzero (by simpa using hd)
      exact ⟨⟨by omega, Nat.le_of_dvd hnpos hd⟩, hd, hc⟩
    · rintro ⟨_, hd, hc⟩
      exact ⟨⟨hd, hnzero⟩, hc⟩
  calc
    _ = n.primeFactors.powerset.sum P := (L1_aux6 n.primeFactors F).symm
    _ = (n.primeFactors.powerset.image P).sum (fun d => d) := hsum.symm
    _ = D.sum (fun d => d) := by rw [himage]
    _ = 2 * n := hD

theorem L2 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → n.factorization p = 1 → p + 1 ∣ 2 * n := by
  intro n p hn hp hfac
  have h : 1 + p ^ n.factorization p ∣
      n.primeFactors.prod (fun q => 1 + q ^ n.factorization q) :=
    Finset.dvd_prod_of_mem _ hp
  rw [L1 n hn, hfac, pow_one, Nat.add_comm 1 p] at h
  exact h

theorem L3 : ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → q ∣ p + 1 → q < p := by
  intro p q hp hq hp2 hq2 hd
  have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hd
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
  by_contra hlt
  have heq : q = p := by omega
  have hqp : q ∣ p := by
    rw [← heq]
  have hs : q ∣ (p + 1) - p := Nat.dvd_sub hd hqp
  have hsub : (p + 1) - p = 1 := by omega
  rw [hsub] at hs
  exact hq.not_dvd_one hs

theorem L4 : ∀ (n q : ℕ), q.Prime → q ≠ 2 → q ∣ 2 * n → q ∣ n := by
  intro n q hq hq2 hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).elim
  · exact h

theorem L5 : ∀ (m : ℕ), m ≠ 0 → (∀ (q : ℕ), q.Prime → q ∣ m → q = 2) → ∃ c : ℕ, m = 2 ^ c := by
  intro m hm h
  have hsub : m.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro q hq
    exact Finset.mem_singleton.mpr
      (h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  have hprod : m.factorization.prod (fun q e => q ^ e) = m := by
    apply Nat.factorization_prod_pow_eq_self
    exact hm
  refine ⟨m.factorization 2, ?_⟩
  calc
    m = m.primeFactors.prod (fun q => q ^ m.factorization q) := by
      simpa only [Finsupp.prod, Nat.support_factorization] using hprod.symm
    _ = ({2} : Finset ℕ).prod (fun q => q ^ m.factorization q) := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hz : m.factorization q = 0 := by
        by_contra hne
        have hs : q ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
        exact hq (by simpa only [Nat.support_factorization] using hs)
      rw [hz, pow_zero]
    _ = 2 ^ m.factorization 2 := by simp

theorem L6 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ (q : ℕ), q ∈ n.primeFactors → q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hn hp hp2 hmin hfac
  apply L5 (p + 1) (Nat.succ_ne_zero p)
  intro q hq hqd
  by_contra hq2
  have hqn : q ∣ n :=
    L4 n q hq hq2 (dvd_trans hqd (L2 n p hn hp hfac))
  have hqmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  exact (not_lt_of_ge (hmin q hqmem hq2)) (L3 p q hpp hq hp2 hq2 hqd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41.H2 := by
  exact L6
