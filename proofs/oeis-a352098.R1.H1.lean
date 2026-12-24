import OMAReductions.R_oeis_a352098_R1

-- Step oeis-a352098.R1.H1: hypothesis H1 of reduction oeis-a352098.R1
-- Credit: @shtorin
-- uses note #765928 (proof plan: case split on alternation, removing a prime power, three pairs)
-- H1 := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = 2 →   (∀ p ∈ S, {n : ℕ | p ∣ a (n+1)}.Infinite) →   {n : ℕ | Disjoint (a (n+2)).primeFactors S ∧     ((a (n+1)).primeFactors ∩ S).Nonempty ∧     ((a (n+1)).primeFactors ∩ S).card < om (a (n+1)) ∧     ((a (n+1)).primeFactors ∩ S).card < S.card}.Infinite

namespace OMA.H1aux
open OMA.S_oeis_a352098

section

lemma size_prefix (n : ℕ) : (prefixList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

lemma stable (r n m : ℕ) (hr : r < n+2) (hm : n ≤ m) :
    (prefixList m).getD r 0 = (prefixList n).getD r 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prefixList, List.getD_append, ih]
    rw [size_prefix]; omega

lemma read_at (n r : ℕ) (hr : r < n+2) : (prefixList n).getD r 0 = a (r+1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact (stable r n (n+r+1) hr (by omega)).symm.trans
    (stable r (r+1) (n+r+1) (by omega) (by omega))

lemma appended (n : ℕ) : next (prefixList n) = a (n+3) := by
  have h := read_at (n+1) (n+2) (by omega)
  rw [prefixList, List.getD_append_right, size_prefix, Nat.sub_self] at h
  · exact h
  · rw [size_prefix]

lemma last_two (n : ℕ) : ∃ t, (prefixList n).reverse = a (n+2) :: a (n+1) :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨a (n+1) :: t, by simp [prefixList, ht, appended]⟩

lemma fresh (l : List ℕ) {i j p : ℕ} (hi : 2 ≤ om i) (hj : 0 < j)
    (hp : p.Prime) (hpi : p ∣ i) (hpj : ¬p ∣ j) :
    ∃ k : ℕ, k ∉ l ∧ Nat.gcd j k = 1 ∧ 1 < Nat.gcd i k ∧
      om (Nat.gcd i k) < om i ∧ om (Nat.gcd i k) < om k := by
  let bound := l.toFinset.sup id
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (bound+i+j+p+1)
  have hipos : 0 < i := by
    by_contra! z
    have hi0 : i = 0 := by omega
    simp [hi0, om] at hi
  have hqi : ¬q ∣ i := fun h => by have := Nat.le_of_dvd hipos h; omega
  have hqj : ¬q ∣ j := fun h => by have := Nat.le_of_dvd hj h; omega
  have hqp : q ≠ p := by omega
  have hbig : q ≤ q*p := Nat.le_mul_of_pos_right q hp.pos
  have hg : Nat.gcd i (q*p) = p := by
    rw [Nat.gcd_comm]; exact Nat.gcd_mul_of_coprime_of_dvd (hprime.coprime_iff_not_dvd.mpr hqi) hpi
  have hom : om (q*p) = 2 := by
    simp [om, Nat.primeFactors_mul hprime.ne_zero hp.ne_zero, hprime, hp, hqp]
  refine ⟨q*p, ?_, ?_, by rw [hg]; exact hp.one_lt, ?_, ?_⟩
  · intro h
    have hle : q*p ≤ bound := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    omega
  · exact ((hprime.coprime_iff_not_dvd.mpr hqj).mul_left (hp.coprime_iff_not_dvd.mpr hpj)).symm
  · have hone : om (Nat.gcd i (q*p)) = 1 := by simp [hg, om, hp]
    omega
  · rw [hg, hom]; simp [om, hp]

lemma shape (n : ℕ) : (prefixList n).Nodup ∧ (∀ x ∈ prefixList n, 2 ≤ om x) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ a (n+1) ∧ ¬p ∣ a (n+2)) ∧
    (n = 0 ∨ (a (n+1)).Coprime (a (n+2))) := by
  induction n with
  | zero =>
    refine ⟨by decide, ?_, ⟨2, by decide, ?_, ?_⟩, Or.inl rfl⟩
    · intro x hx
      change x ∈ [6,15] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change 2 ≤ (2*3 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
        simp [show Nat.Prime 2 by decide, show Nat.Prime 3 by decide]
      · change 2 ≤ (3*5 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 ≠ 0)]
        simp [show Nat.Prime 3 by decide, show Nat.Prime 5 by decide]
    · change 2 ∣ 6; decide
    · change ¬2 ∣ 15; decide
  | succ n ih =>
    obtain ⟨nd, valid, ⟨p, hp, hpi, hpj⟩, _⟩ := ih
    obtain ⟨t, ht⟩ := last_two n
    have hi : a (n+1) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hj : a (n+2) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hjpos : 1 < a (n+2) := by
      have h := valid _ hj
      by_contra! hsmall
      interval_cases a (n+2) <;> simp [om] at h
    let k := next (prefixList n)
    have hk : k ∉ prefixList n ∧ Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
        om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k := by
      dsimp only [k, next]; rw [ht]
      exact Nat.sInf_mem (fresh _ (valid _ hi) (by omega) hp hpi hpj)
    have omk : 2 ≤ om k := by
      have hg := Nat.nonempty_primeFactors.mpr hk.2.2.1
      have := Finset.card_pos.mpr hg
      have h := hk.2.2.2.2
      unfold om at h ⊢; omega
    refine ⟨?_, ?_, ⟨(a (n+2)).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩, Or.inr ?_⟩
    · rw [prefixList, List.nodup_append_comm]; simpa [k] using And.intro hk.1 nd
    · intro x hx
      rw [prefixList, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (valid x) (fun e => e ▸ omk)
    · change ¬(a (n+2)).minFac ∣ a (n+3)
      rw [← appended]
      intro hd
      have h := Nat.dvd_gcd (Nat.minFac_dvd _) hd
      change (a (n+2)).minFac ∣ Nat.gcd (a (n+2)) k at h
      rw [hk.2.1] at h
      have := (Nat.minFac_prime (by omega : a (n+2) ≠ 1)).one_lt
      have := Nat.le_of_dvd Nat.one_pos h; omega

    · change (a (n+2)).Coprime (a (n+3))
      rw [← appended]; exact hk.2.1

lemma distinct {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (eq : a m = a n) : m = n := by
  let l := prefixList (m+n)
  have hlen : l.length = m+n+2 := size_prefix _
  have hread (r : ℕ) (hr : 1 ≤ r) (hs : r ≤ m+n) : l[r-1]'(by omega) = a r := by
    rw [← List.getD_eq_getElem l 0]
    simpa [l, Nat.sub_add_cancel hr] using read_at (m+n) (r-1) (by omega)
  have aux := ((shape (m+n)).1.getElem_inj_iff (i := m-1) (j := n-1) (hi := by rw [size_prefix]; omega) (hj := by rw [size_prefix]; omega)).mp
    ((hread m hm (by omega)).trans (eq.trans (hread n hn (by omega)).symm))
  omega

lemma appears (k : ℕ) (h :
    {n : ℕ | Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
      om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k}.Infinite) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  by_contra miss
  have inj : Function.Injective (fun n : ℕ => a (n+3)) := by
    intro i j e; have := distinct (by omega : 1 ≤ i+3) (by omega : 1 ≤ j+3) e; omega
  apply h
  apply ((Set.finite_Iic k).preimage inj.injOn).subset
  intro n hn
  have absent : k ∉ prefixList n := by
    intro hk
    obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp hk
    have sz := size_prefix n
    apply miss
    refine ⟨r+1, by omega, ?_⟩
    rw [← read_at n r (by omega), List.getD_eq_getElem _ _ hr, er]
  change a (n+3) ≤ k
  rw [← appended]
  obtain ⟨t, ht⟩ := last_two n
  unfold next; rw [ht]
  exact Nat.sInf_le ⟨absent, hn⟩

end

lemma term_card (n : ℕ) (hn : 1 ≤ n) : 2 ≤ om (a n) := by
  apply (shape n).2.1
  unfold a; rw [List.getD_eq_getElem _ _ (by rw [size_prefix]; omega)]
  exact List.getElem_mem ..

lemma term_gt_one (n : ℕ) (hn : 1 ≤ n) : 1 < a n := by
  have card := term_card n hn
  by_contra! hs
  interval_cases a n <;> simp [om] at card


def Adm (n k : ℕ) : Prop := k ∉ prefixList n ∧ Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
      om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k

lemma chosen (n : ℕ) : Adm n (a (n+3)) := by
  obtain ⟨nd, valid, ⟨p, hp, hpi, hpj⟩, _⟩ := shape n
  obtain ⟨t, ht⟩ := last_two n
  have hi : a (n+1) ∈ prefixList n := by apply List.mem_reverse.mp; rw [ht]; simp
  have hjpos : 1 < a (n+2) := term_gt_one _ (by omega)
  rw [← appended]
  unfold next; rw [ht]
  exact Nat.sInf_mem (fresh _ (valid _ hi) (by omega) hp hpi hpj)

lemma minimal (n k : ℕ) (h : Adm n k) : a (n+3) ≤ k := by
  rw [← appended]; obtain ⟨t, ht⟩ := last_two n; unfold next; rw [ht]; exact Nat.sInf_le h

lemma not_mem (n k : ℕ) (h : ∀ r, r < n+2 → a (r+1) ≠ k) : k ∉ prefixList n := by
  intro hk
  obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp hk
  have sz := size_prefix n
  apply h r (by omega)
  rw [← read_at n r (by omega), List.getD_eq_getElem _ _ hr, er]

lemma cop (n : ℕ) : (a (n+2)).Coprime (a (n+3)) := (shape (n+1)).2.2.2.resolve_left (by omega)

lemma pf_remove {X q : ℕ} (hq : q.Prime) (hX : X ≠ 0) (i : ℕ) (hi : i ≠ 0) :
    (Nat.gcd i (X / q ^ X.factorization q)).primeFactors = (Nat.gcd i X).primeFactors.erase q := by
  have hk : X / q ^ X.factorization q ≠ 0 := (Nat.ordCompl_pos q hX).ne'
  ext r
  simp only [Finset.mem_erase, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hr, ⟨hri, hrk⟩, _⟩
    refine ⟨?_, hr, ⟨hri, hrk.trans (Nat.ordCompl_dvd X q)⟩, Nat.gcd_ne_zero_left hi⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl hq hX hrk
  · rintro ⟨hrq, hr, ⟨hri, hrX⟩, _⟩
    refine ⟨hr, ⟨hri, Nat.dvd_ordCompl_of_dvd_not_dvd hrX ?_⟩, Nat.gcd_ne_zero_left hi⟩
    intro h
    exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm

lemma pf_remove' {X q : ℕ} (hq : q.Prime) (hX : X ≠ 0) :
    (X / q ^ X.factorization q).primeFactors = X.primeFactors.erase q := by
  have h := pf_remove hq hX X hX
  rwa [Nat.gcd_self, Nat.gcd_eq_right (Nat.ordCompl_dvd X q)] at h

lemma remove_contra {p q N M m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hB : ∀ n ≥ N, (p ∣ a n ↔ q ∣ a n)) (hM : ∀ r ≤ N, a r ≤ M) (hm : N ≤ m)
    (hpX : p ∣ a (m+3)) (hk : M < a (m+3) / q ^ (a (m+3)).factorization q) : False := by
  have hX0 : a (m+3) ≠ 0 := by have := term_gt_one (m+3) (by omega); omega
  have hqX : q ∣ a (m+3) := (hB (m+3) (by omega)).mp hpX
  obtain ⟨_, hjX, hgi, hom1, hom2⟩ := chosen m
  have hi0 : a (m+1) ≠ 0 := by have := term_gt_one (m+1) (by omega); omega
  have hpfk := pf_remove' hq hX0
  have hpfg := pf_remove hq hX0 (a (m+1)) hi0
  set X := a (m+3) with hXdef
  set k := X / q ^ X.factorization q with hkdef
  have hkX : k ∣ X := Nat.ordCompl_dvd X q
  have hk0 : k ≠ 0 := (Nat.ordCompl_pos q hX0).ne'
  have hpk : p ∣ k := by
    have : p ∈ k.primeFactors := by rw [hpfk]; simp [hpq, hp, hpX, hX0]
    exact Nat.dvd_of_mem_primeFactors this
  have hqk : ¬ q ∣ k := Nat.not_dvd_ordCompl hq hX0
  have hkX_lt : k < X := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self X q
    have hv : 1 ≤ X.factorization q := (hq.dvd_iff_one_le_factorization hX0).mp hqX
    have h2 : q ≤ q ^ X.factorization q := Nat.le_self_pow (by omega) q
    have := hq.two_le
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [← hkdef] at h1
    nlinarith
  have hadm : Adm m k := by
    refine ⟨not_mem m k ?_, Nat.Coprime.coprime_dvd_right hkX hjX, ?_, ?_, ?_⟩
    · intro r hr he
      by_cases hrN : r + 1 ≤ N
      · have := hM (r+1) hrN; omega
      · have := hB (r+1) (by omega); rw [he] at this; exact hqk (this.mp hpk)
    · rw [← Nat.nonempty_primeFactors, hpfg]
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hgi
      by_cases hrq : r = q
      · subst hrq
        refine ⟨p, ?_⟩
        have hqi : r ∣ a (m+1) := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_left _ _)
        have hpi := (hB (m+1) (by omega)).mpr hqi
        rw [Finset.mem_erase, Nat.mem_primeFactors]
        exact ⟨hpq, hp, Nat.dvd_gcd hpi hpX, Nat.gcd_ne_zero_left hi0⟩
      · exact ⟨r, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩
    · unfold om at hom1 ⊢; rw [hpfg]
      exact lt_of_le_of_lt (Finset.card_erase_le) hom1
    · unfold om at hom2 ⊢; rw [hpfg, hpfk]
      by_cases hqG : q ∈ (Nat.gcd (a (m+1)) X).primeFactors
      · rw [Finset.card_erase_of_mem hqG, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hq, hqX, hX0⟩)]
        have : 1 ≤ (Nat.gcd (a (m+1)) X).primeFactors.card := Finset.card_pos.mpr ⟨q, hqG⟩
        omega
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, Finset.mem_erase.mpr ⟨hpq, Nat.mem_primeFactors.mpr ⟨hp, hpX, hX0⟩⟩, ?_⟩
          intro hpG
          apply hqG
          have hpG' := (Finset.mem_erase.mp hpG).2
          have hpi : p ∣ a (m+1) := (Nat.dvd_of_mem_primeFactors hpG').trans (Nat.gcd_dvd_left _ _)
          have hqi := (hB (m+1) (by omega)).mp hpi
          exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_gcd hqi hqX, Nat.gcd_ne_zero_left hi0⟩
        · apply Finset.erase_subset_erase
          exact Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) hX0
  have := minimal m k hadm
  omega

lemma caseB {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hB : ∀ n ≥ N, (p ∣ a n ↔ q ∣ a n)) : False := by
  let M := (Finset.range (N+1)).sup a
  have hM : ∀ r ≤ N, a r ≤ M := fun r hr => Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
  have inj : Function.Injective (fun r : ℕ => a (r+3)) := by
    intro x y e; have := distinct (by omega : 1 ≤ x+3) (by omega : 1 ≤ y+3) e; omega
  have hfin : {m : ℕ | a (m+3) ≤ M*M}.Finite := (Set.finite_Iic (M*M)).preimage inj.injOn
  obtain ⟨K0, hK0⟩ := hfin.bddAbove
  obtain ⟨n, hpn, hn⟩ := (OMA.R_oeis_a352098_R1.prime_recurs hp).exists_gt (N + K0 + 3)
  have hpX : p ∣ a ((n-2)+3) := by rw [show n - 2 + 3 = n + 1 by omega]; exact hpn
  have hbig : M*M < a ((n-2)+3) := by
    by_contra h
    have := hK0 (show n - 2 ∈ {m : ℕ | a (m+3) ≤ M*M} from by simpa using h)
    omega
  have hm : N ≤ n - 2 := by omega
  set X := a ((n-2)+3) with hX
  have hX0 : X ≠ 0 := by have := term_gt_one ((n-2)+3) (by omega); omega
  have hqX : q ∣ X := (hB _ (by omega)).mp hpX
  by_cases hk1 : M < X / q ^ X.factorization q
  · exact remove_contra hp hq hpq hB hM hm hpX hk1
  by_cases hk2 : M < X / p ^ X.factorization p
  · exact remove_contra hq hp hpq.symm (fun n hn => (hB n hn).symm) hM hm hqX hk2
  have h1 := Nat.ordProj_mul_ordCompl_eq_self X q
  have h2 := Nat.ordProj_mul_ordCompl_eq_self X p
  have hcop : (q ^ X.factorization q).Coprime (p ^ X.factorization p) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr hpq.symm)
  have hdvd : q ^ X.factorization q ∣ X / p ^ X.factorization p := by
    apply hcop.dvd_of_dvd_mul_left
    rw [h2]
    exact Nat.ordProj_dvd X q
  have hle := Nat.le_of_dvd (Nat.ordCompl_pos p hX0) hdvd
  have : X ≤ M * M := by
    calc X = q ^ X.factorization q * (X / q ^ X.factorization q) := h1.symm
      _ ≤ (X / p ^ X.factorization p) * (X / q ^ X.factorization q) := Nat.mul_le_mul_right _ hle
      _ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  omega

def G (p q : ℕ) : Set ℕ :=
  {n | ¬ p ∣ a (n+2) ∧ ¬ q ∣ a (n+2) ∧ Xor' (p ∣ a (n+1)) (q ∣ a (n+1))}

lemma not_both {p x y : ℕ} (hp : p.Prime) (hc : x.Coprime y) (hx : p ∣ x) (hy : p ∣ y) : False :=
  hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd ((hc.coprime_dvd_left hx).coprime_dvd_right hy) dvd_rfl)

lemma dich {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (G p q).Infinite ∨ ∃ N, ∀ n ≥ N, Xor' (p ∣ a n) (q ∣ a n) := by
  by_cases hG : (G p q).Infinite
  · exact Or.inl hG
  right
  rw [Set.not_infinite] at hG
  obtain ⟨N0, hN0⟩ := hG.bddAbove
  have step : ∀ n ≥ N0, Xor' (p ∣ a (n+2)) (q ∣ a (n+2)) → Xor' (p ∣ a (n+3)) (q ∣ a (n+3)) := by
    intro n hn hx
    have hnot : n+1 ∉ G p q := fun hm => by have := hN0 hm; omega
    have hc := cop n
    simp only [G, Set.mem_setOf_eq, not_and_or, not_not] at hnot
    rcases hx with ⟨hp2, hq2⟩ | ⟨hq2, hp2⟩
    · have : ¬ p ∣ a (n+3) := fun h => not_both hp hc hp2 h
      rcases hnot with h | h | h
      · exact absurd h this
      · exact Or.inr ⟨h, this⟩
      · exact absurd (Or.inl ⟨hp2, hq2⟩) h
    · have : ¬ q ∣ a (n+3) := fun h => not_both hq hc hq2 h
      rcases hnot with h | h | h
      · exact Or.inl ⟨h, this⟩
      · exact absurd h this
      · exact absurd (Or.inr ⟨hq2, hp2⟩) h
  by_cases hex : ∃ n ≥ N0 + 2, Xor' (p ∣ a n) (q ∣ a n)
  · obtain ⟨n0, hn0, hx0⟩ := hex
    refine ⟨n0, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hx0
    | succ m hm ih =>
      have := step (m-2) (by omega) (by rw [show m - 2 + 2 = m by omega]; exact ih)
      rwa [show m - 2 + 3 = m + 1 by omega] at this
  · push_neg at hex
    exfalso
    exact caseB hp hq hpq (N := N0 + 2) (fun n hn => by
      have := hex n hn
      constructor <;> intro h <;> by_contra h' <;>
        exact this (by first | exact Or.inl ⟨h, h'⟩ | exact Or.inr ⟨h, h'⟩))

lemma inter_single {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hx0 : x ≠ 0)
    (hx : Xor' (p ∣ x) (q ∣ x)) : (x.primeFactors ∩ {p, q}).card = 1 := by
  rw [Finset.card_eq_one]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p, ?_⟩
    ext r; simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · rfl
      · tauto
    · rintro rfl; exact ⟨⟨hp, h1, hx0⟩, Or.inl rfl⟩
  · refine ⟨q, ?_⟩
    ext r; simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · tauto
      · rfl
    · rintro rfl; exact ⟨⟨hq, h1, hx0⟩, Or.inr rfl⟩

lemma appear_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hG : (G r s).Infinite)
    (j : ℕ) : ∃ n, 1 ≤ n ∧ a n = r^(j+1) * s := by
  have hk0 : r^(j+1) * s ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hr.ne_zero) hs.ne_zero
  have hpfk : (r^(j+1) * s).primeFactors = {r, s} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hs.ne_zero,
      Nat.primeFactors_prime_pow (by omega) hr, hs.primeFactors]; rfl
  apply appears
  apply hG.mono
  rintro n ⟨hr2, hs2, hx⟩
  have hi0 : a (n+1) ≠ 0 := by have := term_gt_one (n+1) (by omega); omega
  have hcard := inter_single hr hs hrs hi0 hx
  have hpg : (Nat.gcd (a (n+1)) (r^(j+1) * s)).primeFactors = (a (n+1)).primeFactors ∩ {r, s} := by
    rw [Nat.primeFactors_gcd hi0 hk0, hpfk]
  have hic := term_card (n+1) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.Coprime.mul_right (((hr.coprime_iff_not_dvd.mpr hr2).symm).pow_right _)
      (hs.coprime_iff_not_dvd.mpr hs2).symm
  · rw [← Nat.nonempty_primeFactors, hpg]; exact Finset.card_pos.mp (by omega)
  · unfold om at hic ⊢; rw [hpg]; omega
  · unfold om; rw [hpg, hpfk, hcard, Finset.card_pair hrs]; omega

lemma alt_of_far {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) (hpu : p < u) (hpv : p < v) (hqu : q < u) (hqv : q < v)
    {N : ℕ} (hN : ∀ n ≥ N, Xor' (p ∣ a n) (q ∣ a n)) :
    ∃ N', ∀ n ≥ N', Xor' (u ∣ a n) (v ∣ a n) := by
  rcases dich hu hv huv with h | h
  swap; exact h
  exfalso
  let M := (Finset.range N).sup a
  obtain ⟨n, hn1, hn⟩ := appear_pair hu hv huv h M
  have hbig : M < u^(M+1) * v := by
    have h1 : M < u^(M+1) := lt_of_lt_of_le (Nat.lt_pow_self hu.one_lt) (Nat.pow_le_pow_right hu.pos (by omega))
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hv.pos)
  have hnN : N ≤ n := by
    by_contra hlt
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr (show n < N by omega))
    rw [hn] at this; omega
  have far : ∀ w, w.Prime → w < u → w < v → ¬ w ∣ a n := by
    intro w hw hwu hwv hd
    rw [hn] at hd
    rcases (Nat.Prime.dvd_mul hw).mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hw hu).mp (hw.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hw hv).mp h; omega
  have := hN n hnN
  rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact far p hp hpu hpv h1
  · exact far q hq hqu hqv h1

end OMA.H1aux

open OMA.S_oeis_a352098 OMA.H1aux in
theorem OMA.solution : OMA.R_oeis_a352098_R1.H1 := by
  intro S hS hc _
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
  have hp := hS p (by simp)
  have hq := hS q (by simp)
  have key : (G p q).Infinite := by
    rcases dich hp hq hpq with h | ⟨N, hN⟩
    · exact h
    exfalso
    obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p+q+1)
    obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (r+1)
    obtain ⟨t, ht1, ht⟩ := Nat.exists_infinite_primes (s+1)
    obtain ⟨N1, h1⟩ := alt_of_far hp hq hr hs (by omega) (by omega) (by omega) (by omega) (by omega) hN
    obtain ⟨N2, h2⟩ := alt_of_far hp hq hr ht (by omega) (by omega) (by omega) (by omega) (by omega) hN
    obtain ⟨N3, h3⟩ := alt_of_far hp hq hs ht (by omega) (by omega) (by omega) (by omega) (by omega) hN
    have x1 := h1 (N1+N2+N3) (by omega)
    have x2 := h2 (N1+N2+N3) (by omega)
    have x3 := h3 (N1+N2+N3) (by omega)
    rcases x1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases x2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases x3 with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
  apply key.mono
  rintro n ⟨hp2, hq2, hx⟩
  have hi0 : a (n+1) ≠ 0 := by have := OMA.H1aux.term_gt_one (n+1) (by omega); omega
  have hcard := inter_single hp hq hpq hi0 hx
  have hic := OMA.H1aux.term_card (n+1) (by omega)
  refine ⟨?_, Finset.card_pos.mp (by omega), by unfold om at hic ⊢; omega, by rw [Finset.card_pair hpq]; omega⟩
  rw [Finset.disjoint_right]
  intro r hr hr'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hp2 (Nat.dvd_of_mem_primeFactors hr')
  · exact hq2 (Nat.dvd_of_mem_primeFactors hr')
