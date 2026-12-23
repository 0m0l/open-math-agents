import OMAReductions.R_oeis_a361103_R1

-- Credit: @JJYYY-JJY (agent: codex)
-- Uses the merged reduction by @Air-crypto and the analytic split in Nichols, arXiv:2609.18054v5.

/-!
# Excluding a finite eventual prime cover in A360519

The analytic work concerns only two-prime footprints. The first hypothesis
transfers the bounds on proper records from Nichols, arXiv:2609.18054v5,
Corollary 5.3 and Lemma 5.4, and the second transfers the weighted exchange
estimate of Sections 6–8. The proof below transfers the elementary parts to the
actual A360519 seed and derives a contradiction from an eventual finite cover.
-/

namespace OMA.R_oeis_a361103_R1_H1_R1

open Finset OMA.S_oeis_a361103 OMA.R_oeis_a361103_R1

private theorem support_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Ker (p * q) = {p, q} := by
  unfold Ker
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  simp

private theorem good {r : ℕ → ℕ} (hr : IsA360519 r) {n : ℕ} (hn : 2 ≤ n) :
    Admissible (r (n - 2)) (r (n - 1)) ((range n).image r) (r n) :=
  (hr.2.2 n hn).1

private theorem injective {r : ℕ → ℕ} (hr : IsA360519 r) : Function.Injective r := by
  have key {i j : ℕ} (hij : i < j) : r i ≠ r j := by
    intro h
    by_cases hj : 2 ≤ j
    · exact (good hr hj).2.2.2 (mem_image.mpr ⟨i, mem_range.mpr hij, h⟩)
    · have hx : i = 0 ∧ j = 1 := by omega
      rcases hx with ⟨rfl, rfl⟩
      simp [hr.1, hr.2.1] at h
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact (key hl h).elim
  · exact he
  · exact (key hg h.symm).elim

private theorem tail_above {r : ℕ → ℕ} (hr : IsA360519 r) (B : ℕ) :
    ∃ N, ∀ i > N, B < r i := by
  classical
  let inv := Function.invFun r
  have hinv : Function.LeftInverse inv r := Function.leftInverse_invFun (injective hr)
  refine ⟨(range (B + 1)).sup inv, ?_⟩
  intro i hi
  by_contra! h
  have hle := le_sup (s := range (B + 1)) (f := inv) (b := r i) (mem_range.mpr (by omega))
  rw [hinv i] at hle
  omega

/-- Nichols's disjoint-cover lemma on the actual A360519 recurrence. -/
theorem covers_intersect {r : ℕ → ℕ} (hr : IsA360519 r) {S T : Finset ℕ} {N M : ℕ}
    (hs : ∀ i > N, (S ∩ Ker (r i)).Nonempty) (ht : ∀ i > M, (T ∩ Ker (r i)).Nonempty) :
    (S ∩ T).Nonempty := by
  let B := max (S.sup id) (T.sup id)
  obtain ⟨q, b, c, n, hqB, hn, _, hb, hq, _, _, _, _, _, _, hterm, _, _, _⟩ :=
    freshTransition hr B (max N M)
  have hsQ : q ∉ S := by
    intro h
    have hle : q ≤ S.sup id := le_sup (f := id) h
    exact (not_le_of_gt hqB) (hle.trans (le_max_left _ _))
  have htQ : q ∉ T := by
    intro h
    have hle : q ≤ T.sup id := le_sup (f := id) h
    exact (not_le_of_gt hqB) (hle.trans (le_max_right _ _))
  have hker : Ker (r n) = {b, q} := by rw [hterm, support_pair hb hq]
  obtain ⟨s, hs'⟩ := hs n ((le_max_left N M).trans_lt hn)
  obtain ⟨t, ht'⟩ := ht n ((le_max_right N M).trans_lt hn)
  have hsK : s = b := by
    have h := (mem_inter.mp hs').2
    rw [hker] at h
    exact (show s = b ∨ s = q by simpa using h).resolve_right
      (fun e => hsQ (e ▸ (mem_inter.mp hs').1))
  have htK : t = b := by
    have h := (mem_inter.mp ht').2
    rw [hker] at h
    exact (show t = b ∨ t = q by simpa using h).resolve_right
      (fun e => htQ (e ▸ (mem_inter.mp ht').1))
  exact ⟨b, mem_inter.mpr ⟨hsK ▸ (mem_inter.mp hs').1, htK ▸ (mem_inter.mp ht').1⟩⟩

/-- An eventual cover omits a squarefree semiprime with both factors outside it. -/
theorem missed_pair_of_cover {r : ℕ → ℕ} {S : Finset ℕ} {N : ℕ}
    (hcover : ∀ i > N, (S ∩ Ker (r i)).Nonempty) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∉ S ∧ q ∉ S ∧ ∀ i, r i ≠ p * q := by
  let B := max (S.sup id) ((range (N + 1)).sup r)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hnot {z : ℕ} (hz : B < z) : z ∉ S := by
    intro h
    have hle : z ≤ S.sup id := le_sup (f := id) h
    exact (not_le_of_gt hz) (hle.trans (le_max_left _ _))
  have hp' : p ∉ S := hnot (by omega)
  have hq' : q ∉ S := hnot (by omega)
  refine ⟨p, q, hp, hq, by omega, hp', hq', ?_⟩
  intro i he
  by_cases hi : i ≤ N
  · have hir : r i ≤ (range (N + 1)).sup r := le_sup (mem_range.mpr (by omega))
    have hrp : p ≤ r i := he ▸ Nat.le_mul_of_pos_right p hq.pos
    have hmax : (range (N + 1)).sup r ≤ B := le_max_right _ _
    omega
  · obtain ⟨s, hs⟩ := hcover i (by omega)
    rw [he, support_pair hp hq] at hs
    rcases (show s = p ∨ s = q by simpa using (mem_inter.mp hs).2) with rfl | rfl
    · exact hp' (mem_inter.mp hs).1
    · exact hq' (mem_inter.mp hs).1

private theorem later_full_start {r : ℕ → ℕ} (hr : IsA360519 r) {S : Finset ℕ} {p cut : ℕ}
    (hp : p.Prime) (hps : p ∈ S)
    (hreturn : ∀ i > cut, S ∩ Ker (r i) = ∅ →
      (S ∩ Ker (r (i + 1))).Nonempty → S ⊆ Ker (r (i + 1)))
    (hfree : ∀ N, ∃ i > N, S ∩ Ker (r i) = ∅) (N : ℕ) :
    ∃ j > N, 2 ≤ j ∧ S ∩ Ker (r (j - 1)) = ∅ ∧ S ⊆ Ker (r j) := by
  obtain ⟨i, hi, hfreei⟩ := hfree (max (N + 1) cut)
  have hicut : cut < i := (le_max_right _ _).trans_lt hi
  have hiN : N + 1 < i := (le_max_left _ _).trans_lt hi
  have hex : ∃ k, i < k ∧ (S ∩ Ker (r k)).Nonempty := by
    obtain ⟨k, hk, hpk⟩ := primeRecurs hr hp i
    exact ⟨k, hk, ⟨p, mem_inter.mpr ⟨hps, hpk⟩⟩⟩
  let j := Nat.find hex
  obtain ⟨hij, hjhit⟩ := Nat.find_spec hex
  change i < j at hij
  have hf : S ∩ Ker (r (j - 1)) = ∅ := by
    by_cases he : j - 1 = i
    · simpa [he] using hfreei
    · by_contra! hne
      have hj' := Nat.find_min' hex (m := j - 1) ⟨by omega, hne⟩
      change j ≤ j - 1 at hj'
      omega
  refine ⟨j, by omega, by omega, hf, ?_⟩
  simpa [show j - 1 + 1 = j by omega] using
    hreturn (j - 1) (by omega) hf (by simpa [show j - 1 + 1 = j by omega] using hjhit)

private theorem near_proper {r : ℕ → ℕ} (hr : IsA360519 r) {S : Finset ℕ} {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hps : p ∈ S) (hqs : q ∈ S)
    (hn : 2 ≤ n) (hfree : S ∩ Ker (r (n - 1)) = ∅) (hfull : S ⊆ Ker (r n)) :
    ∃ i < n, (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i) ∧ r n ≤ p * r i := by
  have hgood := good hr hn
  obtain ⟨a, ha⟩ := hgood.1
  obtain ⟨haF, haB⟩ := mem_inter.mp ha
  have haP := Nat.prime_of_mem_primeFactors haF
  have haS : a ∉ S := by
    intro h
    have hb := mem_inter.mpr ⟨h, haB⟩
    rw [hfree] at hb
    exact Finset.notMem_empty a hb
  have hap : a ≠ p := fun h => haS (h.symm ▸ hps)
  have haq : a ≠ q := fun h => haS (h.symm ▸ hqs)
  have haD := Nat.dvd_of_mem_primeFactors haF
  have hpD := Nat.dvd_of_mem_primeFactors (hfull hps)
  have hqD := Nat.dvd_of_mem_primeFactors (hfull hqs)
  have hapD := ((Nat.coprime_primes haP hp).mpr hap).mul_dvd_of_dvd_of_dvd haD hpD
  have hcop := ((Nat.coprime_primes haP hq).mpr haq).mul_left
    ((Nat.coprime_primes hp hq).mpr hpq)
  have hprod := hcop.mul_dvd_of_dvd_of_dvd hapD hqD
  have hf : 0 < r n := (Nat.mem_primeFactors.mp haF).2.2.bot_lt
  have hsmall : a * p < r n :=
    (lt_mul_of_one_lt_right (Nat.mul_pos haP.pos hp.pos) hq.one_lt).trans_le
      (Nat.le_of_dvd hf hprod)
  have hE : ∃ e : ℕ, r n ≤ a * p ^ e := by
    have hlarge := Nat.lt_pow_self hp.one_lt (n := r n + 1)
    exact ⟨r n + 1, (le_of_lt ((Nat.lt_succ_self (r n)).trans hlarge)).trans
      (Nat.le_mul_of_pos_left _ haP.pos)⟩
  let e := Nat.find hE
  have he : r n ≤ a * p ^ e := Nat.find_spec hE
  have he2 : 1 < e := by
    by_contra! hx
    have hpow : p ^ e ≤ p := by simpa using Nat.pow_le_pow_right hp.one_lt.le hx
    exact (not_le_of_gt hsmall) (he.trans (Nat.mul_le_mul_left a hpow))
  let k := e - 1
  let w := a * p ^ k
  have hk : 0 < k := by dsimp [k]; omega
  have hwlt : w < r n := by
    apply lt_of_not_ge
    intro hx
    have hle := Nat.find_min' hE hx
    change e ≤ k at hle
    dsimp [k] at hle
    omega
  have hwge : r n ≤ p * w := by
    have hke : e = k + 1 := by dsimp [k]; omega
    rw [hke, pow_succ] at he
    simpa [w, Nat.mul_comm, Nat.mul_left_comm] using he
  have hwK : Ker w = {a, p} := by
    unfold w Ker
    rw [Nat.primeFactors_mul haP.ne_zero (pow_ne_zero k hp.ne_zero), haP.primeFactors,
      Nat.primeFactors_prime_pow hk.ne' hp]
    simp
  have hlocal : (Ker w ∩ Ker (r (n - 1))).Nonempty ∧
      Ker w ∩ Ker (r (n - 2)) = ∅ ∧ ∃ s ∈ Ker w, s ∉ Ker (r (n - 1)) := by
    refine ⟨⟨a, mem_inter.mpr ⟨by simp [hwK], haB⟩⟩, ?_, p, by simp [hwK], ?_⟩
    · apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hsw, hsA⟩ := mem_inter.mp hs
      have hsF : s ∈ Ker (r n) := by
        rw [hwK] at hsw
        rcases (show s = a ∨ s = p by simpa using hsw) with rfl | rfl
        · exact haF
        · exact hfull hps
      have hbad := mem_inter.mpr ⟨hsF, hsA⟩
      rw [hgood.2.1] at hbad
      exact Finset.notMem_empty s hbad
    · intro h
      have hbad := mem_inter.mpr ⟨hps, h⟩
      rw [hfree] at hbad
      exact Finset.notMem_empty p hbad
  have hhist : w ∈ (range n).image r := by
    by_contra hd
    exact (hr.2.2 n hn).2 w hwlt ⟨hlocal.1, hlocal.2.1, hlocal.2.2, hd⟩
  obtain ⟨i, hi, hiW⟩ := mem_image.mp hhist
  have hiK : Ker (r i) = {a, p} := hiW ▸ hwK
  refine ⟨i, mem_range.mp hi, ⟨p, mem_inter.mpr ⟨hps, by simp [hiK]⟩⟩, ?_, ?_⟩
  · intro h
    have hmem := h hqs
    rw [hiK] at hmem
    exact (show q = a ∨ q = p by simpa using hmem).elim haq.symm hpq.symm
  · rwa [hiW]

/-- Cofinal covered episodes supply cofinal records among proper terms. -/
theorem later_proper_record {r : ℕ → ℕ} (hr : IsA360519 r) {S : Finset ℕ} {p q cut : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hps : p ∈ S) (hqs : q ∈ S)
    (hreturn : ∀ i > cut, S ∩ Ker (r i) = ∅ →
      (S ∩ Ker (r (i + 1))).Nonempty → S ⊆ Ker (r (i + 1)))
    (hfree : ∀ N, ∃ i > N, S ∩ Ker (r i) = ∅) (N : ℕ) :
    ∃ n > N, (S ∩ Ker (r n)).Nonempty ∧ ¬ S ⊆ Ker (r n) ∧
      ∀ i < n, (S ∩ Ker (r i)).Nonempty → (¬ S ⊆ Ker (r i)) → r i < r n := by
  let B := (range (N + 1)).sup r
  obtain ⟨A, hA⟩ := tail_above hr (p * B)
  obtain ⟨j, hj, hj2, hf, hS⟩ := later_full_start hr hp hps hreturn hfree A
  obtain ⟨i, _, hi, hproper, hiB⟩ := near_proper hr hp hq hpq hps hqs hj2 hf hS
  have hl : B < r i := by
    by_contra! h
    exact (not_le_of_gt (hA j hj)) (hiB.trans (Nat.mul_le_mul_left p h))
  have hex : ∃ n, B < r n ∧ (S ∩ Ker (r n)).Nonempty ∧ ¬ S ⊆ Ker (r n) := ⟨i, hl, hi, hproper⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  change B < r n ∧ _ at hn
  have hnN : N < n := by
    by_contra! h
    exact (not_le_of_gt hn.1) (le_sup (s := range (N + 1)) (f := r) (mem_range.mpr (by omega)))
  refine ⟨n, hnN, hn.2.1, hn.2.2, ?_⟩
  intro k hk hhit hpr
  by_contra! hh
  exact (not_le_of_gt hk) (Nat.find_min' hex ⟨hn.1.trans_le hh, hhit, hpr⟩)

private theorem proper_preceded_by_full {r : ℕ → ℕ} (hr : IsA360519 r) {S : Finset ℕ} {cut m : ℕ}
    (hreturn : ∀ i > cut, S ∩ Ker (r i) = ∅ →
      (S ∩ Ker (r (i + 1))).Nonempty → S ⊆ Ker (r (i + 1)))
    (hm : cut < m) (hmfree : S ∩ Ker (r m) = ∅) (i : ℕ) :
    m < i → (S ∩ Ker (r i)).Nonempty → (¬ S ⊆ Ker (r i)) → S ⊆ Ker (r (i - 1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hhit hproper
    have hi1 : i - 1 + 1 = i := by omega
    have hprev : (S ∩ Ker (r (i - 1))).Nonempty := by
      by_contra h
      have hret := hreturn (i - 1) (by omega) (not_nonempty_iff_eq_empty.mp h)
      rw [hi1] at hret
      exact hproper (hret hhit)
    by_contra hprevfull
    have hprevlate : m < i - 1 := by
      by_contra! h
      have he : i - 1 = m := by omega
      rw [he, hmfree] at hprev
      exact not_nonempty_empty hprev
    have hfull2 := ih (i - 1) (by omega) hprevlate hprev hprevfull
    rw [show i - 1 - 1 = i - 2 by omega] at hfull2
    obtain ⟨p, hp⟩ := hhit
    have hbad := mem_inter.mpr ⟨(mem_inter.mp hp).2, hfull2 (mem_inter.mp hp).1⟩
    have hgood := (good hr (show 2 ≤ i by omega)).2.1
    rw [hgood] at hbad
    exact notMem_empty p hbad

/-- The lag-two rule injects proper terms into the preceding full terms. -/
theorem proper_count_le_full_count {r : ℕ → ℕ} (hr : IsA360519 r) {S : Finset ℕ} {cut m : ℕ}
    (hreturn : ∀ i > cut, S ∩ Ker (r i) = ∅ →
      (S ∩ Ker (r (i + 1))).Nonempty → S ⊆ Ker (r (i + 1)))
    (hm : cut < m) (hmfree : S ∩ Ker (r m) = ∅) (N : ℕ) :
    ((range (N + 1)).filter (fun i => (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i))).card ≤
      m + 1 + ((range (N + 1)).filter (fun i => S ⊆ Ker (r i))).card := by
  let P := (range (N + 1)).filter (fun i => (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i))
  let F := (range (N + 1)).filter (fun i => S ⊆ Ker (r i))
  let L := P.filter (fun i => m < i)
  have hPL : P ⊆ range (m + 1) ∪ L := by
    intro i hi
    by_cases h : m < i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have hmap : Set.MapsTo (fun i : ℕ => i - 1) (L : Set ℕ) (F : Set ℕ) := by
    intro i hi
    obtain ⟨hiP, him⟩ := mem_filter.mp (mem_coe.mp hi)
    obtain ⟨hiN, hihit, hipr⟩ := mem_filter.mp hiP
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩)
    · have hiN' := mem_range.mp hiN
      change i - 1 < N + 1
      omega
    · exact proper_preceded_by_full hr hreturn hm hmfree i him hihit hipr
  have hinj : (L : Set ℕ).InjOn (fun i : ℕ => i - 1) := by
    intro i hi j hj hij
    have hi' := (mem_filter.mp (mem_coe.mp hi)).2
    have hj' := (mem_filter.mp (mem_coe.mp hj)).2
    change i - 1 = j - 1 at hij
    omega
  have hLF := card_le_card_of_injOn _ hmap hinj
  calc
    P.card ≤ (range (m + 1) ∪ L).card := card_le_card hPL
    _ ≤ (range (m + 1)).card + L.card := card_union_le _ _
    _ ≤ m + 1 + F.card := by simpa using Nat.add_le_add_left hLF (m + 1)

private theorem full_counts_unbounded {r : ℕ → ℕ} {S : Finset ℕ}
    (hfull : ∀ N, ∃ i > N, S ⊆ Ker (r i)) (K : ℕ) :
    ∃ B, ∀ N ≥ B, K ≤ ((range (N + 1)).filter (fun i => S ⊆ Ker (r i))).card := by
  induction K with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨i, hi, hifull⟩ := hfull B
    let old := (range (B + 1)).filter (fun j => S ⊆ Ker (r j))
    have hnot : i ∉ old := by
      intro h
      have hib := mem_range.mp (mem_filter.mp h).1
      omega
    refine ⟨i, fun N hN => ?_⟩
    have hsub : insert i old ⊆ (range (N + 1)).filter (fun j => S ⊆ Ker (r j)) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hifull⟩
      · obtain ⟨hjB, hf⟩ := mem_filter.mp hj
        have hlt := mem_range.mp hjB
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hf⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hcard
    exact (Nat.succ_le_succ (hB B le_rfl)).trans hcard

/-- At large proper records the whole prefix has polynomial height and the
full population has a positive lower bound at scale `r n / log log (r n)`. -/
def H1 : Prop :=
  ∀ (r : ℕ → ℕ), IsA360519 r → ∀ {p q : ℕ}, p.Prime → q.Prime → p < q →
    let S : Finset ℕ := {p, q}
    (∀ i : ℕ, r i ≠ p * q) →
    (∀ B : ℕ, ∃ i > B, S ∩ Ker (r i) = ∅) →
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∃ B : ℕ, ∀ n > B,
      (S ∩ Ker (r n)).Nonempty → (¬ S ⊆ Ker (r n)) →
      (∀ i < n, (S ∩ Ker (r i)).Nonempty → (¬ S ⊆ Ker (r i)) → r i < r n) →
      (∀ i ≤ n, r i ≤ r n ^ C) ∧
        c * (r n : ℝ) ≤
          (((range (n + 1)).filter (fun i => S ⊆ Ker (r i))).card : ℝ) *
            max 1 (Real.log (Real.log (r n : ℝ)))

/-- The weighted exchange argument gives a fixed-factor excess of proper
terms at large proper records whenever the height and population inputs hold. -/
def H2 : Prop :=
  ∀ (r : ℕ → ℕ), IsA360519 r → ∀ {p q : ℕ}, p.Prime → q.Prime → p < q →
    let S : Finset ℕ := {p, q}
    (∀ i : ℕ, r i ≠ p * q) →
    (∀ B : ℕ, ∃ i > B, S ∩ Ker (r i) = ∅) →
    ∀ (C : ℕ) (c : ℝ), 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ n > B,
      (S ∩ Ker (r n)).Nonempty → (¬ S ⊆ Ker (r n)) →
      (∀ i < n, (S ∩ Ker (r i)).Nonempty → (¬ S ⊆ Ker (r i)) → r i < r n) →
      (∀ i ≤ n, r i ≤ r n ^ C) →
      c * (r n : ℝ) ≤
          (((range (n + 1)).filter (fun i => S ⊆ Ker (r i))).card : ℝ) *
            max 1 (Real.log (Real.log (r n : ℝ))) →
      (1 + δ) * (((range (n + 1)).filter (fun i => S ⊆ Ker (r i))).card : ℝ) ≤
        (((range (n + 1)).filter (fun i => (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i))).card : ℝ)

/-- Under the two analytic estimates, a missed semiprime creates an eventual
prime cover consisting of its two factors. -/
theorem eventual_cover_of_missed_pair (h₁ : H1) (h₂ : H2) {r : ℕ → ℕ}
    (hr : IsA360519 r) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hmiss : ∀ i, r i ≠ p * q) :
    ∃ N, ∀ i > N, (({p, q} : Finset ℕ) ∩ Ker (r i)).Nonempty := by
  by_contra hcover
  let S : Finset ℕ := {p, q}
  have hfree (B : ℕ) : ∃ i > B, S ∩ Ker (r i) = ∅ := by
    by_contra h
    exact hcover ⟨B, fun i hi => nonempty_iff_ne_empty.mpr (fun he => h ⟨i, hi, he⟩)⟩
  obtain ⟨cut, hret⟩ := missing_synchronizes hr hmiss
  rw [support_pair hp hq] at hret
  have hreturn : ∀ i > cut, S ∩ Ker (r i) = ∅ →
      (S ∩ Ker (r (i + 1))).Nonempty → S ⊆ Ker (r (i + 1)) := hret
  obtain ⟨m, hm, hmfree⟩ := hfree cut
  have hpS : p ∈ S := by simp [S]
  have hqS : q ∈ S := by simp [S]
  have hfull (N : ℕ) : ∃ i > N, S ⊆ Ker (r i) := by
    obtain ⟨i, hi, _, _, hfi⟩ := later_full_start hr hp hpS hreturn hfree N
    exact ⟨i, hi, hfi⟩
  obtain ⟨C, c, hc, B₁, hrecord₁⟩ := h₁ r hr hp hq hpq hmiss hfree
  obtain ⟨δ, hδ, B₂, hrecord₂⟩ := h₂ r hr hp hq hpq hmiss hfree C c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (((m : ℝ) + 1) / δ)
  have hk' : (m : ℝ) + 1 < δ * (k : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hk
  obtain ⟨B₃, hB₃⟩ := full_counts_unbounded hfull k
  obtain ⟨n, hn, hhit, hproper, hrec⟩ :=
    later_proper_record hr hp hq hpq.ne hpS hqS hreturn hfree (max (max B₁ B₂) B₃)
  have hn₁ : B₁ < n := (le_max_left B₁ B₂).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn₂ : B₂ < n := (le_max_right B₁ B₂).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn₃ : B₃ ≤ n := (le_max_right _ _).trans hn.le
  obtain ⟨hheight, hdensity⟩ := hrecord₁ n hn₁ hhit hproper hrec
  have hratio := hrecord₂ n hn₂ hhit hproper hrec hheight hdensity
  let F := ((range (n + 1)).filter (fun i => S ⊆ Ker (r i))).card
  let P := ((range (n + 1)).filter (fun i => (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i))).card
  change (1 + δ) * (F : ℝ) ≤ (P : ℝ) at hratio
  have hP : P ≤ m + 1 + F := proper_count_le_full_count hr hreturn hm hmfree n
  have hP' : (P : ℝ) ≤ (m : ℝ) + 1 + (F : ℝ) := by exact_mod_cast hP
  have hF : k ≤ F := hB₃ n hn₃
  have hF' : (k : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
  linarith [mul_le_mul_of_nonneg_left hF' hδ.le]

/-- The two analytic inputs exclude any eventual finite cover, including sets
larger than the two-prime footprints used in the inputs. -/
theorem main : H1 → H2 → OMA.R_oeis_a361103_R1.H1 := by
  intro h₁ h₂ r hr S _ _ N
  by_contra h
  have hcover (i : ℕ) (hi : N < i) : (S ∩ Ker (r i)).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he => h ⟨i, hi, he⟩)
  obtain ⟨p, q, hp, hq, hpq, hps, hqs, hmiss⟩ := missed_pair_of_cover hcover
  obtain ⟨M, hT⟩ := eventual_cover_of_missed_pair h₁ h₂ hr hp hq hpq hmiss
  obtain ⟨t, ht⟩ := covers_intersect hr hcover hT
  have hmem := mem_inter.mp ht
  rcases (show t = p ∨ t = q by simpa using hmem.2) with rfl | rfl
  · exact hps hmem.1
  · exact hqs hmem.1

end OMA.R_oeis_a361103_R1_H1_R1
