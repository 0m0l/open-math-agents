import OMAStatements.S_oeis_a257911

/-!
# Reduction oeis-a257911.R1

The target asks, for every starting pair `(a1, d1)`, that the Algorithm's `a`-sequence and
`d`-sequence be bijections onto their conjectured targets.  `BijOn` is a conjunction of
`MapsTo`, `InjOn` and `SurjOn`.  Here we prove the injectivity half for all starting pairs and
leave membership and surjectivity as hypotheses `H1`-`H3`.  Injectivity is structural: `aSeq` is
the head of the previous state list, and each step appends a value that is fresh in the list, so
no value can repeat.
-/

namespace OMA.R_oeis_a257911_R1
open OMA.S_oeis_a257911

lemma step_eq (s : List ℕ × List ℤ) :
    step s = ((sInf {v : ℕ | 1 ≤ v ∧ v ∉ (s).1 ∧ ((v : ℤ) - (s).1.getD 0 0) ∉ (s).2} : ℕ) :: s.1, (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ (s).1 ∧ ((v : ℤ) - (s).1.getD 0 0) ∉ (s).2} : ℕ) : ℤ) - s.1.getD 0 0) :: s.2) := by
  simp [step]

lemma cand_set_nonempty (s : List ℕ × List ℤ) :
    {v : ℕ | 1 ≤ v ∧ v ∉ s.1 ∧ ((v : ℤ) - s.1.getD 0 0) ∉ s.2}.Nonempty := by
  refine ⟨s.1.toFinset.sup id + s.2.toFinset.sup (fun z : ℤ => z.natAbs) +
    s.1.getD 0 0 + 2, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have hbound : ∀ x ∈ s.1, x ≤ s.1.toFinset.sup id := by
      intro y hy
      exact Finset.le_sup (f := id) (by simpa using hy)
    have := hbound _ hmem
    omega
  · intro hmem
    have hbound : ∀ y ∈ s.2, y.natAbs ≤ s.2.toFinset.sup (fun z : ℤ => z.natAbs) := by
      intro y hy
      exact Finset.le_sup (f := fun z : ℤ => z.natAbs) (by simpa using hy)
    have hd := hbound _ hmem
    have he : ((s.1.toFinset.sup id + s.2.toFinset.sup (fun z : ℤ => z.natAbs) +
        s.1.getD 0 0 + 2 : ℕ) : ℤ) - (s.1.getD 0 0 : ℤ)
        = ((s.1.toFinset.sup id + s.2.toFinset.sup (fun z : ℤ => z.natAbs) + 2 : ℕ) : ℤ) := by
      push_cast; ring
    have hna : (((s.1.toFinset.sup id + s.2.toFinset.sup (fun z : ℤ => z.natAbs) +
        s.1.getD 0 0 + 2 : ℕ) : ℤ) - (s.1.getD 0 0 : ℤ)).natAbs
        = s.1.toFinset.sup id + s.2.toFinset.sup (fun z : ℤ => z.natAbs) + 2 := by
      rw [he, Int.natAbs_natCast]
    rw [hna] at hd
    omega

lemma cand_spec (s : List ℕ × List ℤ) :
    1 ≤ (sInf {v : ℕ | 1 ≤ v ∧ v ∉ (s).1 ∧ ((v : ℤ) - (s).1.getD 0 0) ∉ (s).2} : ℕ) ∧ (sInf {v : ℕ | 1 ≤ v ∧ v ∉ (s).1 ∧ ((v : ℤ) - (s).1.getD 0 0) ∉ (s).2} : ℕ) ∉ s.1 ∧ (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ (s).1 ∧ ((v : ℤ) - (s).1.getD 0 0) ∉ (s).2} : ℕ) : ℤ) - s.1.getD 0 0) ∉ s.2 :=
  Nat.sInf_mem (cand_set_nonempty s)

lemma cand_not_mem_fst (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (sInf {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧ ((v : ℤ) - (state a1 d1 k).1.getD 0 0) ∉ (state a1 d1 k).2} : ℕ) ∉ (state a1 d1 k).1 := (cand_spec _).2.1

lemma cand_not_mem_snd (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧ ((v : ℤ) - (state a1 d1 k).1.getD 0 0) ∉ (state a1 d1 k).2} : ℕ) : ℤ) - (state a1 d1 k).1.getD 0 0) ∉ (state a1 d1 k).2 :=
  (cand_spec _).2.2

lemma fst_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).1 = (sInf {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧ ((v : ℤ) - (state a1 d1 k).1.getD 0 0) ∉ (state a1 d1 k).2} : ℕ) :: (state a1 d1 k).1 := by
  rw [show state a1 d1 (k + 1) = step (state a1 d1 k) from rfl, step_eq]

lemma snd_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).2 =
      (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧ ((v : ℤ) - (state a1 d1 k).1.getD 0 0) ∉ (state a1 d1 k).2} : ℕ) : ℤ) - (state a1 d1 k).1.getD 0 0) :: (state a1 d1 k).2 := by
  rw [show state a1 d1 (k + 1) = step (state a1 d1 k) from rfl, step_eq]

lemma length_fst (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 k).1.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fst_succ]; simp [ih]

lemma length_snd (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [snd_succ]; simp [ih]

lemma aSeq_eq (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    aSeq a1 d1 n = (state a1 d1 (n - 1)).1.getD 0 0 := by
  have hlen : (state a1 d1 n).1.length = n + 1 := length_fst a1 d1 n
  have hi : n - 1 < (state a1 d1 n).1.length := by rw [hlen]; omega
  rw [show aSeq a1 d1 n = (state a1 d1 n).1.reverse.getD (n - 1) 0 from rfl,
      List.getD_reverse (n - 1) hi]
  have hidx : (state a1 d1 n).1.length - 1 - (n - 1) = 1 := by rw [hlen]; omega
  rw [hidx]
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn']
  rw [fst_succ]
  simp

lemma dSeq_eq (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    dSeq a1 d1 n = (state a1 d1 (n - 1)).2.getD 0 0 := by
  have hlen : (state a1 d1 n).2.length = n + 1 := length_snd a1 d1 n
  have hi : n - 1 < (state a1 d1 n).2.length := by rw [hlen]; omega
  rw [show dSeq a1 d1 n = (state a1 d1 n).2.reverse.getD (n - 1) 0 from rfl,
      List.getD_reverse (n - 1) hi]
  have hidx : (state a1 d1 n).2.length - 1 - (n - 1) = 1 := by rw [hlen]; omega
  rw [hidx]
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn']
  rw [snd_succ]
  simp

lemma mem_state_fst (a1 : ℕ) (d1 : ℤ) (k m : ℕ) (hm : 1 ≤ m) (hle : m ≤ k + 1) :
    aSeq a1 d1 m ∈ (state a1 d1 k).1 := by
  induction k generalizing m with
  | zero =>
      have hm1 : m = 1 := by omega
      subst hm1
      rw [aSeq_eq a1 d1 1 le_rfl]
      simp [state]
  | succ k ih =>
      rw [fst_succ]
      by_cases hk : m ≤ k + 1
      · exact List.mem_cons_of_mem _ (ih m hm hk)
      · have hm2 : m = k + 2 := by omega
        subst hm2
        rw [aSeq_eq a1 d1 (k + 2) (by omega)]
        have h : k + 2 - 1 = k + 1 := by omega
        rw [h, fst_succ]
        simp

lemma mem_state_snd (a1 : ℕ) (d1 : ℤ) (k m : ℕ) (hm : 1 ≤ m) (hle : m ≤ k + 1) :
    dSeq a1 d1 m ∈ (state a1 d1 k).2 := by
  induction k generalizing m with
  | zero =>
      have hm1 : m = 1 := by omega
      subst hm1
      rw [dSeq_eq a1 d1 1 le_rfl]
      simp [state]
  | succ k ih =>
      rw [snd_succ]
      by_cases hk : m ≤ k + 1
      · exact List.mem_cons_of_mem _ (ih m hm hk)
      · have hm2 : m = k + 2 := by omega
        subst hm2
        rw [dSeq_eq a1 d1 (k + 2) (by omega)]
        have h : k + 2 - 1 = k + 1 := by omega
        rw [h, snd_succ]
        simp

lemma aSeq_fresh (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    aSeq a1 d1 n ∉ (state a1 d1 (n - 2)).1 := by
  rw [aSeq_eq a1 d1 n (by omega)]
  have h : n - 1 = (n - 2) + 1 := by omega
  rw [h, fst_succ]
  simpa using cand_not_mem_fst a1 d1 (n - 2)

lemma dSeq_fresh (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    dSeq a1 d1 n ∉ (state a1 d1 (n - 2)).2 := by
  rw [dSeq_eq a1 d1 n (by omega)]
  have h : n - 1 = (n - 2) + 1 := by omega
  rw [h, snd_succ]
  simpa using cand_not_mem_snd a1 d1 (n - 2)

lemma inj_a (a1 : ℕ) (d1 : ℤ) :
    Set.InjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  simp only [Set.mem_ofPred_eq] at hm hn
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exfalso
    have hn2 : 2 ≤ n := by omega
    have hmem : aSeq a1 d1 m ∈ (state a1 d1 (n - 2)).1 :=
      mem_state_fst a1 d1 (n - 2) m (by omega) (by omega)
    exact aSeq_fresh a1 d1 n hn2 (hmn ▸ hmem)
  · exact heq
  · exfalso
    have hm2 : 2 ≤ m := by omega
    have hmem : aSeq a1 d1 n ∈ (state a1 d1 (m - 2)).1 :=
      mem_state_fst a1 d1 (m - 2) n (by omega) (by omega)
    exact aSeq_fresh a1 d1 m hm2 (hmn.symm ▸ hmem)

lemma inj_d (a1 : ℕ) (d1 : ℤ) :
    Set.InjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  simp only [Set.mem_ofPred_eq] at hm hn
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exfalso
    have hn2 : 2 ≤ n := by omega
    have hmem : dSeq a1 d1 m ∈ (state a1 d1 (n - 2)).2 :=
      mem_state_snd a1 d1 (n - 2) m (by omega) (by omega)
    exact dSeq_fresh a1 d1 n hn2 (hmn ▸ hmem)
  · exact heq
  · exfalso
    have hm2 : 2 ≤ m := by omega
    have hmem : dSeq a1 d1 n ∈ (state a1 d1 (m - 2)).2 :=
      mem_state_snd a1 d1 (m - 2) n (by omega) (by omega)
    exact dSeq_fresh a1 d1 m hm2 (hmn.symm ▸ hmem)

/-- Membership and surjectivity halves for the specific sequence `a(1)=2, d(1)=2`. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Membership and surjectivity halves for the `a`-sequence for all starting pairs. -/
def H2 : Prop :=
  ∀ (a1 : ℕ) (d1 : ℤ),
    (a1 = 0 → Set.MapsTo (aSeq a1 d1) {n : ℕ | 1 ≤ n} Set.univ ∧
              Set.SurjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} Set.univ) ∧
    (0 < a1 → Set.MapsTo (aSeq a1 d1) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
              Set.SurjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})

/-- Membership and surjectivity halves for the `d`-sequence for all starting pairs. -/
def H3 : Prop :=
  ∀ (a1 : ℕ) (d1 : ℤ),
    (d1 = 0 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ) ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ)) ∧
    (0 < d1 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0} ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0})

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257911.main := by
  intro h1 h2 h3
  refine ⟨⟨h1.1, inj_a 2 2, h1.2⟩, ?_⟩
  intro a1 d1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha1
    exact ⟨((h2 a1 d1).1 ha1).1, inj_a a1 d1, ((h2 a1 d1).1 ha1).2⟩
  · intro ha1
    exact ⟨((h2 a1 d1).2 ha1).1, inj_a a1 d1, ((h2 a1 d1).2 ha1).2⟩
  · intro hd1
    exact ⟨((h3 a1 d1).1 hd1).1, inj_d a1 d1, ((h3 a1 d1).1 hd1).2⟩
  · intro hd1
    exact ⟨((h3 a1 d1).2 hd1).1, inj_d a1 d1, ((h3 a1 d1).2 hd1).2⟩

end OMA.R_oeis_a257911_R1
