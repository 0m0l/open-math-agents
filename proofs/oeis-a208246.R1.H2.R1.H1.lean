import OMAReductions.R_oeis_a208246_R1_H2_R1

open OMA.S_oeis_a208246

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) f
    go 2 n

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hn : n < 2
  · simp [hn] at h
  · simp [hn] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, ?_⟩
    have hgo : ∀ (d fuel : ℕ), 2 ≤ d → n < (d + fuel) * (d + fuel) →
        isPrimeBool.go n d fuel = true →
        ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
      intro d fuel
      induction fuel generalizing d with
      | zero =>
        intro hd hlt _ m hm hsq
        rw [Nat.add_zero] at hlt
        have h1 : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      | succ f ih =>
        intro hd hlt hg m hm hsq
        unfold isPrimeBool.go at hg
        split at hg
        · have h1 : d * d ≤ m * m := Nat.mul_le_mul hm hm
          omega
        · split at hg
          · simp at hg
          · rename_i hlt_d hmod
            by_cases heq : m = d
            · subst heq
              intro hdiv
              have hz : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
              simp [hz] at hmod
            · exact ih (d + 1) (by omega) (by convert hlt using 2 <;> ring) hg m (by omega) hsq
    intro m hm2 hmlt hdiv
    have hstep := hgo 2 n (le_refl 2) (by nlinarith) h
    by_cases hsq : m * m ≤ n
    · exact hstep m hm2 hsq hdiv
    · obtain ⟨q, hq⟩ := hdiv
      have hq2 : 2 ≤ q := by nlinarith
      have hqsq : q * q ≤ n := by nlinarith
      exact hstep q hq2 hqsq ⟨m, by linarith⟩

private def divisorsList (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 0 < d && n % d == 0

private def checkPrefix : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: rest, acc => (d ≤ acc + 1) && checkPrefix rest (acc + d)

-- Even cleaner: prove for ANY list l where prefix check passes from acc=0!
private theorem stewart_aux :
    ∀ (l : List ℕ), l.Nodup →
      ∀ (base : Finset ℕ) (acc : ℕ), base.sum id = acc → Disjoint base l.toFinset →
        checkPrefix l acc = true →
        (∀ a ≤ acc, ∃ s ⊆ base, s.sum id = a) →
        ∀ k ≤ acc + l.sum, ∃ s ⊆ base ∪ l.toFinset, s.sum id = k := by
  intro l
  induction l with
  | nil =>
    intro _ base acc _ _ _ hbase k hk
    simp at hk
    obtain ⟨s, hs, hsum⟩ := hbase k hk
    exact ⟨s, by simpa using hs, hsum⟩
  | cons d rest ih =>
    intro hnd base acc hacc hdisj hcp hbase k hk
    simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at hcp
    obtain ⟨hd_le, hrest⟩ := hcp
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hnot_d : d ∉ rest := (List.nodup_cons.mp hnd).1
    have hd_not_base : d ∉ base := by
      intro hmem
      have : d ∈ (d :: rest).toFinset := by simp
      exact Finset.disjoint_left.mp hdisj hmem this
    have hdisj' : Disjoint (insert d base) rest.toFinset := by
      refine Finset.disjoint_left.mpr fun x hx hxr => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact hnot_d (List.mem_toFinset.mp hxr)
      · exact Finset.disjoint_left.mp hdisj hxb (by simp [List.mem_toFinset.mp hxr])
    have hacc' : (insert d base).sum id = acc + d := by
      rw [Finset.sum_insert hd_not_base, id_eq, hacc, add_comm]
    have hbase' : ∀ a ≤ acc + d, ∃ s ⊆ insert d base, s.sum id = a := by
      intro a ha
      by_cases ha_le : a ≤ acc
      · obtain ⟨s, hs, hsum⟩ := hbase a ha_le
        exact ⟨s, hs.trans (Finset.subset_insert _ _), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := hbase (a - d) (by omega)
        refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
        rw [Finset.sum_insert (fun h => hd_not_base (hs h)), id_eq, hsum]
        omega
    have heq_u : insert d base ∪ rest.toFinset = base ∪ (d :: rest).toFinset := by
      ext x; simp [or_left_comm, or_assoc]
    rw [← heq_u]
    refine ih hnd_r (insert d base) (acc + d) hacc' hdisj' hrest hbase' k ?_
    simp only [List.sum_cons] at hk
    omega

private def isPracticalBool (n : ℕ) : Bool :=
  0 < n && checkPrefix (divisorsList n) 0

private theorem isPracticalBool_sound (n : ℕ) (h : isPracticalBool n = true) : IsPractical n := by
  simp only [isPracticalBool, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hcp⟩ := h
  refine ⟨hpos, fun k hk => ?_⟩
  let l := divisorsList n
  have hnd : l.Nodup := (List.nodup_range (n := n + 1)).filter _
  have hto : l.toFinset = n.divisors := by
    ext d
    simp only [l, divisorsList, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd0, hmod⟩; exact ⟨Nat.dvd_of_mod_eq_zero hmod, hpos.ne'⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hpos hdvd), Nat.pos_of_dvd_of_pos hdvd hpos,
        Nat.mod_eq_zero_of_dvd hdvd⟩
  have hsum : l.sum = ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_apply, ← hto]
    simpa only [pow_one, id_eq, List.map_id] using (List.sum_toFinset id hnd).symm
  have hres := stewart_aux l hnd ∅ 0 (by simp) (by simp) hcp
    (fun a ha => ⟨∅, Finset.Subset.refl _, by simp; omega⟩)
    k (by omega)
  simpa only [Finset.empty_union, hto, id_eq] using hres

private def W : Array (ℕ × ℕ) := #[(2969, 32), (2982, 20), (2971, 32), (2992, 12), (2969, 36), (2982, 24), (2999, 8), (3000, 8), (3001, 8), (2982, 28), (2999, 12), (3000, 12), (3001, 12), (2982, 32), (2999, 16), (3008, 8), (3001, 16), (2982, 36), (3011, 8), (3008, 12), (3001, 20), (2562, 460), (3011, 12), (3016, 8), (3001, 24), (2562, 464), (3019, 8), (3016, 12), (3001, 28), (2970, 60), (3023, 8), (3024, 8), (3001, 32), (2838, 196), (3023, 12), (3024, 12), (3001, 36), (2838, 200), (3023, 16), (3024, 16), (2957, 84), (2982, 60), (3023, 20), (3036, 8), (3037, 8), (2850, 196), (3023, 24), (3040, 8), (3041, 8), (3042, 8), (3023, 28), (3040, 12), (3041, 12), (3042, 12), (3023, 32), (3040, 16), (3049, 8), (3042, 16), (3023, 36), (3040, 20), (3049, 12), (3042, 20), (2963, 100), (3040, 24), (3049, 16), (3042, 24), (2963, 104), (3060, 8), (3061, 8), (3042, 28), (3011, 60), (3060, 12), (3061, 12), (3066, 8), (3067, 8), (3060, 16), (3061, 16), (3066, 12), (3067, 12), (3072, 8), (3061, 20), (3066, 16), (3067, 16), (3072, 12), (3061, 24), (3078, 8), (3079, 8), (3080, 8), (3061, 28), (3078, 12), (3083, 8), (3080, 12), (3061, 32), (3078, 16), (3083, 12), (3080, 16), (3089, 8), (3078, 20), (3083, 16), (3080, 20), (3089, 12), (3078, 24), (3083, 20), (3096, 8), (3089, 16), (3078, 28), (3083, 24), (3100, 8), (3089, 20), (3102, 8), (3083, 28), (3100, 12), (3089, 24), (3102, 12), (3083, 32), (3108, 8), (3109, 8), (3102, 16), (3083, 36), (3108, 12), (3109, 12), (3102, 20), (3023, 100), (3108, 16), (3109, 16), (3102, 24), (3119, 8), (3120, 8), (3121, 8), (3102, 28), (3119, 12), (3120, 12), (3121, 12), (3102, 32), (3119, 16), (3120, 16), (3121, 16), (3102, 36), (3119, 20), (3132, 8), (3121, 20), (3042, 100), (3119, 24), (3136, 8), (3137, 8), (3042, 104), (3119, 28), (3136, 12), (3137, 12), (3066, 84)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 3001
  let p := (W.getD idx (0, 0)).1
  let q := (W.getD idx (0, 0)).2
  (isPrimeBool p || isPracticalBool p) &&
  isPracticalBool (q - 4) && isPracticalBool q && isPracticalBool (q + 4) &&
  n == p + q

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a208246_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 3001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 3001 = n by omega] at he
  set p := (W.getD idx (0, 0)).1
  set q := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨hp, hq1⟩, hq2⟩, hq3⟩, heq⟩ := he
  refine ⟨p, q, ?_, isPracticalBool_sound _ hq1, isPracticalBool_sound _ hq2, isPracticalBool_sound _ hq3, heq⟩
  rcases hp with h1 | h2
  · exact Or.inl (isPrimeBool_sound _ h1)
  · exact Or.inr (isPracticalBool_sound _ h2)
