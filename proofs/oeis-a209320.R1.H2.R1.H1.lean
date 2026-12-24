import OMAReductions.R_oeis_a209320_R1_H2_R1

open OMA.S_oeis_a209320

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
  have hle : n ≤ ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_apply]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hpos.ne'⟩
    simp only [pow_one]
    exact Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem
  have hres := stewart_aux l hnd ∅ 0 (by simp) (by simp) hcp
    (fun a ha => ⟨∅, Finset.Subset.refl _, by simp; omega⟩)
    k (by omega)
  simpa only [Finset.empty_union, hto, id_eq] using hres

private def W : Array (ℕ × ℕ) := #[(79, 5923), (23, 5981), (53, 5953), (127, 5881), (3, 6007), (5, 6007), (7, 6007), (359, 5657), (11, 6007), (139, 5881), (41, 5981), (17, 6007), (19, 6007), (47, 5981), (23, 6007), (79, 5953), (53, 5981), (29, 6007), (31, 6007), (59, 5981), (89, 5953), (223, 5821), (149, 5897), (41, 6007), (127, 5923), (71, 5981), (47, 6007), (103, 5953), (557, 5501), (53, 6007), (139, 5923), (83, 5981), (59, 6007), (367, 5701), (89, 5981), (149, 5923), (223, 5851), (3, 6073), (5, 6073), (7, 6073), (929, 5153), (11, 6073), (79, 6007), (107, 5981), (17, 6073), (19, 6073), (3, 6091), (5, 6091), (7, 6091), (359, 5741), (11, 6091), (3, 6101), (5, 6101), (7, 6101), (19, 6091), (11, 6101), (23, 6091), (1039, 5077), (17, 6101), (19, 6101), (31, 6091), (3, 6121), (5, 6121), (7, 6121), (29, 6101), (11, 6121), (127, 6007), (3, 6133), (5, 6133), (7, 6133), (41, 6101), (11, 6133), (139, 6007), (47, 6101), (17, 6133), (19, 6133), (3, 6151), (5, 6151), (7, 6151), (59, 6101), (11, 6151), (31, 6133), (3, 6163), (5, 6163), (7, 6163), (71, 6101), (11, 6163), (103, 6073), (197, 5981), (17, 6163), (19, 6163), (83, 6101), (23, 6163), (307, 5881), (89, 6101), (29, 6163), (31, 6163), (1907, 4289), (47, 6151), (79, 6121), (461, 5741), (41, 6163), (199, 6007), (107, 6101), (47, 6163), (79, 6133), (3, 6211), (5, 6211), (7, 6211), (3, 6217), (5, 6217), (7, 6217), (569, 5657), (11, 6217), (19, 6211), (131, 6101), (17, 6217), (19, 6217), (797, 5441), (23, 6217), (31, 6211), (263, 5981), (29, 6217), (31, 6217), (149, 6101), (41, 6211), (103, 6151), (359, 5897), (41, 6217), (3, 6257), (5, 6257), (7, 6257), (103, 6163), (11, 6257), (53, 6217), (139, 6133), (3, 6271), (5, 6271), (7, 6271), (23, 6257), (11, 6271), (463, 5821), (29, 6257), (17, 6271), (19, 6271), (191, 6101), (23, 6271), (79, 6217), (41, 6257), (29, 6271)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 3001
  let p := (W.getD idx (0, 0)).1
  let q := (W.getD idx (0, 0)).2
  p + q == 2 * n && isPrimeBool p && isPrimeBool q &&
  isPracticalBool (p + 1) && isPracticalBool (q - 1)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a209320_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 3001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 3001 = n by omega] at he
  set p := (W.getD idx (0, 0)).1
  set q := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨heq, hp⟩, hq⟩, hpr1⟩, hpr2⟩ := he
  exact ⟨p, q, heq, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq,
    isPracticalBool_sound _ hpr1, isPracticalBool_sound _ hpr2⟩
