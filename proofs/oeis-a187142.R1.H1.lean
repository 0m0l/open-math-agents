import OMAReductions.R_oeis_a187142_R1

-- Step oeis-a187142.R1.H1: hypothesis H1 of reduction oeis-a187142.R1
-- Credit: @pankajarm (maha1).

open OMA.S_oeis_a187142 GenContFract

private lemma cfTerms_sq (s : ℕ) : (cfTerms (s * s)).ncard = 1 := by
  have hsqrt : Real.sqrt ((s * s : ℕ) : ℝ) = (s : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg s)]
  have hh : (GenContFract.of (Real.sqrt ((s * s : ℕ) : ℝ))).h = (s : ℝ) := by
    rw [hsqrt, of_h_eq_floor]
    exact_mod_cast Int.floor_natCast s
  have hnone : ∀ i : ℕ, IntFractPair.stream (Real.sqrt ((s * s : ℕ) : ℝ)) (i + 1) = none := by
    intro i
    rw [hsqrt]
    simpa using IntFractPair.stream_succ_of_int (K := ℝ) (s : ℤ) i
  have hset : cfTerms (s * s) = {(s : ℝ)} := by
    ext x
    unfold cfTerms
    rw [hh, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨i, p, hp, rfl⟩)
      · rfl
      · exfalso
        obtain ⟨ifp, hst, _⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hp
        rw [hnone i] at hst
        cases hst
    · rintro rfl
      exact Or.inl rfl
  rw [hset, Set.ncard_singleton]

private def cfStepVal (a0 : ℕ) (st : ℕ × ℕ) : ℕ :=
  (a0 + st.1) / st.2

private def cfNext (k a0 : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let q := (a0 + st.1) / st.2
  let m' := q * st.2 - st.1
  let d' := (k - m' * m') / st.2
  (m', d')

private def cfValidStep (k a0 : ℕ) (st : ℕ × ℕ) : Bool :=
  let q := (a0 + st.1) / st.2
  let m' := q * st.2 - st.1
  let d' := (k - m' * m') / st.2
  Nat.blt 0 st.2 && Nat.ble st.1 (q * st.2) && Nat.ble m' a0 &&
  Nat.blt (m' * m') k && Nat.blt 0 d' && (st.2 * d' == k - m' * m')

private lemma sqrt_bounds {k a0 : ℕ} (hlo : a0 * a0 < k) (hhi : k < (a0 + 1) * (a0 + 1)) :
    (a0 : ℝ) < Real.sqrt (k : ℝ) ∧ Real.sqrt (k : ℝ) < (a0 : ℝ) + 1 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    have : ((a0 * a0 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hlo
    simpa [sq] using this
  · rw [Real.sqrt_lt' (by positivity)]
    have : (k : ℝ) < (((a0 + 1) * (a0 + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at this
    linarith [sq ((a0 : ℝ) + 1)]

private lemma cfStep_eval {k a0 : ℕ} (hlo : a0 * a0 < k) (hhi : k < (a0 + 1) * (a0 + 1))
    (st : ℕ × ℕ) (hv : cfValidStep k a0 st = true) :
    let x : ℝ := (Real.sqrt (k : ℝ) + (st.1 : ℝ)) / (st.2 : ℝ)
    let st' := cfNext k a0 st
    (IntFractPair.of x).b = (cfStepVal a0 st : ℤ) ∧
    (IntFractPair.of x).fr ≠ 0 ∧
    ((IntFractPair.of x).fr)⁻¹ = (Real.sqrt (k : ℝ) + (st'.1 : ℝ)) / (st'.2 : ℝ) := by
  rcases st with ⟨m, d⟩
  unfold cfValidStep at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨hd0, hmqd⟩, hm'a0⟩, hm'k⟩, hd'0⟩, hmul⟩ := hv
  obtain ⟨hslo, hshi⟩ := sqrt_bounds hlo hhi
  set q := (a0 + m) / d
  set m' := q * d - m
  set d' := (k - m' * m') / d
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'0
  have hqlo : q * d ≤ a0 + m := Nat.div_mul_le_self (a0 + m) d
  have hqhi : a0 + m + 1 ≤ (q + 1) * d := by
    have hdm := Nat.div_add_mod (a0 + m) d
    have hmlt := Nat.mod_lt (a0 + m) hd0
    have : d * q + (a0 + m) % d = a0 + m := hdm
    nlinarith
  have hxlo : ((q : ℤ) : ℝ) ≤ (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    have hqloR : (q : ℝ) * (d : ℝ) ≤ (a0 : ℝ) + (m : ℝ) := by exact_mod_cast hqlo
    push_cast
    linarith
  have hxhi : (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) < ((q : ℤ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have hqhiR : (a0 : ℝ) + (m : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hqhi
    push_cast
    linarith
  have hfloor : ⌊(Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ)⌋ = (q : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hxlo, hxhi⟩
  have hm'R : (m' : ℝ) = (q : ℝ) * (d : ℝ) - (m : ℝ) := by
    have h1 : m' + m = q * d := Nat.sub_add_cancel hmqd
    have h2 : (m' : ℝ) + (m : ℝ) = (q : ℝ) * (d : ℝ) := by exact_mod_cast h1
    linarith
  have hfr : (IntFractPair.of ((Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ))).fr =
      (Real.sqrt (k : ℝ) - (m' : ℝ)) / (d : ℝ) := by
    simp only [IntFractPair.of, Int.fract, hfloor]
    push_cast
    field_simp
    linarith
  have hdiff_pos : 0 < Real.sqrt (k : ℝ) - (m' : ℝ) := by
    have : (m' : ℝ) < Real.sqrt (k : ℝ) := by
      apply Real.lt_sqrt_of_sq_lt
      have : ((m' * m' : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hm'k
      simpa [sq] using this
    linarith
  have hfr_ne : (IntFractPair.of ((Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ))).fr ≠ 0 := by
    rw [hfr]
    exact ne_of_gt (div_pos hdiff_pos hdR)
  refine ⟨?_, hfr_ne, ?_⟩
  · change ⌊(Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ)⌋ = (q : ℤ)
    exact hfloor
  · rw [hfr]
    change ((Real.sqrt (k : ℝ) - (m' : ℝ)) / (d : ℝ))⁻¹ =
      (Real.sqrt (k : ℝ) + (m' : ℝ)) / (d' : ℝ)
    apply inv_eq_of_mul_eq_one_right
    have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hdd' : (d : ℝ) * (d' : ℝ) = (k : ℝ) - (m' : ℝ) ^ 2 := by
      have h1 : d * d' + m' * m' = k := by omega
      have h2 : (d : ℝ) * (d' : ℝ) + (m' : ℝ) * (m' : ℝ) = (k : ℝ) := by exact_mod_cast h1
      linarith [sq (m' : ℝ)]
    have hprod : (Real.sqrt (k : ℝ) - (m' : ℝ)) * (Real.sqrt (k : ℝ) + (m' : ℝ)) =
        (d : ℝ) * (d' : ℝ) := by
      linarith [hsq]
    rw [div_mul_div_comm, hprod, div_self (mul_pos hdR hd'R).ne']

private def cfCycle (k a0 : ℕ) (start : ℕ × ℕ) : ℕ → ℕ × ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel + 1, st =>
    if cfValidStep k a0 st then
      let q := cfStepVal a0 st
      let st' := cfNext k a0 st
      if st' == start then some [q]
      else
        match cfCycle k a0 start fuel st' with
        | some qs => some (q :: qs)
        | none => none
    else none

private lemma cfCycle_spec (k a0 : ℕ) (start : ℕ × ℕ) (fuel : ℕ) (st : ℕ × ℕ) (qs : List ℕ)
    (h : cfCycle k a0 start fuel st = some qs) :
    0 < qs.length ∧
    (∀ j < qs.length, cfValidStep k a0 ((cfNext k a0)^[j] st) = true ∧
      qs[j]? = some (cfStepVal a0 ((cfNext k a0)^[j] st))) ∧
    (cfNext k a0)^[qs.length] st = start := by
  induction fuel generalizing st qs with
  | zero => simp [cfCycle] at h
  | succ fuel ih =>
    simp only [cfCycle] at h
    cases hv : cfValidStep k a0 st
    · rw [hv] at h; simp at h
    · rw [hv] at h
      simp only [↓reduceIte] at h
      by_cases hst : (cfNext k a0 st == start) = true
      · simp only [hst, ↓reduceIte, Option.some.injEq] at h
        subst h
        have heq : cfNext k a0 st = start := beq_iff_eq.mp hst
        refine ⟨by simp, fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp [hv]
        · simpa using heq
      · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : cfCycle k a0 start fuel (cfNext k a0 st) with
        | none => rw [hc] at h; cases h
        | some qs' =>
          rw [hc] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hall, hper⟩ := ih (cfNext k a0 st) qs' hc
          refine ⟨by simp, fun j hj => ?_, ?_⟩
          · cases j with
            | zero => simp [hv]
            | succ j' =>
              simp only [List.length_cons] at hj
              have hstep := hall j' (by omega)
              rw [Function.iterate_succ_apply]
              simpa using hstep
          · rw [List.length_cons, Function.iterate_succ_apply]
            exact hper

private lemma iterate_periodic {α : Type*} (f : α → α) (x : α) (L : ℕ) (hL : 0 < L)
    (hper : f^[L] x = x) (n : ℕ) : f^[n] x = f^[n % L] x := by
  have hmul : ∀ m r : ℕ, f^[m * L + r] x = f^[r] x := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, Function.iterate_add_apply, hper, ih]
  have hdiv : n / L * L + n % L = n := by
    have := Nat.div_add_mod n L
    linarith [Nat.mul_comm L (n / L)]
  conv_lhs => rw [← hdiv]
  exact hmul (n / L) (n % L)

private def dedupList : List ℕ → List ℕ
  | [] => []
  | x :: xs => if xs.elem x then dedupList xs else x :: dedupList xs

private lemma mem_dedupList {x : ℕ} {L : List ℕ} : x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : ys.elem y = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have hy : y ∈ ys := by simpa [List.elem_eq_mem] using h
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact hy
        · exact hx
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private lemma nodup_dedupList (L : List ℕ) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : ys.elem y = true
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      rw [mem_dedupList]
      intro hy
      exact h (by simpa [List.elem_eq_mem] using hy)

private lemma cfTerms_ncard_of_cycle {k a0 fuel : ℕ} (hlo : a0 * a0 < k)
    (hhi : k < (a0 + 1) * (a0 + 1)) (qs : List ℕ)
    (hcyc : cfCycle k a0 (a0, k - a0 * a0) fuel (a0, k - a0 * a0) = some qs) :
    (cfTerms k).ncard = (dedupList (a0 :: qs)).length := by
  obtain ⟨hlen, hall, hper⟩ := cfCycle_spec k a0 (a0, k - a0 * a0) fuel (a0, k - a0 * a0) qs hcyc
  let start : ℕ × ℕ := (a0, k - a0 * a0)
  let f := cfNext k a0
  have hvalid_all : ∀ n : ℕ, cfValidStep k a0 (f^[n] start) = true := by
    intro n
    rw [iterate_periodic f start qs.length hlen hper n]
    exact (hall (n % qs.length) (Nat.mod_lt n hlen)).1
  have hstream0 : (IntFractPair.of (Real.sqrt (k : ℝ))).b = (a0 : ℤ) ∧
      (IntFractPair.of (Real.sqrt (k : ℝ))).fr ≠ 0 ∧
      ((IntFractPair.of (Real.sqrt (k : ℝ))).fr)⁻¹ =
        (Real.sqrt (k : ℝ) + (start.1 : ℝ)) / (start.2 : ℝ) := by
    have h1 : cfValidStep k a0 (0, 1) = true := by
      unfold cfValidStep
      dsimp only
      simp only [Nat.add_zero, Nat.div_one, Nat.mul_one, Nat.sub_zero, Nat.blt_eq, Nat.ble_eq,
        beq_iff_eq, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hlo⟩, by omega⟩, by omega⟩
    have he := cfStep_eval hlo hhi (0, 1) h1
    simpa [cfStepVal, cfNext, start] using he
  have hstream_succ : ∀ n : ℕ,
      IntFractPair.stream (Real.sqrt (k : ℝ)) (n + 1) =
        some (IntFractPair.of ((Real.sqrt (k : ℝ) + ((f^[n] start).1 : ℝ)) /
          ((f^[n] start).2 : ℝ))) := by
    intro n
    induction n with
    | zero =>
      rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero _) hstream0.2.1,
        hstream0.2.2]
      rfl
    | succ n ih =>
      have hstep := cfStep_eval hlo hhi (f^[n] start) (hvalid_all n)
      rw [IntFractPair.stream_succ_of_some ih hstep.2.1, hstep.2.2]
      rw [Function.iterate_succ_apply']
  have hset : cfTerms k = (fun q : ℕ => (q : ℝ)) '' (dedupList (a0 :: qs)).toFinset := by
    ext x
    unfold cfTerms
    rw [Set.mem_insert_iff, Set.mem_image]
    have hh : (GenContFract.of (Real.sqrt (k : ℝ))).h = (a0 : ℝ) := by
      rw [of_h_eq_floor]
      have : ⌊Real.sqrt (k : ℝ)⌋ = (a0 : ℤ) := by
        simpa [IntFractPair.of] using hstream0.1
      rw [this]; norm_cast
    constructor
    · rintro (rfl | ⟨i, p, hp, rfl⟩)
      · refine ⟨a0, ?_, hh.symm⟩
        simp [mem_dedupList]
      · obtain ⟨ifp, hst, hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hp
        rw [hstream_succ i, Option.some.injEq] at hst
        subst hst
        have hval := (cfStep_eval hlo hhi (f^[i] start) (hvalid_all i)).1
        have hq : qs[i % qs.length]? = some (cfStepVal a0 (f^[i] start)) := by
          rw [iterate_periodic f start qs.length hlen hper i]
          exact (hall (i % qs.length) (Nat.mod_lt i hlen)).2
        have hqmem : cfStepVal a0 (f^[i] start) ∈ qs := List.mem_of_getElem? hq
        refine ⟨cfStepVal a0 (f^[i] start), ?_, ?_⟩
        · simp [mem_dedupList, hqmem]
        · rw [← hb, hval]; norm_cast
    · rintro ⟨q, hq, rfl⟩
      simp only [Finset.mem_coe, List.mem_toFinset, mem_dedupList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inl hh.symm
      · right
        obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
        have hj' : qs[j]? = some q := by simp [hj, hqj]
        have hvalq : cfStepVal a0 (f^[j] start) = q := by
          have := (hall j hj).2
          rw [hj', Option.some.injEq] at this
          exact this.symm
        have hst := hstream_succ j
        have hget := get?_of_eq_some_of_succ_get?_intFractPair_stream hst
        refine ⟨j, ⟨1, ((IntFractPair.of ((Real.sqrt (k : ℝ) + ((f^[j] start).1 : ℝ)) /
            ((f^[j] start).2 : ℝ))).b : ℝ)⟩, hget, ?_⟩
        dsimp only
        have hstep := (cfStep_eval hlo hhi (f^[j] start) (hvalid_all j)).1
        rw [hstep, hvalq]; norm_cast
  rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nodup_dedupList (a0 :: qs))]

private def cfCardByA0 (a0 r : ℕ) : ℕ :=
  if r == 0 then 1
  else
    let k := a0 * a0 + r
    match cfCycle k a0 (a0, r) 65 (a0, r) with
    | some qs => (dedupList (a0 :: qs)).length
    | none => 0

private def targets : List ℕ :=
  [2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919]

private def checkOneK (a0 r : ℕ) : Bool :=
  let k := a0 * a0 + r
  if Nat.blt 919 k then true
  else
    let c := cfCardByA0 a0 r
    Nat.blt 0 c &&
    (if Nat.ble 2 c && Nat.ble c 13 then Nat.ble (targets.getD (c - 2) 0) k else true)

private def checkForA0 (a0 : ℕ) : ℕ → Bool
  | 0 => checkOneK a0 0
  | r + 1 => checkOneK a0 (r + 1) && checkForA0 a0 r

private lemma checkForA0_spec (a0 m : ℕ) (h : checkForA0 a0 m = true) :
    ∀ r ≤ m, checkOneK a0 r = true := by
  induction m with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; exact h
  | succ m ih =>
    simp only [checkForA0, Bool.and_eq_true] at h
    intro r hr
    by_cases heq : r = m + 1
    · subst heq; exact h.1
    · exact ih h.2 r (by omega)

private def checkAllA0 : ℕ → Bool
  | 0 => true
  | a0 + 1 => checkForA0 (a0 + 1) (2 * (a0 + 1)) && checkAllA0 a0

private lemma checkAllA0_spec (M : ℕ) (h : checkAllA0 M = true) :
    ∀ a0, 1 ≤ a0 → a0 ≤ M → ∀ r ≤ 2 * a0, checkOneK a0 r = true := by
  induction M with
  | zero => intro a0 h1 h2; omega
  | succ M ih =>
    simp only [checkAllA0, Bool.and_eq_true] at h
    intro a0 h1 h2 r hr
    by_cases heq : a0 = M + 1
    · subst heq; exact checkForA0_spec (M + 1) (2 * (M + 1)) h.1 r hr
    · exact ih h.2 a0 h1 (by omega) r hr

private lemma all_k_checked : checkAllA0 30 = true := by decide +kernel

private lemma targets_hit :
    cfCardByA0 1 1 = 2 ∧
    cfCardByA0 2 3 = 3 ∧
    cfCardByA0 3 5 = 4 ∧
    cfCardByA0 4 3 = 5 ∧
    cfCardByA0 7 12 = 6 ∧
    cfCardByA0 9 13 = 7 ∧
    cfCardByA0 12 7 = 8 ∧
    cfCardByA0 14 15 = 9 ∧
    cfCardByA0 20 36 = 10 ∧
    cfCardByA0 24 28 = 11 ∧
    cfCardByA0 29 3 = 12 ∧
    cfCardByA0 30 19 = 13 := by decide +kernel

private lemma cfTerms_ncard_eq_fast {a0 r : ℕ} (ha0 : 1 ≤ a0) (hr : r ≤ 2 * a0)
    (hpos : 0 < cfCardByA0 a0 r) :
    (cfTerms (a0 * a0 + r)).ncard = cfCardByA0 a0 r := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.add_zero, cfCardByA0, beq_self_eq_true, ↓reduceIte]
    exact cfTerms_sq a0
  · have hbeq : (r == 0) = false := beq_false_of_ne hr0
    unfold cfCardByA0 at hpos ⊢
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    cases hcyc : cfCycle (a0 * a0 + r) a0 (a0, r) 65 (a0, r) with
    | none => rw [hcyc] at hpos; simp at hpos
    | some qs =>
      dsimp only
      have hsub : a0 * a0 + r - a0 * a0 = r := by omega
      have hcyc' : cfCycle (a0 * a0 + r) a0 (a0, a0 * a0 + r - a0 * a0) 65
          (a0, a0 * a0 + r - a0 * a0) = some qs := by rwa [hsub]
      exact cfTerms_ncard_of_cycle (by omega) (by nlinarith) qs hcyc'

private lemma lb_of_cfTerms {k n : ℕ} (hk0 : 0 < k) (hn2 : 2 ≤ n) (hn13 : n ≤ 13)
    (hcard : (cfTerms k).ncard = n) :
    targets.getD (n - 2) 0 ≤ k := by
  by_cases hk919 : 919 < k
  · have htle : targets.getD (n - 2) 0 ≤ 919 := by
      have : ∀ i : Fin 12, targets.getD i.val 0 ≤ 919 := by decide
      exact this ⟨n - 2, by omega⟩
    omega
  · let a0 := Nat.sqrt k
    have ha0_sq : a0 * a0 ≤ k := Nat.sqrt_le k
    have ha0_lt : k < (a0 + 1) * (a0 + 1) := Nat.lt_succ_sqrt k
    have ha0_ge1 : 1 ≤ a0 := by
      by_contra h0
      have ha0z : a0 = 0 := by omega
      rw [ha0z] at ha0_lt
      omega
    have ha0_le30 : a0 ≤ 30 := by
      by_contra h31
      have : 31 ≤ a0 := by omega
      nlinarith
    let r := k - a0 * a0
    have hr_le : r ≤ 2 * a0 := by
      have hexp : (a0 + 1) * (a0 + 1) = a0 * a0 + 2 * a0 + 1 := by ring
      dsimp [r]
      omega
    have hkr : a0 * a0 + r = k := by omega
    have hchk := checkAllA0_spec 30 all_k_checked a0 ha0_ge1 ha0_le30 r hr_le
    unfold checkOneK at hchk
    dsimp only at hchk
    rw [hkr] at hchk
    have hnotgt : Nat.blt 919 k = false := by
      cases hb : Nat.blt 919 k
      · rfl
      · have := Nat.blt_eq.mp hb; omega
    simp only [hnotgt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨hpos, hle⟩ := hchk
    have heq := cfTerms_ncard_eq_fast ha0_ge1 hr_le hpos
    rw [hkr, hcard] at heq
    rw [← heq] at hle
    have h2 : Nat.ble 2 n = true := Nat.ble_eq.mpr hn2
    have h13 : Nat.ble n 13 = true := Nat.ble_eq.mpr hn13
    simp only [h2, h13, and_self, ↓reduceIte, Nat.ble_eq] at hle
    exact hle

private lemma a_eq_target {n a0 r : ℕ} (hn2 : 2 ≤ n) (hn13 : n ≤ 13)
    (ha0 : 1 ≤ a0) (hr : r ≤ 2 * a0)
    (ht : targets.getD (n - 2) 0 = a0 * a0 + r)
    (hhit : cfCardByA0 a0 r = n) :
    OMA.S_oeis_a187142.a n = a0 * a0 + r := by
  unfold OMA.S_oeis_a187142.a
  have hmem : a0 * a0 + r ∈ {k : ℕ | 0 < k ∧ (cfTerms k).ncard = n} := by
    refine ⟨by nlinarith, ?_⟩
    rw [cfTerms_ncard_eq_fast ha0 hr (by omega), hhit]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro k ⟨hk0, hcard⟩
    rw [← ht]
    exact lb_of_cfTerms hk0 hn2 hn13 hcard

private def primes31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma prime_of_lt_1000 {p : ℕ} (hp2 : 2 ≤ p) (hp1000 : p < 1000)
    (h : primes31.all (fun q => Nat.blt p (q * q) || !(p % q == 0)) = true) : p.Prime := by
  by_contra hnp
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hdvd : q ∣ p := Nat.minFac_dvd p
  have hsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq32 : q < 32 := by nlinarith
  have hmem : q ∈ primes31 := by
    have : ∀ x : Fin 32, x.val.Prime → x.val ∈ primes31 := by decide
    exact this ⟨q, hq32⟩ hq
  have hall := List.all_eq_true.mp h q hmem
  simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hall
  rcases hall with hlt | hne
  · nlinarith
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

theorem OMA.solution : OMA.R_oeis_a187142_R1.H1 := by
  intro n hn2 hn13
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := targets_hit
  interval_cases n
  · refine ⟨2, by decide, Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h2
  · refine ⟨7, by decide, Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h3
  · refine ⟨7, by decide, Or.inr (Or.inl ?_)⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h4
  · refine ⟨19, by decide, Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h5
  · refine ⟨61, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h6
  · refine ⟨47, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inr (Or.inl ?_)⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h7
  · refine ⟨151, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h8
  · refine ⟨211, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h9
  · refine ⟨109, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inr (Or.inr ?_)⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h10
  · refine ⟨151, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inr (Or.inr ?_)⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h11
  · refine ⟨211, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inr (Or.inr ?_)⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h12
  · refine ⟨919, prime_of_lt_1000 (by omega) (by omega) (by decide), Or.inl ?_⟩
    exact a_eq_target (by omega) (by omega) (by omega) (by omega) (by decide) h13
