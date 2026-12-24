import OMAReductions.R_oeis_a067992_R2

theorem L1 : ∀ (x y u v : ℕ), 0 < x → 0 < y → 0 < u → 0 < v → Nat.Coprime x y → Nat.Coprime u v → OMA.S_oeis_a067992.ratio x y = OMA.S_oeis_a067992.ratio u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hswap (a b : ℕ) :
      OMA.S_oeis_a067992.ratio a b = OMA.S_oeis_a067992.ratio b a := by
    unfold OMA.S_oeis_a067992.ratio
    exact min_comm _ _
  have hmin (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      OMA.S_oeis_a067992.ratio a b = (a : ℚ) / b := by
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
    have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
    unfold OMA.S_oeis_a067992.ratio
    apply min_eq_left
    exact (div_le_div_iff₀ hbQ haQ).2 (mul_le_mul habQ habQ haQ.le hbQ.le)
  have hordered (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hc : 0 < c) (hd : 0 < d) (hab : a ≤ b) (hcd : c ≤ d)
      (hp : Nat.Coprime a b) (hq : Nat.Coprime c d)
      (hr : OMA.S_oeis_a067992.ratio a b = OMA.S_oeis_a067992.ratio c d) :
      a = c ∧ b = d := by
    rw [hmin a b ha hb hab, hmin c d hc hd hcd] at hr
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
    have hmulQ : (a : ℚ) * d = (c : ℚ) * b :=
      (div_eq_div_iff (ne_of_gt hbQ) (ne_of_gt hdQ)).1 hr
    have hmul : a * d = c * b := by exact_mod_cast hmulQ
    have hac : a ∣ c := by
      have hh : a ∣ c * b := ⟨d, hmul.symm⟩
      first
      | exact hp.dvd_of_dvd_mul_right hh
      | exact hp.dvd_of_dvd_mul_left hh
    have hca : c ∣ a := by
      have hh : c ∣ a * d := ⟨b, hmul⟩
      first
      | exact hq.dvd_of_dvd_mul_right hh
      | exact hq.dvd_of_dvd_mul_left hh
    have he : a = c := Nat.dvd_antisymm hac hca
    have hh : a * d = a * b := by simpa only [← he] using hmul
    refine ⟨he, ?_⟩
    symm
    first
    | exact Nat.eq_of_mul_eq_mul_left ha hh
    | exact mul_left_cancel₀ (Nat.ne_of_gt ha) hh
  intro x y u v hx hy hu hv hxy huv hr
  rcases le_total x y with hxy' | hyx' <;> rcases le_total u v with huv' | hvu'
  · exact Or.inl (hordered x y u v hx hy hu hv hxy' huv' hxy huv hr)
  · exact Or.inr (hordered x y v u hx hy hv hu hxy' hvu' hxy huv.symm
      (hr.trans (hswap u v)))
  · obtain ⟨hyu, hxv⟩ := hordered y x u v hy hx hu hv hyx' huv' hxy.symm huv
      ((hswap y x).trans hr)
    exact Or.inr ⟨hxv, hyu⟩
  · obtain ⟨hyv, hxu⟩ := hordered y x v u hy hx hv hu hyx' hvu' hxy.symm huv.symm
      ((hswap y x).trans (hr.trans (hswap u v)))
    exact Or.inl ⟨hxu, hyv⟩

theorem L2 : ∀ (a : ℕ → ℕ) (n i : ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → (∀ t : ℕ, 0 < t → t ≤ n → Nat.Coprime (a t) (a (t-1))) → 0 < i → i < n → 1 < a i → (∀ j : ℕ, j < i → a j ≠ a i) → a (i-1) = 1 ∨ a (i+1) = 1 := by
  intro a n i ha hg hprim hi hin hai hnew
  by_cases hp : a (i - 1) = 1
  · exact Or.inl hp
  · right
    have hpos (t : ℕ) : 0 < a t := by
      first
      | exact OMA.R_oeis_a067992_R2.RecordProgress.positive a ha hg t
      | by_cases ht : t = 0
        · simpa only [ht, ha] using (Nat.zero_lt_succ 0)
        · exact (hg t (Nat.pos_of_ne_zero ht)).1
    have hadm : OMA.S_oeis_a067992.Admissible a (i + 1) 1 := by
      intro k hk hki hratio
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub] at hratio
      have hends := L1 (a k) (a (k - 1)) 1 (a i)
        (hpos k) (hpos (k - 1)) (by decide) (hpos i)
        (hprim k hk (by omega)) (by simp [Nat.Coprime]) hratio
      rcases hends with ⟨_, he⟩ | ⟨he, hone⟩
      · exact hnew (k - 1) (by omega) he
      · by_cases h : k = i
        · exact hp (by simpa only [h] using hone)
        · exact hnew k (by omega) he
    have hnext := hg (i + 1) (by omega)
    have hnextpos := hnext.1
    by_contra hne
    exact hnext.2.2 1 (by decide) (by omega) hadm

theorem L3 : ∀ (a : ℕ → ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → a 1 = 1 ∧ a 2 = 2 := by
  intro a ha hg
  have hadm1 : OMA.S_oeis_a067992.Admissible a 1 1 := by
    intro k hk hlt
    exfalso
    omega
  have hg1 := hg 1 (by omega)
  have hp1 := hg1.1
  have h1 : a 1 = 1 := by
    by_contra hne
    exact hg1.2.2 1 (by omega) (by omega) hadm1
  have hg2 := hg 2 (by omega)
  have hp2 := hg2.1
  have hne2 : a 2 ≠ 1 := by
    intro he
    apply hg2.2.1 1 (by omega) (by omega)
    change OMA.S_oeis_a067992.ratio (a 1) (a 0) =
      OMA.S_oeis_a067992.ratio (a 2) (a 1)
    rw [h1, ha, he]
  have hadm2 : OMA.S_oeis_a067992.Admissible a 2 2 := by
    intro k hk hlt
    have hk1 : k = 1 := by omega
    subst k
    change OMA.S_oeis_a067992.ratio (a 1) (a 0) ≠
      OMA.S_oeis_a067992.ratio 2 (a 1)
    norm_num [h1, ha, OMA.S_oeis_a067992.ratio, min_def]
  have hle2 : a 2 ≤ 2 := by
    by_contra hn
    exact hg2.2.2 2 (by omega) (by omega) hadm2
  exact ⟨h1, by omega⟩

theorem L4 : ∀ (a : ℕ → ℕ) (n i : ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → (∀ t : ℕ, 0 < t → t ≤ n → Nat.Coprime (a t) (a (t-1))) → i+1 < n → a i = 1 → 1 < a (i+1) → ¬ 2 ∣ a (i+1) → a (i+2) = 2 := by
  intro a n i ha hg hc hin hi hx hodd
  have hs₁ : i + 1 - 1 = i := by omega
  have hs₂ : i + 2 - 1 = i + 1 := by omega
  have hswap (u v : ℕ) :
      OMA.S_oeis_a067992.ratio u v = OMA.S_oeis_a067992.ratio v u := by
    unfold OMA.S_oeis_a067992.ratio
    exact min_comm _ _
  have hpos (j : ℕ) : 0 < a j := by
    by_cases hj : j = 0
    · simp [hj, ha]
    · exact (hg j (by omega)).1
  have hfirst : ∀ j : ℕ, j < i + 1 → a j ≠ a (i + 1) := by
    intro j hj he
    have hex : ∃ t : ℕ, a t = a (i + 1) := ⟨j, he⟩
    let k := Nat.find hex
    have hke : a k = a (i + 1) := Nat.find_spec hex
    have hkj : k ≤ j := Nat.find_min' hex he
    have hkpos : 0 < k := by
      by_contra hn
      have hk0 : k = 0 := by omega
      rw [hk0, ha] at hke
      omega
    have hki : k < i := by
      have hne : k ≠ i := by
        intro h
        rw [h, hi] at hke
        omega
      omega
    have hkfirst : ∀ t : ℕ, t < k → a t ≠ a k := by
      intro t ht hte
      exact Nat.find_min hex ht (hte.trans hke)
    have hklarge : 1 < a k := by simpa only [hke] using hx
    have hnew := (hg (i + 1) (by omega)).2.1
    rcases L2 a n k ha hg hc hkpos (by omega) hklarge hkfirst with hl | hr
    · refine hnew k hkpos (by omega) ?_
      simp only [hl, hs₁, hi, hke]
    · have hks : k + 1 - 1 = k := by omega
      refine hnew (k + 1) (by omega) (by omega) ?_
      simpa only [hks, hr, hke, hs₁, hi] using hswap 1 (a (i + 1))
  have htwo : OMA.S_oeis_a067992.Admissible a (i + 2) 2 := by
    intro k hk hki hcollision
    have hcop : Nat.Coprime 2 (a (i + 1)) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr hodd
    have hr : OMA.S_oeis_a067992.ratio (a k) (a (k - 1)) =
        OMA.S_oeis_a067992.ratio 2 (a (i + 1)) := by
      simpa only [hs₂] using hcollision
    rcases L1 (a k) (a (k - 1)) 2 (a (i + 1))
        (hpos k) (hpos (k - 1)) (by decide) (hpos (i + 1))
        (hc k hk (by omega)) hcop hr with ⟨_, hp⟩ | ⟨hka, hp⟩
    · exact hfirst (k - 1) (by omega) hp
    · have he : k = i + 1 := by
        by_contra hne
        exact hfirst k (by omega) hka
      have habs : (1 : ℕ) = 2 := by
        simpa only [he, hs₁, hi] using hp
      omega
  have hone : ¬ OMA.S_oeis_a067992.Admissible a (i + 2) 1 := by
    intro hadd
    refine hadd (i + 1) (by omega) (by omega) ?_
    simpa only [hs₁, hs₂, hi] using hswap (a (i + 1)) 1
  have hstep := hg (i + 2) (by omega)
  have hle : a (i + 2) ≤ 2 := by
    by_contra hnle
    exact hstep.2.2 2 (by decide) (by omega) htwo
  have hne : a (i + 2) ≠ 1 := by
    intro he
    apply hone
    simpa only [he] using hstep.2.1
  have hpositive := hstep.1
  omega

theorem L5 : ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ t : ℕ, 0 < t → 0 < a t ∧
      OMA.S_oeis_a067992.Admissible a t (a t) ∧
      ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) →
    a n = 2 →
    let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image
      (fun i => a (i+1))
    let A := ((Finset.range n).filter (fun i => 1 < a i ∧ a (i+1) = 1)).image
      (fun i => a i)
    D.card = A.card + 1 := by
  intro a n ha hg hn
  let D (k : ℕ) :=
    ((Finset.range k).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image
      (fun i => a (i+1))
  let A (k : ℕ) :=
    ((Finset.range k).filter (fun i => 1 < a i ∧ a (i+1) = 1)).image
      (fun i => a i)
  change (D n).card = (A n).card + 1
  have hpos (k : ℕ) : 0 < a k := by
    by_cases hk : k = 0
    · simp [hk, ha]
    · exact (hg k (by omega)).1
  have hdist (i k : ℕ) (hik : i < k) :
      OMA.S_oeis_a067992.ratio (a (i+1)) (a i) ≠
        OMA.S_oeis_a067992.ratio (a (k+1)) (a k) := by
    have hi : i + 1 - 1 = i := by omega
    have hk : k + 1 - 1 = k := by omega
    have h := (hg (k+1) (by omega)).2.1 (i+1) (by omega) (by omega)
    simpa only [hi, hk] using h
  have freshD (k : ℕ) (hk : a k = 1) : a (k+1) ∉ D k := by
    intro hm
    dsimp only [D] at hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, he⟩
    rcases Finset.mem_filter.mp hi with ⟨hir, hi1, _⟩
    exact hdist i k (Finset.mem_range.mp hir) (by rw [he, hi1, hk])
  have freshA (k : ℕ) (hk : a (k+1) = 1) : a k ∉ A k := by
    intro hm
    dsimp only [A] at hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, he⟩
    rcases Finset.mem_filter.mp hi with ⟨hir, _, hi1⟩
    exact hdist i k (Finset.mem_range.mp hir) (by rw [he, hi1, hk])
  have hstep (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (k : ℕ) :
      ((Finset.range (k+1)).filter p).image f =
        if p k then insert (f k) (((Finset.range k).filter p).image f)
        else ((Finset.range k).filter p).image f := by
    by_cases hp : p k
    · rw [if_pos hp]
      apply Finset.ext
      intro x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hpi⟩, hix⟩
        by_cases hik : i = k
        · rw [hik] at hix
          exact Or.inl hix.symm
        · exact Or.inr ⟨i, ⟨by omega, hpi⟩, hix⟩
      · rintro (hx | ⟨i, ⟨hi, hpi⟩, hix⟩)
        · exact ⟨k, ⟨by omega, hp⟩, hx.symm⟩
        · exact ⟨i, ⟨by omega, hpi⟩, hix⟩
    · rw [if_neg hp]
      apply Finset.ext
      intro x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hpi⟩, hix⟩
        have hik : i ≠ k := by
          intro e
          exact hp (e ▸ hpi)
        exact ⟨i, ⟨by omega, hpi⟩, hix⟩
      · rintro ⟨i, ⟨hi, hpi⟩, hix⟩
        exact ⟨i, ⟨by omega, hpi⟩, hix⟩
  have hD (k : ℕ) : D (k+1) =
      if a k = 1 ∧ 1 < a (k+1) then insert (a (k+1)) (D k) else D k :=
    hstep (fun i => a i = 1 ∧ 1 < a (i+1)) (fun i => a (i+1)) k
  have hA (k : ℕ) : A (k+1) =
      if 1 < a k ∧ a (k+1) = 1 then insert (a k) (A k) else A k :=
    hstep (fun i => 1 < a i ∧ a (i+1) = 1) (fun i => a i) k
  have balance : ∀ k : ℕ,
      (D k).card + (if a k = 1 then 1 else 0) = (A k).card + 1 := by
    intro k
    induction k with
    | zero => simp [D, A, ha]
    | succ k ih =>
      change (D (k+1)).card + (if a (k+1) = 1 then 1 else 0) =
        (A (k+1)).card + 1
      rw [hD k, hA k]
      by_cases h : a k = 1
      · by_cases h' : a (k+1) = 1
        · simpa [h, h'] using ih
        · have hp := hpos (k+1)
          have hd : a k = 1 ∧ 1 < a (k+1) := ⟨h, by omega⟩
          have har : ¬ (1 < a k ∧ a (k+1) = 1) := fun he => h' he.2
          rw [if_pos hd, if_neg har, if_neg h',
            Finset.card_insert_of_notMem (freshD k h)]
          rw [if_pos h] at ih
          omega
      · by_cases h' : a (k+1) = 1
        · have hp := hpos k
          have hd : ¬ (a k = 1 ∧ 1 < a (k+1)) := fun he => h he.1
          have har : 1 < a k ∧ a (k+1) = 1 := ⟨by omega, h'⟩
          rw [if_neg hd, if_pos har, if_pos h',
            Finset.card_insert_of_notMem (freshA k h')]
          rw [if_neg h] at ih
          omega
        · simpa [h, h'] using ih
  simpa [hn] using balance n

theorem L6 : ∀ (a : ℕ → ℕ) (n k : ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → (∀ t : ℕ, 0 < t → t ≤ n → Nat.Coprime (a t) (a (t-1))) → a n = 2 → 0 < k → (∀ i : ℕ, i < n → a i = 1 → a (i+1) < 2*k) → let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1)); 2 * (D.filter (fun x => ¬ 2 ∣ x)).card ≤ k := by
  classical
  intro a n k ha hg hc hn hk hb
  let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image
    (fun i => a (i+1))
  let T := D.filter (fun x => ¬ 2 ∣ x)
  change 2 * T.card ≤ k
  by_cases h0 : T = ∅
  · simp [h0]
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
  have hsub (p : ℕ) : p + 1 - 1 = p := by omega
  have hsym (u v : ℕ) :
      OMA.S_oeis_a067992.ratio u v = OMA.S_oeis_a067992.ratio v u := by
    unfold OMA.S_oeis_a067992.ratio
    exact min_comm _ _
  have huniq (p q : ℕ)
      (hr : OMA.S_oeis_a067992.ratio (a (p+1)) (a p) =
        OMA.S_oeis_a067992.ratio (a (q+1)) (a q)) : p = q := by
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · exfalso
      exact (hg (q+1) (by omega)).2.1 (p+1) (by omega) (by omega)
        (by simpa only [hsub] using hr)
    · exact hpq
    · exfalso
      exact (hg (p+1) (by omega)).2.1 (q+1) (by omega) (by omega)
        (by simpa only [hsub] using hr.symm)
  have hnew (p q m : ℕ) (hpq : p ≤ q)
      (hr : OMA.S_oeis_a067992.ratio m (a p) =
        OMA.S_oeis_a067992.ratio (a (q+1)) (a q)) :
      OMA.S_oeis_a067992.Admissible a (p+1) m := by
    intro t ht htp he
    apply (hg (q+1) (by omega)).2.1 t ht (by omega)
    simpa only [hsub, ← hr] using he
  have hreal (x : ℕ) (hx : x ∈ T) :
      ∃ i : ℕ, i < n ∧ a i = 1 ∧ a (i+1) = x ∧ 1 < x ∧ ¬ 2 ∣ x := by
    have hx' : x ∈ D ∧ ¬ 2 ∣ x := Finset.mem_filter.mp hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx'.1
    obtain ⟨hir, hi1, hil⟩ := Finset.mem_filter.mp hi
    exact ⟨i, Finset.mem_range.mp hir, hi1, hix, by omega, hx'.2⟩
  have hfollow (i : ℕ) (hi : i < n) (hi1 : a i = 1)
      (hil : 1 < a (i+1)) (hio : ¬ 2 ∣ a (i+1)) : a (i+2) = 2 := by
    have hin : i+1 < n := by
      by_contra! hh
      have he : i+1 = n := by omega
      exact hio (by simpa only [he, hn] using (dvd_refl (2 : ℕ)))
    exact L4 a n i ha hg hc hin hi1 hil hio
  let j := T.max' hT
  have hj : j ∈ T := Finset.max'_mem T hT
  obtain ⟨s, hsn, hs1, hsj, hj1, hjo⟩ := hreal j hj
  have hs2 : a (s+2) = 2 :=
    hfollow s hsn hs1 (by simpa only [hsj] using hj1)
      (by simpa only [hsj] using hjo)
  let idx (x : ℕ) : ℕ := if hx : x ∈ T then Classical.choose (hreal x hx) else 0
  have hidx (x : ℕ) (hx : x ∈ T) :
      idx x < n ∧ a (idx x) = 1 ∧ a (idx x+1) = x ∧ 1 < x ∧ ¬ 2 ∣ x := by
    dsimp only [idx]
    rw [dif_pos hx]
    exact Classical.choose_spec (hreal x hx)
  have htwo (x : ℕ) (hx : x ∈ T) : a (idx x+2) = 2 := by
    obtain ⟨hi, hi1, hix, hx1, hxo⟩ := hidx x hx
    exact hfollow (idx x) hi hi1 (by simpa only [hix] using hx1)
      (by simpa only [hix] using hxo)
  have hbefore (x : ℕ) (hx : x ∈ T.erase j) : idx x+2 < s := by
    obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
    obtain ⟨hi, hi1, hix, hx1, hxo⟩ := hidx x hxT
    have hxle : x ≤ j := Finset.le_max' T x hxT
    have hxj : x < j := by omega
    have his : idx x < s := by
      by_contra! hsi
      have had : OMA.S_oeis_a067992.Admissible a (s+1) x := by
        apply hnew s (idx x) x hsi
        rw [hs1, hi1, hix]
      exact (hg (s+1) (by omega)).2.2 x (by omega) (by omega) had
    have hi2 := htwo x hxT
    have hne1 : idx x+1 ≠ s := by
      intro he
      rw [he, hs1] at hix
      omega
    have hne2 : idx x+2 ≠ s := by
      intro he
      rw [he, hs1] at hi2
      omega
    omega
  have hinit := L3 a ha hg
  let f (x : ℕ) := a (idx x+3)
  have hf (x : ℕ) (hx : x ∈ T.erase j) :
      1 < f x ∧ f x < j ∧ ¬ 2 ∣ f x := by
    have his := hbefore x hx
    have hi2 := htwo x (Finset.mem_erase.mp hx).2
    have hrat : OMA.S_oeis_a067992.ratio j (a (idx x+2)) =
        OMA.S_oeis_a067992.ratio (a (s+2)) (a (s+1)) := by
      simpa only [hi2, hs2, hsj] using hsym j 2
    have had := hnew (idx x+2) (s+1) j (by omega) hrat
    have hle : f x ≤ j := by
      by_contra! hh
      exact (hg (idx x+3) (by omega)).2.2 j (by omega) hh had
    have hnej : f x ≠ j := by
      intro he
      have heq := huniq (idx x+2) (s+1) (by
        change OMA.S_oeis_a067992.ratio (f x) (a (idx x+2)) =
          OMA.S_oeis_a067992.ratio (a (s+2)) (a (s+1))
        simpa only [he] using hrat)
      omega
    have hpos : 0 < f x := (hg (idx x+3) (by omega)).1
    have hne1 : f x ≠ 1 := by
      intro he
      have heq := huniq (idx x+2) 1 (by
        change OMA.S_oeis_a067992.ratio (f x) (a (idx x+2)) =
          OMA.S_oeis_a067992.ratio (a 2) (a 1)
        simpa only [he, hi2, hinit.1, hinit.2] using hsym 1 2)
      omega
    have hcop : Nat.Coprime (f x) 2 := by
      have ht := hc (idx x+3) (by omega) (by omega)
      have he : idx x+3-1 = idx x+2 := by omega
      simpa only [he, hi2] using ht
    exact ⟨by omega, by omega, Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm⟩
  let U := (T.erase j).image f
  have hfinj : Set.InjOn f (↑(T.erase j) : Set ℕ) := by
    intro x hx y hy hxy
    have hxT := (Finset.mem_erase.mp (show x ∈ T.erase j from hx)).2
    have hyT := (Finset.mem_erase.mp (show y ∈ T.erase j from hy)).2
    have heq := huniq (idx x+2) (idx y+2) (by
      change OMA.S_oeis_a067992.ratio (f x) (a (idx x+2)) =
        OMA.S_oeis_a067992.ratio (f y) (a (idx y+2))
      rw [htwo x hxT, htwo y hyT, hxy])
    have he : idx x = idx y := by omega
    have hix := (hidx x hxT).2.2.1
    have hiy := (hidx y hyT).2.2.1
    rw [he, hiy] at hix
    exact hix.symm
  have hdisj : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro y hyT hyU
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hyU
    have hx2 := htwo x (Finset.mem_erase.mp hx).2
    have hy2 := htwo y hyT
    have hyval := (hidx y hyT).2.2.1
    have heq := huniq (idx x+2) (idx y+1) (by
      change OMA.S_oeis_a067992.ratio (f x) (a (idx x+2)) =
        OMA.S_oeis_a067992.ratio (a (idx y+2)) (a (idx y+1))
      simpa only [hxy, hx2, hy2, hyval] using hsym y 2)
    have heval := congrArg a heq
    rw [hx2, hyval] at heval
    exact (hidx y hyT).2.2.2.2
      (by simpa only [← heval] using (dvd_refl (2 : ℕ)))
  have hbound (x : ℕ) (hx : x ∈ T) : x < 2*k := by
    obtain ⟨i, hi, hi1, hix, _, _⟩ := hreal x hx
    simpa only [hix] using hb i hi hi1
  let P := (Finset.range (k-1)).image (fun r : ℕ => 2*r+3)
  have hpack (z : ℕ) (hz : 1 < z) (hzo : ¬ 2 ∣ z) (hzk : z < 2*k) :
      z ∈ P := by
    have hm : z % 2 ≠ 0 := by
      intro he
      exact hzo (Nat.dvd_of_mod_eq_zero he)
    have hd : z % 2 + 2 * (z / 2) = z := Nat.mod_add_div z 2
    have he : 2 * (z / 2 - 1) + 3 = z := by omega
    exact Finset.mem_image.mpr ⟨z / 2 - 1, Finset.mem_range.mpr (by omega), he⟩
  have hsubset : T ∪ U ⊆ P := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzT | hzU
    · obtain ⟨i, hi, hi1, hiz, hz1, hzo⟩ := hreal z hzT
      exact hpack z hz1 hzo (hbound z hzT)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzU
      obtain ⟨hx1, hxj, hxo⟩ := hf x hx
      exact hpack (f x) hx1 hxo (lt_trans hxj (hbound j hj))
  have hU : U.card = (T.erase j).card := Finset.card_image_of_injOn hfinj
  have hE : (T.erase j).card = T.card - 1 := Finset.card_erase_of_mem hj
  have hpos : 0 < T.card := Finset.card_pos.mpr hT
  have hP : P.card ≤ k-1 := by
    change ((Finset.range (k-1)).image (fun r : ℕ => 2*r+3)).card ≤ k-1
    calc
      _ ≤ (Finset.range (k-1)).card := Finset.card_image_le
      _ = k-1 := Finset.card_range _
  have hsum : T.card + U.card ≤ P.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsubset
  omega

theorem L7 : ∀ (a : ℕ → ℕ) (n k : ℕ), 0 < k → (∀ i : ℕ, i < n → a i = 1 → a (i+1) < 2*k) → let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1)); 2 * (D.filter (fun x => ¬ 2 ∣ x)).card ≤ k → 2 * D.card ≤ 3*k-2 := by
  intro a n k hk hbound
  let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1))
  change 2 * (D.filter (fun x => ¬ 2 ∣ x)).card ≤ k → 2 * D.card ≤ 3*k-2
  intro hodd
  have hsub : D.filter (fun x => 2 ∣ x) ⊆
      (Finset.range (k-1)).image (fun r => 2*(r+1)) := by
    intro x hx
    obtain ⟨hxD, hxEven⟩ := Finset.mem_filter.mp hx
    change x ∈ ((Finset.range n).filter
      (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1)) at hxD
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxD
    obtain ⟨hin, hiOne, hiGt⟩ := Finset.mem_filter.mp hi
    have hxLt : x < 2*k := by
      simpa only [hix] using hbound i (Finset.mem_range.mp hin) hiOne
    have hxGt : 1 < x := by
      simpa only [hix] using hiGt
    obtain ⟨q, hq⟩ := hxEven
    refine Finset.mem_image.mpr ⟨q-1, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · change 2 * (q-1+1) = x
      omega
  have heven : (D.filter (fun x => 2 ∣ x)).card ≤ k-1 := calc
    _ ≤ ((Finset.range (k-1)).image (fun r => 2*(r+1))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (k-1)).card := by apply Finset.card_image_le
    _ = k-1 := Finset.card_range _
  have hsplit :
      (D.filter (fun x => 2 ∣ x)).card + (D.filter (fun x => ¬ 2 ∣ x)).card =
        D.card := by
    apply Finset.card_filter_add_card_filter_not
  omega

theorem L8 : ∀ (a : ℕ → ℕ) (n k : ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → (∀ t : ℕ, 0 < t → t ≤ n → Nat.Coprime (a t) (a (t-1))) → a n = 2 → 0 < k → a (n+1) = 4*k → let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1)); let A := ((Finset.range n).filter (fun i => 1 < a i ∧ a (i+1) = 1)).image (fun i => a i); (∀ i : ℕ, i < n → a i = 1 → a (i+1) < 2*k) ∧ (∀ x : ℕ, (1 < x ∧ x < 2*k) ∨ (2*k < x ∧ x < 4*k ∧ ¬ 2 ∣ x) → x ∈ D ∪ A) := by
  intro a n k ha hg hc hn hk hnext D A
  classical
  have hpos (t : ℕ) : 0 < a t := by
    by_cases ht : t = 0
    · simp [ht, ha]
    · exact (hg t (by omega)).1
  have hscale (x : ℕ) (hx : 0 < x) :
      OMA.S_oeis_a067992.ratio (2*x) 2 = OMA.S_oeis_a067992.ratio x 1 := by
    have hs : OMA.S_oeis_a067992.ratio (2*x) (2*1) =
        OMA.S_oeis_a067992.ratio x 1 := by
      first
      | apply OMA.R_oeis_a067992_R2.ratio_scale <;> omega
      | rw [Nat.mul_comm 2 x, Nat.mul_comm 2 1]
        apply OMA.R_oeis_a067992_R2.ratio_scale <;> omega
      | have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
        unfold OMA.S_oeis_a067992.ratio
        push_cast
        congr 1 <;> field_simp [hxq] <;> ring
    simpa only [Nat.mul_one] using hs
  have hprev : n+1-1 = n := by omega
  have hactual :
      OMA.S_oeis_a067992.ratio (a (n+1)) (a (n+1-1)) =
        OMA.S_oeis_a067992.ratio (2*k) 1 := by
    have he : 4*k = 2*(2*k) := by omega
    rw [hprev, hn, hnext, he]
    exact hscale (2*k) (by omega)
  have habsent (t : ℕ) (ht : 0 < t) (htn : t ≤ n) :
      OMA.S_oeis_a067992.ratio (a t) (a (t-1)) ≠
        OMA.S_oeis_a067992.ratio (2*k) 1 := by
    intro he
    exact (hg (n+1) (by omega)).2.1 t ht (by omega) (he.trans hactual.symm)
  have hdep (i : ℕ) (hi : i < n) (hai : a i = 1) : a (i+1) < 2*k := by
    have hip : i+1-1 = i := by omega
    by_contra hnot
    by_cases he : a (i+1) = 2*k
    · exact habsent (i+1) (by omega) (by omega) (by rw [hip, hai, he])
    · have hlt : 2*k < a (i+1) := by omega
      apply (hg (i+1) (by omega)).2.2 (2*k) (by omega) hlt
      intro t ht hti
      simpa only [hip, hai] using habsent t ht (by omega)
  have hblocked (m : ℕ) (hm : 0 < m) (hlt : m < 4*k) :
      ∃ t : ℕ, 0 < t ∧ t ≤ n ∧
        OMA.S_oeis_a067992.ratio (a t) (a (t-1)) =
          OMA.S_oeis_a067992.ratio m 2 := by
    by_contra h
    apply (hg (n+1) (by omega)).2.2 m hm (by simpa only [hnext] using hlt)
    intro t ht htn he
    exact h ⟨t, ht, by omega, by simpa only [hprev, hn] using he⟩
  have hmem (x t : ℕ) (hx : 1 < x) (ht : 0 < t) (htn : t ≤ n)
      (he : (a t = x ∧ a (t-1) = 1) ∨ (a t = 1 ∧ a (t-1) = x)) :
      x ∈ D ∪ A := by
    have htt : t-1+1 = t := by omega
    rcases he with ⟨hv, hu⟩ | ⟨hu, hv⟩
    · refine Finset.mem_union.mpr (Or.inl ?_)
      dsimp only [D]
      refine Finset.mem_image.mpr ⟨t-1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hu, by simpa only [htt, hv] using hx⟩
      · simpa only [htt] using hv
    · refine Finset.mem_union.mpr (Or.inr ?_)
      dsimp only [A]
      refine Finset.mem_image.mpr ⟨t-1, ?_, hv⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simpa only [hv] using hx,
          by simpa only [htt] using hu⟩
  refine ⟨hdep, ?_⟩
  intro x hx
  rcases hx with ⟨hx1, hxlt⟩ | ⟨hxgt, hxlt, hxodd⟩
  · obtain ⟨t, ht, htn, hr⟩ := hblocked (2*x) (by omega) (by omega)
    exact hmem x t hx1 ht htn
      (L1 (a t) (a (t-1)) x 1 (hpos t) (hpos (t-1)) (by omega) (by omega)
        (hc t ht htn) (by simp) (hr.trans (hscale x (by omega))))
  · have hx2 : 2 < x := by omega
    have hx1 : 1 < x := by omega
    have hcop : Nat.Coprime x 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hxodd).symm
    obtain ⟨t, ht, htn, hr⟩ := hblocked x (by omega) hxlt
    have he := L1 (a t) (a (t-1)) x 2 (hpos t) (hpos (t-1))
      (by omega) (by omega) (hc t ht htn) hcop hr
    have hex : ∃ j : ℕ, a j = x := by
      rcases he with h | h
      · exact ⟨t, h.1⟩
      · exact ⟨t-1, h.2⟩
    let i := Nat.find hex
    have hix : a i = x := Nat.find_spec hex
    have hin : i ≤ n := by
      rcases he with h | h
      · exact le_trans (Nat.find_min' hex h.1) htn
      · exact le_trans (Nat.find_min' hex h.2) (by omega)
    have hilt : i < n := by
      by_contra hi
      have hie : i = n := by omega
      rw [hie, hn] at hix
      omega
    have hip : 0 < i := by
      by_contra hi
      have hie : i = 0 := by omega
      rw [hie, ha] at hix
      omega
    have hfirst : ∀ j : ℕ, j < i → a j ≠ a i := by
      intro j hj hej
      exact (Nat.find_min hex hj) (hej.trans hix)
    have hi1 : 1 < a i := by simpa only [hix] using hx1
    rcases L2 a n i ha hg hc hip hilt hi1 hfirst with hl | hr'
    · exact hmem x i hx1 hip (by omega) (Or.inl ⟨hix, hl⟩)
    · have hii : i+1-1 = i := by omega
      exact hmem x (i+1) hx1 (by omega) (by omega)
        (Or.inr ⟨hr', by simpa only [hii] using hix⟩)

theorem L9 : ∀ (U : Finset ℕ) (k : ℕ), 0 < k → (∀ x : ℕ, (1 < x ∧ x < 2*k) ∨ (2*k < x ∧ x < 4*k ∧ ¬ 2 ∣ x) → x ∈ U) → 3*k-2 ≤ U.card := by
  intro U k hk hU
  let D := (Finset.range (2*k-2)).image (fun r => r+2)
  let A := (Finset.range k).image (fun r => 2*k+2*r+1)
  have hf : Function.Injective (fun r : ℕ => r+2) := by
    intro r s h
    change r+2 = s+2 at h
    omega
  have hg : Function.Injective (fun r : ℕ => 2*k+2*r+1) := by
    intro r s h
    change 2*k+2*r+1 = 2*k+2*s+1 at h
    omega
  have hD : ∀ x ∈ D, 1 < x ∧ x < 2*k := by
    intro x hx
    change x ∈ (Finset.range (2*k-2)).image (fun r => r+2) at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hr
    exact ⟨by omega, by omega⟩
  have hA : ∀ x ∈ A, 2*k < x ∧ x < 4*k ∧ ¬ 2 ∣ x := by
    intro x hx
    change x ∈ (Finset.range k).image (fun r => 2*k+2*r+1) at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hr
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨q, hq⟩
    omega
  have hdisj : Disjoint D A := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hlt := (hD x hx).2
    have hgt := (hA x hy).1
    omega
  have hsub : D ∪ A ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hU x (Or.inl (hD x hx))
    · exact hU x (Or.inr (hA x hx))
  have hcD : D.card = 2*k-2 := by
    dsimp only [D]
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hcA : A.card = k := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hg, Finset.card_range]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcD, hcA] at hcard
  omega

theorem L10 : ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 → (∀ t : ℕ, 0 < t → 0 < a t ∧ OMA.S_oeis_a067992.Admissible a t (a t) ∧ ∀ m : ℕ, 0 < m → m < a t → ¬ OMA.S_oeis_a067992.Admissible a t m) → (∀ t : ℕ, 0 < t → t ≤ n → Nat.Coprime (a t) (a (t-1))) → a n = 2 → ¬ 4 ∣ a (n+1) := by
  intro a n h0 hg hc hn hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < a (n+1) := (hg (n+1) (by omega)).1
  have hkpos : 0 < k := by omega
  let D := ((Finset.range n).filter (fun i => a i = 1 ∧ 1 < a (i+1))).image (fun i => a (i+1))
  let A := ((Finset.range n).filter (fun i => 1 < a i ∧ a (i+1) = 1)).image (fun i => a i)
  have h8 :
      (∀ i : ℕ, i < n → a i = 1 → a (i+1) < 2*k) ∧
      (∀ x : ℕ, (1 < x ∧ x < 2*k) ∨
        (2*k < x ∧ x < 4*k ∧ ¬ 2 ∣ x) → x ∈ D ∪ A) :=
    L8 a n k h0 hg hc hn hkpos hk
  obtain ⟨hDepart, hCover⟩ := h8
  have hOdd : 2 * (D.filter (fun x => ¬ 2 ∣ x)).card ≤ k :=
    L6 a n k h0 hg hc hn hkpos hDepart
  have hUpper : 2 * D.card ≤ 3*k-2 :=
    L7 a n k hkpos hDepart hOdd
  have hLower : 3*k-2 ≤ (D ∪ A).card :=
    L9 (D ∪ A) k hkpos hCover
  have hUnion : (D ∪ A).card ≤ D.card + A.card := by
    apply Finset.card_union_le
  have hCards : D.card = A.card + 1 :=
    L5 a n h0 hg hn
  omega

theorem OMA.solution : OMA.R_oeis_a067992_R2.H1 := by
  intro a n ha hg hp hn
  exact L10 a n ha hg hp hn
