import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

/-! Wilf's inequality for numerical semigroups of embedding dimension at most 3
(Fröberg–Gottlieb–Häggkvist 1987, Theorem 20). -/

open AddSubmonoid WilfNumericalSemigroupConjecture

private def minimalAtoms (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma atom_induction {S : AddSubmonoid ℕ} {P : ℕ → Prop}
    (hzero : P 0) (hatom : ∀ x ∈ minimalAtoms S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact hzero
    · by_cases hdec : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
      · obtain ⟨u, v, hu, hv, hus, hvs, rfl⟩ := hdec
        exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
      · exact hatom x ⟨hxpos, hx, hdec⟩

private lemma nsmul_mem_nat {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa [nsmul_eq_mul] using S.nsmul_mem ha k

private def isPeak (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma conductor_le_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, isPeak S f → f ∈ P) :
    S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let G := (Finset.range S.conductor).filter (· ∉ S)
  have hlt_cond : ∀ x : ℕ, x ∉ S → x < S.conductor :=
    fun x hx => lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hsub : G ⊆ (P ×ˢ A).image fun pa => pa.1 - pa.2 := by
    intro g hg
    have hg_mem := Finset.mem_filter.mp hg
    have hg_not : g ∉ S := hg_mem.2
    let C := (Finset.range (S.conductor + 1)).filter fun s => s ∈ S ∧ g + s ∉ S
    have h0C : 0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), S.zero_mem, by simpa using hg_not⟩
    let m := C.max' ⟨0, h0C⟩
    have hm_prop := (Finset.mem_filter.mp (C.max'_mem ⟨0, h0C⟩)).2
    have hmS : m ∈ S := hm_prop.1
    have hgm_not : g + m ∉ S := hm_prop.2
    have hgm_lt : g + m < S.conductor := hlt_cond (g + m) hgm_not
    have hpeak : isPeak S (g + m) := by
      refine ⟨hgm_not, fun s hs hspos => ?_⟩
      by_contra hbad
      have hlt' : g + (m + s) < S.conductor := by
        rw [← Nat.add_assoc]
        exact hlt_cond _ hbad
      have hmsC : m + s ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), S.add_mem hmS hs, by rwa [← Nat.add_assoc]⟩
      have hle := C.le_max' (m + s) hmsC
      omega
    have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmS⟩
    exact Finset.mem_image.mpr ⟨(g + m, m), Finset.mem_product.mpr ⟨hP _ hpeak, hmA⟩, by omega⟩
  have hG_le : G.card ≤ P.card * A.card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product P A).le)
  have hsum : A.card + G.card = S.conductor := by
    simpa [A, G] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]
  omega

private lemma coeff_first_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (heq : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_mul] at heq
    have hf_eq : f = k * a + z := by omega
    exact absurd (hf_eq ▸ S.add_mem (nsmul_mem_nat ha k) hz) hf

private def isCorner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)

private def isNotch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma corner_finset_card_le_two (D : ℕ → ℕ → Prop)
    (hdown : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (hnotch_uniq : ∀ {i j k l}, isNotch D i j → isNotch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, isCorner D i j → (i, j) ∈ T := by
  classical
  have hcol : ∀ {i j l}, isCorner D i j → isCorner D i l → j = l := by
    intro i j l hij hil
    exact le_antisymm
      (not_lt.mp fun hlt => hil.2.2 (hdown le_rfl hlt hij.1))
      (not_lt.mp fun hlt => hij.2.2 (hdown le_rfl hlt hil.1))
  have hstep : ∀ {i j k l}, isCorner D i j → isCorner D k l → i < k → ∃ u, isNotch D i u := by
    intro i j k l hij hkl hik
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, hij.2.1⟩
    let u₀ := Nat.find hex
    have hu₀ : ¬ D (i + 1) u₀ := Nat.find_spec hex
    have hu₀_pos : 0 < u₀ :=
      Nat.pos_of_ne_zero fun h0 => hu₀ (h0 ▸ hdown hik (Nat.zero_le _) hkl.1)
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hu₀_pos.ne'
    have hDu : D (i + 1) u := of_not_not (Nat.find_min hex (by omega))
    have hju : u + 1 ≤ j := by
      have := Nat.find_min' hex hij.2.1
      omega
    refine ⟨u, by simpa [hu] using hu₀, hdown le_rfl hju hij.1, hDu⟩
  by_cases hex : ∃ i j, isCorner D i j
  · let i₀ := Nat.find hex
    obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
    have hmin : ∀ {k l}, isCorner D k l → i₀ ≤ k := fun hk => Nat.find_min' hex ⟨_, hk⟩
    by_cases hnext : ∃ k l, i₀ < k ∧ isCorner D k l
    · obtain ⟨k, l, hik, hkl⟩ := hnext
      obtain ⟨u₀, hu₀⟩ := hstep hj₀ hkl hik
      have hmax : ∀ {s w}, isCorner D s w → s ≤ k := by
        intro s w hsw
        by_contra hks
        obtain ⟨u₁, hu₁⟩ := hstep hkl hsw (not_le.mp hks)
        exact hik.ne (hnotch_uniq hu₀ hu₁)
      refine ⟨{(i₀, j₀), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hsw => ?_⟩
      by_cases hsi : s = i₀
      · subst s
        simp [hcol hj₀ hsw]
      · have his : i₀ < s := lt_of_le_of_ne (hmin hsw) (Ne.symm hsi)
        have hsk : s = k := by
          by_contra hsk'
          have hlt : s < k := lt_of_le_of_ne (hmax hsw) hsk'
          obtain ⟨u₁, hu₁⟩ := hstep hsw hkl hlt
          exact his.ne (hnotch_uniq hu₀ hu₁)
        subst s
        simp [hcol hkl hsw]
    · refine ⟨{(i₀, j₀)}, by simp, fun s w hsw => ?_⟩
      have hsi : s = i₀ := by
        by_contra hne
        exact hnext ⟨s, w, lt_of_le_of_ne (hmin hsw) (Ne.symm hne), hsw⟩
      subst s
      simp [hcol hj₀ hsw]
  · exact ⟨∅, by simp, fun i j hij => False.elim (hex ⟨i, j, hij⟩)⟩

private def stdPair (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma stdPair_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : stdPair a b c k l) : stdPair a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, heq, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma stdPair_notch_unique {a b c i j k l : ℕ}
    (h : isNotch (stdPair a b c) i j) (h' : isNotch (stdPair a b c) k l) : i = k := by
  classical
  have hmult : ∀ {x y : ℕ}, isNotch (stdPair a b c) x y →
      ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    intro x y hn
    obtain ⟨t, u, v, heq, ht⟩ := Classical.not_not.mp hn.1
    cases u with
    | succ u =>
      exact False.elim (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at heq ⊢; omega, by omega⟩)
    | zero =>
      cases v with
      | zero => exact ⟨t, by simpa using heq⟩
      | succ v =>
        exact False.elim (hn.2.2 ⟨t, 0, v,
          by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at heq ⊢; omega, by omega⟩)
  have hnotlt : ∀ {x y z w : ℕ}, isNotch (stdPair a b c) x y →
      isNotch (stdPair a b c) z w → x < z → False := by
    intro x y z w hx hz hxz
    have hwy : w < y := by
      by_contra! hle
      exact hx.1 (stdPair_down (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := hmult hx
    obtain ⟨s, hs⟩ := hmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs
      rw [hq] at ht
      simp only [Nat.add_mul, Nat.one_mul] at ht hs
      omega
    have hpb := stdPair_down (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := stdPair_down (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
      rw [Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega,
        Or.inl (by omega)⟩
  exact le_antisymm (not_lt.mp (hnotlt h' h)) (not_lt.mp (hnotlt h h'))

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H3 := by
  classical
  intro S hS _ _ he
  change (minimalAtoms S).ncard ≤ 3 at he
  change S.conductor ≤ (minimalAtoms S).ncard * sporadicCount S
  have hfin : (minimalAtoms S).Finite := by
    refine (Set.finite_Iio (2 * S.conductor + 2)).subset fun x hx => Set.mem_Iio.mpr ?_
    by_contra! hle
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  have hne : (minimalAtoms S).ncard ≠ 0 := by
    intro h0
    have hempty := (Set.ncard_eq_zero hfin).mp h0
    have hzero : S.conductor + 1 = 0 := atom_induction (P := (· = 0)) rfl
      (fun _ hx => by simp [hempty] at hx) (fun _ _ hu hv => by omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (minimalAtoms S).ncard = 1 ∨ (minimalAtoms S).ncard = 2 ∨
      (minimalAtoms S).ncard = 3 by omega) with h | h | h <;> rw [h]
  · obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp h
    have ha : a ∈ minimalAtoms S := by simp [ha_eq]
    have hdiv : ∀ x ∈ S, a ∣ x := atom_induction (dvd_zero a)
      (fun t ht => by
        have hta : t = a := by simpa [ha_eq] using ht
        exact hta ▸ dvd_refl a)
      (fun _ _ => dvd_add)
    simpa using conductor_le_peaks hS ∅ fun f hf => by
      exfalso
      obtain ⟨k, hk⟩ := Nat.dvd_add_self_right.mp (hdiv _ (hf.2 a ha.2.1 ha.1))
      have hfk : f = k * a := by rw [hk, mul_comm]
      exact hf.1 (hfk ▸ nsmul_mem_nat ha.2.1 k)
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.mp h
    have ha : a ∈ minimalAtoms S := by simp [hab]
    have hb : b ∈ minimalAtoms S := by simp [hab]
    have hgen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := by
      refine atom_induction ⟨0, 0, by simp⟩ ?_ ?_
      · intro x hx
        rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      · rintro _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩
        exact ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    have hrep : ∀ x, isPeak S x → ∃ i, x + a = i * b := by
      intro x hx
      obtain ⟨k, i, heq⟩ := hgen _ (hx.2 _ ha.2.1 ha.1)
      have hk0 := coeff_first_zero hx.1 ha.2.1 (nsmul_mem_nat hb.2.1 i) heq
      exact ⟨i, by simpa [hk0] using heq⟩
    have huniq : ∀ {x y}, isPeak S x → isPeak S y → x ≤ y := by
      intro x y hx hy
      obtain ⟨i, hi⟩ := hrep x hx
      obtain ⟨j, hj⟩ := hrep y hy
      by_contra! hlt
      have hji : j ≤ i := not_lt.mp fun hij => by
        have := Nat.mul_le_mul_right b hij.le
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [Nat.add_mul] at hi
      have hxd : x = y + d * b := by omega
      exact hx.1 (hxd ▸ hy.2 (d * b) (nsmul_mem_nat hb.2.1 d) (by omega))
    simpa using conductor_le_peaks hS {sInf {x | isPeak S x}} fun g hg =>
      Finset.mem_singleton.mpr (le_antisymm
        (huniq hg (Nat.sInf_mem (s := {x | isPeak S x}) ⟨g, hg⟩))
        (Nat.sInf_le hg))
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.mp h
    have ha : a ∈ minimalAtoms S := by simp [habc]
    have hb : b ∈ minimalAtoms S := by simp [habc]
    have hc : c ∈ minimalAtoms S := by simp [habc]
    have hgen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := by
      refine atom_induction ⟨0, 0, 0, by simp⟩ ?_ ?_
      · intro x hx
        rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, by simp⟩
        · exact ⟨0, 0, 1, by simp⟩
      · rintro _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩
        exact ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    obtain ⟨T, hTcard, hT⟩ := corner_finset_card_le_two (stdPair a b c) stdPair_down stdPair_notch_unique
    let val : ℕ × ℕ → ℕ := fun p => p.1 * b + p.2 * c - a
    have hpk := conductor_le_peaks hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, heq⟩ := hgen _ (hf.2 _ ha.2.1 ha.1)
        rw [Nat.add_assoc] at heq
        have hk0 := coeff_first_zero hf.1 ha.2.1
          (S.add_mem (nsmul_mem_nat hb.2.1 i) (nsmul_mem_nat hc.2.1 j)) heq
        exact ⟨i, j, by simpa [hk0] using heq⟩
      let i := Nat.find hex
      obtain ⟨j, heq⟩ := Nat.find_spec hex
      change f + a = i * b + j * c at heq
      have hbad : ∀ x ∈ minimalAtoms S, ∀ p q, p * b + q * c = f + a + x → ¬ stdPair a b c p q := by
        intro x hx p q hsum hstd
        obtain ⟨t, u, v, eqn⟩ := hgen _ (hf.2 _ hx.2.1 hx.1)
        exact hstd ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩
      have hcor : isCorner (stdPair a b c) i j := by
        refine ⟨?_, hbad b hb _ _ (by simp only [Nat.succ_mul]; omega),
          hbad c hc _ _ (by simp only [Nat.succ_mul]; omega)⟩
        rintro ⟨t, u, v, eqn, ht⟩
        rw [Nat.add_assoc] at eqn
        have ht0 := coeff_first_zero hf.1 ha.2.1
          (S.add_mem (nsmul_mem_nat hb.2.1 u) (nsmul_mem_nat hc.2.1 v)) (heq.trans eqn)
        have hmin := Nat.find_min' hex ⟨v, by simpa [ht0] using heq.trans eqn⟩
        omega
      exact Finset.mem_image.mpr ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    have hcard_img : (T.image val).card + 1 ≤ 3 := by
      have hci : (T.image val).card ≤ T.card := Finset.card_image_le
      omega
    exact hpk.trans (Nat.mul_le_mul_right _ hcard_img)
