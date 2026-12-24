import OMAStatements.S_mo_191790

namespace OMA_Proof_191790

open OMA.S_mo_191790

private lemma inSemigroup_add_a {a b c s : ℕ} (hs : InSemigroup a b c s) :
    InSemigroup a b c (s + a) := by
  rcases hs with ⟨i, j, k, rfl⟩
  exact ⟨i + 1, j, k, by ring⟩

private lemma inSemigroup_add_mul_a {a b c s : ℕ} (hs : InSemigroup a b c s) (q : ℕ) :
    InSemigroup a b c (s + q * a) := by
  rcases hs with ⟨i, j, k, rfl⟩
  exact ⟨i + q, j, k, by ring⟩

private lemma inSemigroup_mod_exists {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) (r : Fin a) :
    ∃ s : ℕ, InSemigroup a b c s ∧ s % a = r.val := by
  have h1 : (Nat.gcd a b : ℤ) * Nat.gcdA (Nat.gcd a b) c +
      (c : ℤ) * Nat.gcdB (Nat.gcd a b) c = 1 := by
    have := Nat.gcd_eq_gcd_ab (Nat.gcd a b) c
    rw [hgcd] at this
    exact this.symm
  have h2 : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = (Nat.gcd a b : ℤ) :=
    (Nat.gcd_eq_gcd_ab a b).symm
  set x : ℤ := Nat.gcdA (Nat.gcd a b) c
  set y : ℤ := Nat.gcdB (Nat.gcd a b) c
  set u : ℤ := Nat.gcdA a b
  set v : ℤ := Nat.gcdB a b
  have hcomb : (a : ℤ) * (u * x) + (b : ℤ) * (v * x) + (c : ℤ) * y = 1 := by
    have : ((a : ℤ) * u + (b : ℤ) * v) * x + (c : ℤ) * y = 1 := by rw [h2]; exact h1
    linarith
  have haZ : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  set j₀ : ℕ := ((v * x) % (a : ℤ)).toNat
  set k₀ : ℕ := (y % (a : ℤ)).toNat
  have hj₀ : (j₀ : ℤ) = (v * x) % (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt haZ))
  have hk₀ : (k₀ : ℤ) = y % (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt haZ))
  have hmod1 : ((j₀ * b + k₀ * c : ℕ) : ℤ) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
    have hdiv : (a : ℤ) ∣ (((j₀ * b + k₀ * c : ℕ) : ℤ) - 1) := by
      have h1' : (a : ℤ) ∣ ((j₀ : ℤ) - v * x) := by
        rw [hj₀]
        refine ⟨-((v * x) / (a : ℤ)), ?_⟩
        have := Int.mul_ediv_add_emod (v * x) (a : ℤ)
        linarith
      have h2' : (a : ℤ) ∣ ((k₀ : ℤ) - y) := by
        rw [hk₀]
        refine ⟨-(y / (a : ℤ)), ?_⟩
        have := Int.mul_ediv_add_emod y (a : ℤ)
        linarith
      rcases h1' with ⟨q1, hq1⟩
      rcases h2' with ⟨q2, hq2⟩
      refine ⟨q1 * (b : ℤ) + q2 * (c : ℤ) - u * x, ?_⟩
      push_cast
      linear_combination hq1 * (b : ℤ) + hq2 * (c : ℤ) + hcomb
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
  refine ⟨r.val * (j₀ * b + k₀ * c), ⟨0, r.val * j₀, r.val * k₀, by ring⟩, ?_⟩
  have hZ : ((r.val * (j₀ * b + k₀ * c) : ℕ) : ℤ) % (a : ℤ) = (r.val : ℤ) := by
    rw [Nat.cast_mul, Int.mul_emod, hmod1, ← Int.mul_emod, mul_one,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)]
  have hnat : ((r.val * (j₀ * b + k₀ * c) % a : ℕ) : ℤ) = (r.val : ℤ) := by
    rw [Int.natCast_emod]
    exact hZ
  exact Int.ofNat.inj hnat

private noncomputable def ordSet (a b c s : ℕ) : Set ℕ :=
  {m : ℕ | ∃ i j k : ℕ, i * a + j * b + k * c = s ∧ i + j + k = m}

private lemma ordSet_bddAbove {a b c s : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    BddAbove (ordSet a b c s) := by
  refine ⟨s / a, ?_⟩
  rintro m ⟨i, j, k, hsum, rfl⟩
  have hle : (i + j + k) * a ≤ s := by
    calc (i + j + k) * a = i * a + j * a + k * a := by ring
      _ ≤ i * a + j * b + k * c := by
        have h1 : j * a ≤ j * b := Nat.mul_le_mul_left j (le_of_lt hab)
        have h2 : k * a ≤ k * c := Nat.mul_le_mul_left k (le_of_lt (lt_trans hab hbc))
        omega
      _ = s := hsum
  exact (Nat.le_div_iff_mul_le ha).mpr hle

private noncomputable def ord (a b c s : ℕ) : ℕ :=
  sSup (ordSet a b c s)

private lemma ord_le_div {a b c s : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : InSemigroup a b c s) : ord a b c s ≤ s / a := by
  rcases hs with ⟨i, j, k, hsum⟩
  have hne : (ordSet a b c s).Nonempty := ⟨i + j + k, i, j, k, hsum, rfl⟩
  exact csSup_le hne (fun m hm => by
    rcases hm with ⟨i', j', k', hsum', rfl⟩
    have hle : (i' + j' + k') * a ≤ s := by
      calc (i' + j' + k') * a = i' * a + j' * a + k' * a := by ring
        _ ≤ i' * a + j' * b + k' * c := by
          have h1 : j' * a ≤ j' * b := Nat.mul_le_mul_left j' (le_of_lt hab)
          have h2 : k' * a ≤ k' * c := Nat.mul_le_mul_left k' (le_of_lt (lt_trans hab hbc))
          omega
        _ = s := hsum'
    exact (Nat.le_div_iff_mul_le ha).mpr hle)

private lemma ord_mem {a b c s : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : InSemigroup a b c s) : ord a b c s ∈ ordSet a b c s := by
  rcases hs with ⟨i, j, k, hsum⟩
  exact Nat.sSup_mem ⟨i + j + k, i, j, k, hsum, rfl⟩ (ordSet_bddAbove ha hab hbc)

private lemma ord_add_a_ge {a b c s : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : InSemigroup a b c s) : ord a b c s + 1 ≤ ord a b c (s + a) := by
  rcases ord_mem ha hab hbc hs with ⟨i, j, k, hsum, hord⟩
  have hmem : ord a b c s + 1 ∈ ordSet a b c (s + a) :=
    ⟨i + 1, j, k, by rw [← hsum]; ring, by omega⟩
  exact le_csSup (ordSet_bddAbove ha hab hbc) hmem

private lemma not_inMaxIdealPow_iff_ord_le {a b c n s : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : InSemigroup a b c s) : ¬ InMaxIdealPow a b c n s ↔ ord a b c s ≤ n := by
  constructor
  · intro hnot
    rcases ord_mem ha hab hbc hs with ⟨i, j, k, hsum, hord⟩
    by_contra hlt
    push_neg at hlt
    exact hnot ⟨i, j, k, hsum, by omega⟩
  · intro hle ⟨i, j, k, hsum, hge⟩
    have hmem : i + j + k ∈ ordSet a b c s := ⟨i, j, k, hsum, rfl⟩
    have hle' : i + j + k ≤ ord a b c s := le_csSup (ordSet_bddAbove ha hab hbc) hmem
    omega

private lemma monotone_bdd_stabilizes {f : ℕ → ℕ} (hmono : Monotone f) {B : ℕ}
    (hbdd : ∀ q, f q ≤ B) : ∃ Q C : ℕ, (∀ q, f q ≤ C) ∧ (∀ q, Q ≤ q → f q = C) := by
  have hbdd' : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨q, rfl⟩; exact hbdd q⟩
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  set C := sSup (Set.range f)
  have hCmem : C ∈ Set.range f := Nat.sSup_mem hne hbdd'
  rcases hCmem with ⟨Q, hQ⟩
  refine ⟨Q, C, fun q => le_csSup hbdd' ⟨q, rfl⟩, fun q hq => ?_⟩
  exact le_antisymm (le_csSup hbdd' ⟨q, rfl⟩) (hQ ▸ hmono hq)

end OMA_Proof_191790

theorem OMA.solution : type_of% @OMA.S_mo_191790.main := by
  classical
  intro a b c ha hab hbc hgcd
  let apery : Fin a → ℕ := fun r =>
    Nat.find (OMA_Proof_191790.inSemigroup_mod_exists ha hgcd r)
  have hapery_mem : ∀ r : Fin a, OMA.S_mo_191790.InSemigroup a b c (apery r) :=
    fun r => (Nat.find_spec (OMA_Proof_191790.inSemigroup_mod_exists ha hgcd r)).1
  have hapery_mod : ∀ r : Fin a, apery r % a = r.val :=
    fun r => (Nat.find_spec (OMA_Proof_191790.inSemigroup_mod_exists ha hgcd r)).2
  have hapery_min : ∀ (r : Fin a) (s : ℕ), OMA.S_mo_191790.InSemigroup a b c s →
      s % a = r.val → apery r ≤ s :=
    fun r s hs hmod => Nat.find_min' _ ⟨hs, hmod⟩
  let diff : Fin a → ℕ → ℕ := fun r q =>
    OMA_Proof_191790.ord a b c (apery r + q * a) - q
  have hord_ge : ∀ (r : Fin a) (q : ℕ),
      q ≤ OMA_Proof_191790.ord a b c (apery r + q * a) := by
    intro r q
    induction q with
    | zero => exact Nat.zero_le _
    | succ q ih =>
      have hstep := OMA_Proof_191790.ord_add_a_ge ha hab hbc
        (OMA_Proof_191790.inSemigroup_add_mul_a (hapery_mem r) q)
      have heq : apery r + (q + 1) * a = apery r + q * a + a := by ring
      rw [heq]
      omega
  have hdiff_mono : ∀ r : Fin a, Monotone (diff r) := by
    intro r
    refine monotone_nat_of_le_succ fun q => ?_
    have hstep := OMA_Proof_191790.ord_add_a_ge ha hab hbc
      (OMA_Proof_191790.inSemigroup_add_mul_a (hapery_mem r) q)
    have heq : apery r + (q + 1) * a = apery r + q * a + a := by ring
    dsimp [diff]
    rw [heq]
    omega
  have hdiff_bdd : ∀ (r : Fin a) (q : ℕ), diff r q ≤ apery r / a := by
    intro r q
    have hle := OMA_Proof_191790.ord_le_div ha hab hbc
      (OMA_Proof_191790.inSemigroup_add_mul_a (hapery_mem r) q)
    have hle' : OMA_Proof_191790.ord a b c (apery r + q * a) ≤ apery r / a + q :=
      (Nat.add_mul_div_right (apery r) q ha) ▸ hle
    exact Nat.sub_le_of_le_add hle'
  have hstab : ∀ r : Fin a, ∃ Q C : ℕ,
      (∀ q, diff r q ≤ C) ∧ (∀ q, Q ≤ q → diff r q = C) :=
    fun r => OMA_Proof_191790.monotone_bdd_stabilizes (hdiff_mono r) (hdiff_bdd r)
  choose Q C hC_le hC_eq using hstab
  refine ⟨Finset.univ.sup (fun r : Fin a => Q r + C r), ∑ r : Fin a, C r, ?_⟩
  intro n hn
  let piece : Fin a → Set ℕ := fun r =>
    {s : ℕ | s ∈ OMA.S_mo_191790.hilbertSet a b c n ∧ s % a = r.val}
  have hpiece_eq : ∀ r : Fin a,
      piece r = (fun q : ℕ => apery r + q * a) '' (Finset.range (n + 1 - C r) : Set ℕ) := by
    intro r
    have hNr : Q r + C r ≤ n :=
      le_trans (Finset.le_sup (f := fun r : Fin a => Q r + C r) (Finset.mem_univ r)) hn
    ext s
    constructor
    · rintro ⟨⟨hs, hnot⟩, hmod⟩
      have hge : apery r ≤ s := hapery_min r s hs hmod
      have hdvd : a ∣ (s - apery r) := by
        have h1 : s % a = apery r % a := by rw [hmod, hapery_mod r]
        exact (Nat.modEq_iff_dvd' hge).mp h1.symm
      rcases hdvd with ⟨q, hq⟩
      have hs_eq : s = apery r + q * a := by rw [mul_comm] at hq; omega
      refine ⟨q, ?_, hs_eq.symm⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      have hord_le : OMA_Proof_191790.ord a b c (apery r + q * a) ≤ n := by
        rw [← hs_eq]
        exact (OMA_Proof_191790.not_inMaxIdealPow_iff_ord_le ha hab hbc hs).mp hnot
      by_cases hqQ : q < Q r
      · omega
      · push_neg at hqQ
        have hdiff_eq := hC_eq r q hqQ
        have hge' := hord_ge r q
        dsimp [diff] at hdiff_eq
        omega
    · rintro ⟨q, hq, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hq
      have hs : OMA.S_mo_191790.InSemigroup a b c (apery r + q * a) :=
        OMA_Proof_191790.inSemigroup_add_mul_a (hapery_mem r) q
      refine ⟨⟨hs, ?_⟩, ?_⟩
      · rw [OMA_Proof_191790.not_inMaxIdealPow_iff_ord_le ha hab hbc hs]
        have hle := hC_le r q
        have hge' := hord_ge r q
        dsimp [diff] at hle
        omega
      · rw [Nat.add_mul_mod_self_right, hapery_mod r]
  let pieceFin : Fin a → Finset ℕ := fun r =>
    (Finset.range (n + 1 - C r)).image (fun q => apery r + q * a)
  have hpiece_coe : ∀ r : Fin a, (pieceFin r : Set ℕ) = piece r := by
    intro r
    rw [hpiece_eq r]
    simp [pieceFin]
  have hhilb_eq : OMA.S_mo_191790.hilbertSet a b c n =
      ((Finset.univ.biUnion pieceFin : Finset ℕ) : Set ℕ) := by
    ext s
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ,
      exists_true_left, hpiece_coe, piece, Set.mem_ofPred_eq]
    constructor
    · intro hs
      exact ⟨⟨s % a, Nat.mod_lt s ha⟩, hs, rfl⟩
    · rintro ⟨r, hs, _⟩
      exact hs
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a)) : Set (Fin a)) pieceFin := by
    intro r₁ _ r₂ _ hne
    change Disjoint (pieceFin r₁) (pieceFin r₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 : s ∈ piece r₁ := by rw [← hpiece_coe]; exact hs₁
    have h2 : s ∈ piece r₂ := by rw [← hpiece_coe]; exact hs₂
    exact hne (Fin.ext (by rw [← h1.2, h2.2]))
  rw [hhilb_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hcard : ∀ r : Fin a, (pieceFin r).card = n + 1 - C r := by
    intro r
    have hinj : Function.Injective (fun q : ℕ => apery r + q * a) := by
      intro q₁ q₂ h
      dsimp only at h
      have : q₁ * a = q₂ * a := by omega
      exact Nat.eq_of_mul_eq_mul_right ha this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsum : (∑ r : Fin a, (pieceFin r).card) + ∑ r : Fin a, C r = ∑ _r : Fin a, (n + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcard r]
    have hNr : Q r + C r ≤ n :=
      le_trans (Finset.le_sup (f := fun r : Fin a => Q r + C r) (Finset.mem_univ r)) hn
    omega
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
