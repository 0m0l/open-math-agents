import OMAStatements.S_arxiv_2606_30287

namespace OMA.R_arxiv_2606_30287_R1
open OMA.S_arxiv_2606_30287
open Filter Topology

-- Pokrovskiy's linear bound for the Manickam–Miklós–Singhi problem.
def H1 : Prop :=
  ∀ k n : ℕ, 0 < k → 10^46 * k ≤ n → ∀ z : Fin n → ℝ, ∑ j, z j = 0 →
    (n-1).choose (k-1) ≤ ((Finset.univ.powersetCard k).filter
      (fun T : Finset (Fin n) => 0 ≤ ∑ j ∈ T, z j)).card

-- The restricted subset-sum conjecture is needed only at some arbitrarily large
-- multiples of each fixed rational slope strictly between 10^(-46) and 1/3.
def H2 : Prop :=
  ∀ a b C L : ℕ, 0 < a → 3*a < b → b < 10^46 * a → ¬ a ∣ 2*b → ∃ t : ℕ, L < t ∧
    ∀ z : Fin (b*t) → ℝ, ∑ j, z j = 0 →
      (Finset.univ.filter (fun j => 0 ≤ z j)).card ≤ C →
      (∀ j, z j < 0 → z j = -(1 / ((b*t:ℕ):ℝ))) →
      (∀ j, z j < (((a*t:ℕ):ℝ)-1) / ((b*t:ℕ):ℝ)) →
      (b*t-1).choose (a*t-1) ≤ ((Finset.univ.powersetCard (a*t)).filter
        (fun T : Finset (Fin (b*t)) => 0 ≤ ∑ j ∈ T, z j)).card

lemma colorTestMarginal {m n : ℕ} (hn : 0 < n) (T : Finset (Fin n))
    (F : (Fin m → Bool) → ℝ) :
    ∑ f : Fin m → Fin n, F (fun i => decide (f i ∈ T)) =
      (n : ℝ)^m * ∑ v : Fin m → Bool,
        (∏ i, if v i then (T.card : ℝ)/n else 1-(T.card : ℝ)/n) * F v := by
  classical
  let bit (x : Fin n) := decide (x ∈ T)
  let W (b : Bool) : ℝ := if b then (T.card : ℝ)/n else 1-(T.card : ℝ)/n
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
  have hno : Finset.univ.filter (fun x : Fin n => x ∉ T) = Tᶜ := by ext; simp
  have hyes : Finset.univ.filter (fun x : Fin n => x ∈ T) = T := by ext; simp
  have hcoord (b : Bool) :
      (∑ x : Fin n, if b = bit x then (1:ℝ) else 0) = n*W b := by
    cases b
    · simp only [bit, false_eq_decide_iff, Finset.sum_boole, hno, Finset.card_compl,
        Fintype.card_fin, Nat.cast_sub hcard, W, Bool.false_eq_true, ↓reduceIte]
      field_simp
    · simp only [bit, true_eq_decide_iff, Finset.sum_boole, hyes, W, ↓reduceIte]
      field_simp
  have hprod (v : Fin m → Bool) :
      (∑ f : Fin m → Fin n, ∏ i, if v i = bit (f i) then (1:ℝ) else 0) =
        (n : ℝ)^m * ∏ i, W (v i) := by
    rw [← Fintype.prod_sum (fun i x => if v i = bit x then (1:ℝ) else 0)]
    simp_rw [hcoord]
    simp [Finset.prod_mul_distrib]
  calc
    _ = ∑ f : Fin m → Fin n, ∑ v : Fin m → Bool,
        (∏ i, if v i = bit (f i) then (1:ℝ) else 0) * F v := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul]
      simp [bit]
    _ = ∑ v : Fin m → Bool, (∑ f : Fin m → Fin n, ∏ i,
        if v i = bit (f i) then (1:ℝ) else 0) * F v := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ = _ := by simp_rw [hprod, mul_assoc]; rw [Finset.mul_sum]

lemma colorMarginal {m n k : ℕ} (hn : 0 < n) (w : Fin m → ℝ) (T : Finset (Fin n))
    (hT : T.card = k) :
    (∑ f : Fin m → Fin n, if (k:ℝ)/n ≤ ∑ i, w i * (if f i ∈ T then 1 else 0)
      then (1:ℝ) else 0) = (n:ℝ)^m * probAboveMean m w ((k:ℝ)/n) := by
  classical
  simpa [hT, probAboveMean] using colorTestMarginal hn T (fun v : Fin m → Bool =>
    if (k:ℝ)/n ≤ ∑ i, w i*(if v i then 1 else 0) then (1:ℝ) else 0)

lemma colorRowsLowerBound {m n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (w : Fin m → ℝ)
    (h : ∀ f : Fin m → Fin n,
      (k:ℝ)/n * ((Finset.univ.powersetCard k : Finset (Finset (Fin n))).card : ℝ) ≤
      ∑ T ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin n))),
        if (k:ℝ)/n ≤ ∑ i, w i*(if f i ∈ T then 1 else 0) then (1:ℝ) else 0) :
    (k:ℝ)/n ≤ probAboveMean m w ((k:ℝ)/n) := by
  classical
  let S := (Finset.univ.powersetCard k : Finset (Finset (Fin n)))
  let test (f : Fin m → Fin n) (T : Finset (Fin n)) : ℝ :=
    if (k:ℝ)/n ≤ ∑ i, w i*(if f i ∈ T then 1 else 0) then 1 else 0
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin n))) (fun f _ => h f)
  change ∑ _f : Fin m → Fin n, ((k:ℝ)/n*S.card) ≤ ∑ f : Fin m → Fin n, ∑ T ∈ S, test f T at hsum
  rw [Finset.sum_comm] at hsum
  have hval : ∀ T ∈ S, (∑ f : Fin m → Fin n, test f T) = (n:ℝ)^m * probAboveMean m w ((k:ℝ)/n) := by
    intro T hT
    exact colorMarginal hn w T (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_congr rfl hval] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hsum
  have hsc : 0 < S.card := by simpa [S] using Nat.choose_pos hk
  have hp : 0 < (n:ℝ)^m * S.card := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hsum

lemma bernoulli_group_rows {m n : ℕ} (w : Fin m → ℝ) (f : Fin m → Fin n)
    (hpos : ∀ i, 0 < w i) (hw : ∑ i, w i = 1)
    (hmin : ∀ i, 1 / (n : ℝ) ≤ w i) :
    ∃ row : Fin n → ℝ,
      (∑ j, row j = 1) ∧ (∀ j, 0 ≤ row j) ∧
      (∀ j, row j = 0 ∨ 1 / (n : ℝ) ≤ row j) ∧
      (Finset.univ.filter (fun j => 0 < row j)).card ≤ m ∧
      ∀ T : Finset (Fin n), ∑ j ∈ T, row j =
        ∑ i, w i * (if f i ∈ T then 1 else 0) := by
  classical
  let row (j : Fin n) : ℝ := ∑ i, if f i = j then w i else 0
  have hselect (T : Finset (Fin n)) : ∑ j ∈ T, row j =
      ∑ i, w i * (if f i ∈ T then 1 else 0) := by
    unfold row
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_ite_eq, mul_ite]
  have hzero (j : Fin n) (h : ∀ i, f i ≠ j) : row j = 0 := by
    simp [row, h]
  have hnonnegative (i : Fin m) (j : Fin n) :
      0 ≤ (if f i = j then w i else 0) := by split <;> positivity [hpos i]
  refine ⟨row, ?_, ?_, ?_, ?_, hselect⟩
  · simpa using (hselect Finset.univ).trans (by simpa using hw)
  · intro j
    exact Finset.sum_nonneg (fun i _ => hnonnegative i j)
  · intro j
    by_cases hit : ∃ i, f i = j
    · obtain ⟨i, hi⟩ := hit
      right
      apply le_trans (hmin i)
      simpa only [hi, if_pos] using
        (Finset.single_le_sum (f := fun t => if f t = j then w t else 0)
          (fun t _ => hnonnegative t j) (Finset.mem_univ i))
    · exact Or.inl (hzero j (by simpa using hit))
  · have hsubset : Finset.univ.filter (fun j => 0 < row j) ⊆ Finset.univ.image f := by
      intro j hj
      by_contra miss
      have hj0 : row j = 0 := hzero j (by simpa using miss)
      simpa [hj0] using (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hsubset).trans (by simpa using
      (Finset.card_image_le (f := f) (s := Finset.univ)))

lemma bernoulli_slice_normalize {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (P : Finset (Fin n) → Prop) [DecidablePred P]
    (h : (n - 1).choose (k - 1) ≤ ((Finset.univ.powersetCard k).filter P).card) :
    (k : ℝ) / n * (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card ≤
      ∑ T ∈ Finset.univ.powersetCard k, (if P T then 1 else 0 : ℝ) := by
  have hn : 0 < n := hk.trans_le hkn
  have hbin : n * (n - 1).choose (k - 1) = n.choose k * k := by
    simpa only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk]
      using Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have hid : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * k := by
    exact_mod_cast hbin
  rw [Finset.sum_boole, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine le_trans (b := ((n - 1).choose (k - 1) : ℝ)) ?_ (by exact_mod_cast h)
  apply le_of_eq
  field_simp
  linarith

lemma many_subsets_through_large {k n : ℕ} (hk : 0 < k) (z : Fin n → ℝ)
    (hlow : ∀ j, -(1/(n:ℝ)) ≤ z j) {i : Fin n} (hbig : ((k:ℝ)-1)/n ≤ z i) :
    (n-1).choose (k-1) ≤ ((Finset.univ.powersetCard k).filter
      (fun T : Finset (Fin n) => 0 ≤ ∑ j ∈ T, z j)).card := by
  classical
  have hstar := Finset.card_filter_powersetCard_subset ({i} : Finset (Fin n)) Finset.univ k
    (Finset.subset_univ _) (by simp only [Finset.card_singleton]; omega)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hstar
  rw [← hstar]
  apply Finset.card_le_card
  intro T hT
  obtain ⟨hsize,hcontain⟩ := Finset.mem_filter.mp hT
  obtain ⟨_,hcard⟩ := Finset.mem_powersetCard.mp hsize
  have hi : i ∈ T := hcontain (Finset.mem_singleton_self i)
  refine Finset.mem_filter.mpr ⟨hsize,?_⟩
  have hs := Finset.sum_le_sum (s := T.erase i) (fun j _ => hlow j)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hcard,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hs
  rw [← Finset.add_sum_erase T z hi]
  simp only [div_eq_mul_inv, one_mul, mul_neg] at hbig hs
  linarith only [hbig,hs]

lemma extend_rational {m : ℕ} (w : Fin m → ℝ)
    (lower : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1/3 → (q : ℝ) ≤ probAboveMean m w (q : ℝ))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/3) : p ≤ probAboveMean m w p := by
  classical
  by_cases hz : p = 0
  · subst p
    dsimp only [probAboveMean]
    apply Finset.sum_nonneg
    intro v hv
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i hi
      split <;> norm_num
    · split <;> norm_num
  have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
  let weight (v : Fin m → Bool) : ℝ := ∑ i, w i * (if v i then 1 else 0)
  let frozen (s : ℝ) : ℝ := ∑ v : Fin m → Bool,
    (∏ i, if v i then s else 1-s) * (if p ≤ weight v then 1 else 0)
  have hcont : Continuous frozen := by
    apply continuous_finsetSum
    intro v _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    cases v i <;> simp <;> fun_prop
  have stable : ∀ᶠ s in 𝓝 p, ∀ v : Fin m → Bool, weight v < p → weight v < s := by
    apply eventually_all.mpr
    intro v
    by_cases h : weight v < p
    · filter_upwards [lt_mem_nhds h] with s hs using fun _ => hs
    · exact Eventually.of_forall (fun _ hp => (h hp).elim)
  by_contra! hbad
  have hfp : frozen p < p := hbad
  have near : ∀ᶠ s in 𝓝 p, frozen s < s := hcont.continuousAt.eventually_lt continuousAt_id hfp
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (stable.and near)
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn (show max 0 (p-ε) < p from max_lt hp (by linarith))
  have hq := hball (show (q : ℝ) ∈ Metric.ball p ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith : (q:ℝ)-p<0)]
    linarith [lt_of_le_of_lt (le_max_right 0 (p-ε)) hlo])
  have hfq : probAboveMean m w (q : ℝ) = frozen q := by
    apply Finset.sum_congr rfl
    intro v _
    change _ * (if (q:ℝ) ≤ weight v then 1 else 0) = _ * (if p ≤ weight v then 1 else 0)
    by_cases h : p ≤ weight v
    · rw [if_pos h, if_pos (hhi.le.trans h)]
    · rw [if_neg h, if_neg (not_le.mpr (hq.1 v (lt_of_not_ge h)))]
  have good := lower q (lt_of_le_of_lt (le_max_left 0 (p-ε)) hlo) (hhi.trans_le hp1)
  rw [hfq] at good
  exact (not_lt_of_ge good) hq.2

lemma extend_nat_fractions {m : ℕ} (w : Fin m → ℝ)
    (lower : ∀ a b : ℕ, 0 < a → 3*a < b → (a:ℝ)/b ≤ probAboveMean m w ((a:ℝ)/b))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/3) : p ≤ probAboveMean m w p := by
  apply extend_rational w _ hp0 hp1
  intro q hq hq'
  have hnum := Rat.num_pos.mpr (show 0 < q by exact_mod_cast hq)
  have ha : 0 < q.num.toNat := by omega
  have he : (q:ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  rw [he] at hq' ⊢
  apply lower _ _ ha
  have hb : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hl := (div_lt_iff₀ hb).mp hq'
  exact_mod_cast (show (3:ℝ) * q.num.toNat < q.den by linarith)

lemma positive_rational_as_fraction {q : ℚ} (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1/3) :
    ∃ a b : ℕ, 0 < a ∧ 3*a < b ∧ (q : ℝ) = (a:ℝ)/b := by
  have hnum := Rat.num_pos.mpr (show 0 < q by exact_mod_cast hq)
  have ha : 0 < q.num.toNat := by omega
  have he : (q:ℝ) = (q.num.toNat : ℝ)/q.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  refine ⟨q.num.toNat,q.den,ha,?_,he⟩
  rw [he] at hq'
  have hb : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hl := (div_lt_iff₀ hb).mp hq'
  exact_mod_cast (show (3:ℝ) * q.num.toNat < q.den by linarith)

lemma eventually_unit_error_below_weights {m b : ℕ} (hb : 0 < b) (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∃ L : ℕ, ∀ t : ℕ, L < t → 0 < b*t ∧ ∀ i, 1 / ((b*t : ℕ) : ℝ) ≤ w i := by
  obtain ⟨L,hL⟩ := exists_nat_gt (∑ i, 1 / w i)
  refine ⟨L, fun t ht => ⟨Nat.mul_pos hb (by omega), ?_⟩⟩
  intro i
  have hsum : 1/w i ≤ ∑ j, 1/w j := Finset.single_le_sum (f := fun j => 1/w j)
    (fun j _ => (one_div_pos.mpr (hw j)).le) (Finset.mem_univ i)
  have hbt : t ≤ b*t := Nat.le_mul_of_pos_left _ hb
  have hLt : L < b*t := ht.trans_le hbt
  have hbig : 1/w i ≤ ((b*t : ℕ) : ℝ) :=
    hsum.trans (hL.le.trans (by exact_mod_cast hLt.le))
  have hpos : (0:ℝ) < (b*t : ℕ) := by exact_mod_cast Nat.mul_pos hb (by omega : 0<t)
  exact (one_div_le hpos (hw i)).2 hbig

lemma pairDegreeCount {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : ι → ℝ) (b : κ → ℝ) (A : Finset ι) (B : Finset κ)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ j ∈ B, 0 < b j)
    (hc : A.card ≤ B.card) (hs : ∑ j ∈ B, b j ≤ ∑ i ∈ A, a i) :
    B.card ≤ ∑ i ∈ A, (B.filter (fun j => b j ≤ a i)).card := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨x,hx,hmax⟩ := A.exists_max_image a hA
    have hB := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hA) hc)
    obtain ⟨y,hy,hmaxB⟩ := B.exists_max_image b hB
    by_cases hxy : b y ≤ a x
    · have hall : B.filter (fun j => b j ≤ a x) = B := Finset.filter_true_of_mem
          (fun j hj => le_trans (hmaxB j hj) hxy)
      have hle := Finset.single_le_sum (s := A)
        (f := fun i => (B.filter (fun j => b j ≤ a i)).card) (fun _ _ => Nat.zero_le _) hx
      rwa [hall] at hle
    · have hn : 0 < (B.filter (fun j => b j ≤ a x)).card := by
        by_contra! h
        have hlt (j) (hj : j ∈ B) : a x < b j := by
          by_contra! h'
          have : 0 < (B.filter (fun i => b i ≤ a x)).card :=
            Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,h'⟩⟩
          omega
        have hbnd := Finset.sum_lt_sum_of_nonempty hB hlt
        have hbnd' := Finset.sum_le_sum hmax
        simp only [Finset.sum_const, nsmul_eq_mul] at hbnd hbnd'
        have hc' : (A.card:ℝ) * a x ≤ B.card * a x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ha x hx)
        linarith
      have heA := Finset.sum_erase_add (s := A) a hx
      have heB := Finset.sum_erase_add (s := B) b hy
      have hind := pairDegreeCount a b (A.erase x) (B.erase y)
        (fun i hi => ha i (Finset.mem_of_mem_erase hi))
        (fun j hj => hb j (Finset.mem_of_mem_erase hj))
        (by simp only [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem hy]; omega)
        (by linarith)
      have hcompare : (∑ i ∈ A.erase x, ((B.erase y).filter (fun j => b j ≤ a i)).card) ≤
          ∑ i ∈ A.erase x, (B.filter (fun j => b j ≤ a i)).card := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset y B))
      have hsplit := Finset.sum_erase_add (s := A) (fun i => (B.filter (fun j => b j ≤ a i)).card) hx
      rw [Finset.card_erase_of_mem hy] at hind
      omega
  · have hA0 := Finset.not_nonempty_iff_eq_empty.mp hA
    by_cases hB : B.Nonempty
    · have hbpos := Finset.sum_pos hb hB
      simp [hA0] at hs
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
termination_by A.card
decreasing_by rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr hA; omega

lemma pairSubsetCount {n : ℕ} (hn : 6 ≤ n) (z : Fin n → ℝ)
    (hsum : ∑ i, z i = 0) :
    n-1 ≤ ((Finset.univ.powersetCard 2).filter
      (fun T : Finset (Fin n) => 0 ≤ ∑ i ∈ T, z i)).card := by
  classical
  let A := Finset.univ.filter (fun i : Fin n => 0 ≤ z i)
  let B := Finset.univ.filter (fun i : Fin n => ¬ 0 ≤ z i)
  let G := (Finset.univ.powersetCard 2).filter (fun T : Finset (Fin n) => 0 ≤ ∑ i ∈ T, z i)
  change n-1 ≤ G.card
  have hA {i} (hi : i ∈ A) : 0 ≤ z i := (Finset.mem_filter.mp hi).2
  have hB {i} (hi : i ∈ B) : z i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
  have hpart : A.card+B.card=n := by
    simpa [A,B] using (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i => 0 ≤ z i)
  have hsub : A.powersetCard 2 ⊆ G := by
    intro T hT
    obtain ⟨hTA,hc⟩ := Finset.mem_powersetCard.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
      Finset.sum_nonneg (fun i hi => hA (hTA hi))⟩
  have hpp := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hpp
  by_cases hsmall : A.card ≤ B.card
  · have hz := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i => 0 ≤ z i) z
    change (∑ i ∈ A, z i) + (∑ i ∈ B, z i) = _ at hz
    have hcross := pairDegreeCount z (fun j => -z j) A B (fun _ => hA) (fun _ hi => neg_pos.mpr (hB hi)) hsmall
      (by rw [Finset.sum_neg_distrib]; linarith)
    let F (i : Fin n) := B.filter (fun j => -z j ≤ z i)
    change B.card ≤ ∑ i ∈ A, (F i).card at hcross
    have hpair {i j} (hi : i ∈ A) (hj : j ∈ F i) :
        ({i,j} : Finset (Fin n)) ∈ G \ A.powersetCard 2 := by
      obtain ⟨hj',hgood⟩ := Finset.mem_filter.mp hj
      have hne : i ≠ j := by intro hh; subst j; have := hA hi; have := hB hj'; linarith
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,by simp [hne]⟩,?_⟩,?_⟩
      · rw [Finset.sum_pair hne]; linarith
      · intro h
        have := hA ((Finset.mem_powersetCard.mp h).1 (by simp : j ∈ ({i,j} : Finset _)))
        have := hB hj'
        linarith
    have hinj : (A.sigma F).card ≤ (G \ A.powersetCard 2).card := by
      apply Finset.card_le_card_of_injOn (fun ij : (Σ _ : Fin n, Fin n) => ({ij.1,ij.2} : Finset (Fin n)))
      · rintro ⟨i,j⟩ hij
        obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hij
        exact hpair hi hj
      · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
        obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hij
        obtain ⟨hk,hl⟩ := Finset.mem_sigma.mp hkl
        change ({i,j} : Finset (Fin n)) = {k,l} at he
        have hin : i ∈ ({k,l} : Finset (Fin n)) := by rw [← he]; simp
        have hjn : j ∈ ({k,l} : Finset (Fin n)) := by rw [← he]; simp
        have hzl := hB (Finset.mem_filter.mp hl).1
        have hzj := hB (Finset.mem_filter.mp hj).1
        have hzi := hA hi
        have hzk := hA hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hin hjn
        have hik : i = k := hin.resolve_right (fun h => by rw [h] at hzi; linarith)
        have hjl : j = l := hjn.resolve_left (fun h => by rw [h] at hzj; linarith)
        cases hik; cases hjl; rfl
    rw [Finset.card_sigma] at hinj
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_powersetCard] at hadd
    have hchoose : A.card - 1 ≤ A.card.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0<2)]
      by_cases htwo : 2 ≤ A.card
      · simpa only [mul_comm] using Nat.mul_le_mul_right (A.card-1) htwo
      · have : A.card - 1 = 0 := by omega
        simp [this]
    omega
  · have hfour : 4 ≤ A.card := by omega
    have hchoose : 2*(A.card-1) ≤ A.card.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0<2)]
      nlinarith [Nat.mul_le_mul_right (A.card-1) hfour]
    omega

lemma twoBernoulli {m n : ℕ} (hn : 6 ≤ n) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    2/(n:ℝ) ≤ probAboveMean m w (2/n) := by
  classical
  apply colorRowsLowerBound (k := 2) (by omega) (by omega)
  intro f
  let row (j : Fin n) := ∑ i, if f i = j then w i else 0
  have hgroup (T : Finset (Fin n)) : ∑ j ∈ T, row j =
      ∑ i, w i * (if f i ∈ T then 1 else 0) := by
    unfold row
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_ite_eq, mul_ite]
  have hsum : ∑ j, row j = 1 := by simpa using (hgroup Finset.univ).trans (by simpa using hw)
  let z (j : Fin n) := row j - 1/(n:ℝ)
  have hnr : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hz : ∑ j, z j = 0 := by
    simp [z, Finset.sum_sub_distrib, hsum, nsmul_eq_mul, hnr.ne']
  have hc : (n-1).choose (2-1) ≤ ((Finset.univ.powersetCard 2).filter
      (fun T : Finset (Fin n) => 0 ≤ ∑ j ∈ T, z j)).card := by simpa using pairSubsetCount hn z hz
  apply le_trans (bernoulli_slice_normalize (by decide : 0<2) (by omega) _ hc)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro T hT
  have hcT := (Finset.mem_powersetCard.mp hT).2
  have test : 0 ≤ ∑ j ∈ T, z j ↔ (2 : ℝ) / n ≤ ∑ i, w i * (if f i ∈ T then 1 else 0) := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcT, hgroup T, sub_nonneg,
      div_eq_mul_inv, one_mul, Nat.cast_ofNat]
  change (if 0 ≤ ∑ j ∈ T, z j then (1:ℝ) else 0) =
    (if 2/(n:ℝ) ≤ ∑ i, w i*(if f i ∈ T then 1 else 0) then 1 else 0)
  by_cases h : 0 ≤ ∑ j ∈ T, z j
  · rw [if_pos h,if_pos (test.mp h)]
  · rw [if_neg h,if_neg (mt test.mpr h)]

lemma twoFractionBernoulli {a b m : ℕ} (ha : 0 < a) (hab : 3*a ≤ b) (hp : a ∣ 2*b)
    (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    (a:ℝ)/b ≤ probAboveMean m w ((a:ℝ)/b) := by
  obtain ⟨n,hn⟩ := hp
  have hs : 6 ≤ n := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h ha
    omega
  have hb : b ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have he : (a:ℝ)/b = 2/(n:ℝ) := by
    apply (div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hn0)).mpr
    exact_mod_cast hn.symm
  rw [he]
  exact twoBernoulli hs w hw

lemma transfer_subset_count {m n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (hpos : ∀ i, 0 < w i) (hmin : ∀ i, 1/(n:ℝ) ≤ w i)
    (count : ∀ z : Fin n → ℝ, ∑ j, z j = 0 →
      (Finset.univ.filter (fun j => 0 ≤ z j)).card ≤ m →
      (∀ j, z j < 0 → z j = -(1/(n:ℝ))) →
      (∀ j, z j < ((k:ℝ)-1)/(n:ℝ)) →
      (n-1).choose (k-1) ≤ ((Finset.univ.powersetCard k).filter
        (fun T : Finset (Fin n) => 0 ≤ ∑ j ∈ T, z j)).card) :
    (k:ℝ)/n ≤ probAboveMean m w ((k:ℝ)/n) := by
  classical
  apply colorRowsLowerBound hn hkn
  intro f
  obtain ⟨row, hsum, hnonneg, hrow, hcard, hgroup⟩ := bernoulli_group_rows w f hpos hw hmin
  let z (j : Fin n) := row j - 1/(n:ℝ)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hz : ∑ j, z j = 0 := by
    simp [z, Finset.sum_sub_distrib, hsum, nsmul_eq_mul, hnr.ne']
  have hsupp : (Finset.univ.filter (fun j => 0 ≤ z j)).card ≤ m := by
    apply le_trans (Finset.card_le_card (t := Finset.univ.filter (fun j => 0 < row j)) ?_) hcard
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (one_div_pos.mpr hnr) (sub_nonneg.mp h)⟩
  have hneg (j : Fin n) (hj : z j < 0) : row j = 0 :=
    (hrow j).resolve_right (not_le.mpr (sub_neg.mp hj))
  have hraw : (n-1).choose (k-1) ≤ ((Finset.univ.powersetCard k).filter
      (fun T : Finset (Fin n) => 0 ≤ ∑ j ∈ T, z j)).card := by
    by_cases hsmall : ∀ j, z j < ((k:ℝ)-1)/n
    · exact count z hz hsupp (fun j hj => by simp [z,hneg j hj]) hsmall
    push_neg at hsmall
    obtain ⟨i,hi⟩ := hsmall
    apply many_subsets_through_large hk z _ hi
    intro j
    dsimp [z]
    linarith [hnonneg j]
  apply le_trans (bernoulli_slice_normalize hk hkn _ hraw)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro T hT
  have hc := (Finset.mem_powersetCard.mp hT).2
  have test : 0 ≤ ∑ j ∈ T, z j ↔ (k : ℝ) / n ≤ ∑ i, w i * (if f i ∈ T then 1 else 0) := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, hgroup T, sub_nonneg, div_eq_mul_inv, one_mul]
  by_cases hs : 0 ≤ ∑ j ∈ T, z j
  · simp only [if_pos hs, if_pos (test.mp hs)]
  · simp only [if_neg hs, if_neg (mt test.mpr hs)]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_30287.main := by
  intro large sparse p hp hpmax m w hm hpos hsum
  apply extend_rational w (p := p) _ hp hpmax
  intro q hq hqmax
  obtain ⟨a,b,ha,hab,hqeq⟩ := positive_rational_as_fraction hq hqmax
  have hb : 0 < b := by omega
  by_cases two : a ∣ 2*b
  · rw [hqeq]
    exact twoFractionBernoulli ha (by omega) two w hsum
  obtain ⟨L,hL⟩ := eventually_unit_error_below_weights hb w hpos
  have transfer (t : ℕ) (ht : L < t)
      (count : ∀ z : Fin (b*t) → ℝ, ∑ j, z j = 0 →
        (Finset.univ.filter (fun j => 0 ≤ z j)).card ≤ m →
        (∀ j, z j < 0 → z j = -(1/((b*t:ℕ):ℝ))) →
        (∀ j, z j < (((a*t:ℕ):ℝ)-1)/((b*t:ℕ):ℝ)) →
        (b*t-1).choose (a*t-1) ≤ ((Finset.univ.powersetCard (a*t)).filter
          (fun T : Finset (Fin (b*t)) => 0 ≤ ∑ j ∈ T, z j)).card) :
      (q : ℝ) ≤ probAboveMean m w (q : ℝ) := by
    have ht0 : 0 < t := by omega
    have he : (q : ℝ) = ((a*t:ℕ):ℝ)/(b*t:ℕ) := by
      rw [hqeq, Nat.cast_mul, Nat.cast_mul]
      field_simp [show (b : ℝ) ≠ 0 by positivity, show (t : ℝ) ≠ 0 by positivity]
    rw [he]
    exact transfer_subset_count (hL t ht).1 (Nat.mul_pos ha ht0) (Nat.mul_le_mul_right _ (by omega))
      w hsum hpos (hL t ht).2 count
  by_cases wide : 10^46 * a ≤ b
  · apply transfer (L+1) (by omega)
    intro z hz _ _ _
    apply large _ _ (Nat.mul_pos ha (Nat.succ_pos L)) _ z hz
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (L+1) wide
  · obtain ⟨t,ht,hcount⟩ := sparse a b m L ha hab (Nat.lt_of_not_ge wide) two
    exact transfer t ht hcount

end OMA.R_arxiv_2606_30287_R1
