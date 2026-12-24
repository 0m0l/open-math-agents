import OMAStatements.S_arxiv_2512_11514
import Mathlib

open OMA.S_arxiv_2512_11514

private lemma neZero_pow_prime (p m : ℕ) [Fact p.Prime] : NeZero (p ^ m) :=
  ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩

private lemma redProj_eq_iff_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} (a b : ℤ_[p]) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b ↔ (p : ℤ_[p]) ^ m ∣ a - b := by
  have := neZero_pow_prime p m
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact Ideal.mem_span_singleton

private lemma norm_sub_le_of_toZModPow_eq {p : ℕ} [Fact p.Prime] {m : ℕ} {a b : ℤ_[p]}
    (h : PadicInt.toZModPow m a = PadicInt.toZModPow m b) :
    ‖a - b‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rcases (redProj_eq_iff_dvd a b).mp h with ⟨q, hq⟩
  rw [hq, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)

private lemma toZModPow_eq_of_norm_sub_lt {p : ℕ} [Fact p.Prime] {m : ℕ} {a b : ℤ_[p]}
    (h : ‖a - b‖ < (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) (hm : 0 < m) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [redProj_eq_iff_dvd]
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_contra hnot
  have hlt : ¬ ‖a - b‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    intro hle
    exact hnot (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) m |>.mp (by simpa using hle)
      |> Ideal.mem_span_singleton.mp)
  have h1 : (p : ℝ) ^ (-(m : ℤ)) < ‖a - b‖ := lt_of_not_ge hlt
  have hne : a - b ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; linarith [show (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) by positivity]
  have hval := PadicInt.norm_eq_zpow_neg_valuation hne
  have hlt_v : (a - b).valuation < m := by
    by_contra hge
    push Not at hge
    have : (p : ℝ) ^ (-((a - b).valuation : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ hp.le (by omega)
    rw [← hval] at this
    linarith
  have hge_v : ((a - b).valuation : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by omega
  have : (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-((a - b).valuation : ℤ)) :=
    zpow_le_zpow_right₀ hp.le (by omega)
  rw [← hval] at this
  linarith

private lemma toZModPow_eq_of_norm_sub_le {p : ℕ} [Fact p.Prime] {m : ℕ} {a b : ℤ_[p]}
    (h : ‖a - b‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [redProj_eq_iff_dvd]
  exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow (a - b) m).mp h)

private lemma continuous_toZModPow (p m : ℕ) [Fact p.Prime] :
    @Continuous ℤ_[p] (ZMod (p ^ m)) _ ⊥ (PadicInt.toZModPow m) := by
  rw [continuous_def]
  intro s _
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(p : ℝ) ^ (-(m : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun w hw => ?_⟩
  have hlt : ‖w - z‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := (Metric.mem_ball.mp hw).le |> fun h => by
    rwa [dist_eq_norm] at h
  change PadicInt.toZModPow m w ∈ s
  rw [toZModPow_eq_of_norm_sub_le hlt]
  exact hz

private lemma primVec_compactSpace (p n : ℕ) [Fact p.Prime] :
    CompactSpace (primVec p n) := by
  have hclosed : IsClosed { x : Fin n → ℤ_[p] | ∃ i : Fin n, PadicInt.toZModPow 1 (x i) ≠ 0 } := by
    have : { x : Fin n → ℤ_[p] | ∃ i : Fin n, PadicInt.toZModPow 1 (x i) ≠ 0 } =
        ⋃ i : Fin n, (fun x : Fin n → ℤ_[p] => PadicInt.toZModPow 1 (x i)) ⁻¹' {0}ᶜ := by
      ext x; simp
    rw [this]
    apply isClosed_iUnion_of_finite
    intro i
    have hcont : @Continuous (Fin n → ℤ_[p]) (ZMod (p ^ 1)) _ ⊥
        (fun x => PadicInt.toZModPow 1 (x i)) :=
      (continuous_toZModPow p 1).comp (continuous_apply i)
    exact (isClosed_discrete ({0}ᶜ : Set (ZMod (p ^ 1)))).preimage hcont
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private lemma redProj_continuous (p n k : ℕ) [Fact p.Prime] :
    @Continuous (primVec p n) (primVecMod p n k) _ ⊥ (redProj p n k) := by
  rw [continuous_def]
  intro s _
  have hopen_pt : ∀ y : primVecMod p n k, IsOpen (redProj p n k ⁻¹' {y}) := by
    intro y
    rw [Metric.isOpen_iff]
    intro z hz
    have hred : redProj p n k z = y := hz
    refine ⟨(p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun w hw => ?_⟩
    change redProj p n k w = y
    rw [← hred]
    apply Subtype.ext; funext i
    have hdist : ‖w.1 i - z.1 i‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      have := (dist_pi_lt_iff hpos).mp (Metric.mem_ball.mp hw) i
      exact (by rwa [dist_eq_norm] at this : ‖w.1 i - z.1 i‖ < _).le
    exact toZModPow_eq_of_norm_sub_le hdist
  have : redProj p n k ⁻¹' s = ⋃ y ∈ s, redProj p n k ⁻¹' {y} := by ext z; simp
  rw [this]
  exact isOpen_biUnion fun y _ => hopen_pt y

private lemma padicBall_compact_open (p n k : ℕ) [Fact p.Prime] (x : primVecMod p n k) :
    IsCompact (padicBall p n k x) ∧ IsOpen (padicBall p n k x) := by
  have := primVec_compactSpace p n
  have hcont := redProj_continuous p n k
  have hopen_set : ∀ s : Set (primVecMod p n k), IsOpen (redProj p n k ⁻¹' s) :=
    fun s => (@continuous_def (primVec p n) (primVecMod p n k) _ ⊥ (redProj p n k)).mp hcont s trivial
  have hopen : IsOpen (padicBall p n k x) := hopen_set {x}
  have hclosed : IsClosed (padicBall p n k x) := by
    rw [← isOpen_compl_iff]
    exact hopen_set {x}ᶜ
  exact ⟨hclosed.isCompact, hopen⟩

private lemma redStep_comp_redProj (p n k : ℕ) [Fact p.Prime] (z : primVec p n) :
    redStep p n k (redProj p n (k + 1) z) = redProj p n k z := by
  apply Subtype.ext; funext i
  exact congrArg (fun f : ℤ_[p] →+* ZMod (p ^ (k + 1)) => f (z.1 i))
    (PadicInt.zmod_cast_comp_toZModPow (k + 1) (k + 2) (Nat.le_succ (k + 1)))

private lemma redProj_eq_of_le (p n : ℕ) [Fact p.Prime] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {w z : primVec p n} (h : redProj p n k₂ w = redProj p n k₂ z) :
    redProj p n k₁ w = redProj p n k₁ z := by
  apply Subtype.ext; funext i
  have hi : PadicInt.toZModPow (k₂ + 1) (w.1 i) = PadicInt.toZModPow (k₂ + 1) (z.1 i) :=
    congrArg (fun y => y.1 i) h
  have hc := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ hk)) (ZMod (p ^ (k₁ + 1)))) hi
  have h1 := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ (k₁ + 1)) => f (w.1 i))
    (PadicInt.zmod_cast_comp_toZModPow (k₁ + 1) (k₂ + 1) (Nat.succ_le_succ hk))
  have h2 := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ (k₁ + 1)) => f (z.1 i))
    (PadicInt.zmod_cast_comp_toZModPow (k₁ + 1) (k₂ + 1) (Nat.succ_le_succ hk))
  change ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ hk)) (ZMod (p ^ (k₁ + 1)))
    (PadicInt.toZModPow (k₂ + 1) (w.1 i)) = PadicInt.toZModPow (k₁ + 1) (w.1 i) at h1
  change ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ hk)) (ZMod (p ^ (k₁ + 1)))
    (PadicInt.toZModPow (k₂ + 1) (z.1 i)) = PadicInt.toZModPow (k₁ + 1) (z.1 i) at h2
  change PadicInt.toZModPow (k₁ + 1) (w.1 i) = PadicInt.toZModPow (k₁ + 1) (z.1 i)
  rw [← h1, ← h2, hc]

private lemma redProj_surj (p n k : ℕ) [Fact p.Prime] :
    Function.Surjective (redProj p n k) := by
  have := neZero_pow_prime p (k + 1)
  intro x
  let lift : Fin n → ℤ_[p] := fun i => ((x.1 i).val : ℤ_[p])
  have hcoord : ∀ i : Fin n, PadicInt.toZModPow (k + 1) (lift i) = x.1 i := by
    intro i; dsimp [lift]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hprim : ∃ i : Fin n, PadicInt.toZModPow 1 (lift i) ≠ 0 := by
    rcases x.2 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hc := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ 1) => f (lift i))
      (PadicInt.zmod_cast_comp_toZModPow 1 (k + 1) (Nat.succ_pos k))
    change ZMod.castHom (pow_dvd_pow p (Nat.succ_pos k)) (ZMod (p ^ 1))
      (PadicInt.toZModPow (k + 1) (lift i)) = PadicInt.toZModPow 1 (lift i) at hc
    rw [hcoord i] at hc
    rwa [← hc]
  exact ⟨⟨lift, hprim⟩, Subtype.ext (funext hcoord)⟩

private lemma redStep_surj (p n k : ℕ) [Fact p.Prime] :
    Function.Surjective (redStep p n k) := by
  intro x
  rcases redProj_surj p n k x with ⟨z, rfl⟩
  exact ⟨redProj p n (k + 1) z, redStep_comp_redProj p n k z⟩

private lemma redProj_glAct (p n k : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : primVec p n) :
    redProj p n k (glActVec p n g z) = glActMod p n k g (redProj p n k z) := by
  apply Subtype.ext; funext i
  change PadicInt.toZModPow (k + 1) (∑ j : Fin n, (g.1.map (Int.castRingHom ℤ_[p])) i j * z.1 j) =
    ∑ j : Fin n, (g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))) i j * PadicInt.toZModPow (k + 1) (z.1 j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  simp [map_intCast]

private lemma glActVec_inv_mul (p n : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : primVec p n) :
    glActVec p n g (glActVec p n g⁻¹ z) = z := by
  apply Subtype.ext
  change (g.1.map (Int.castRingHom ℤ_[p])).mulVec
    ((g⁻¹.1.map (Int.castRingHom ℤ_[p])).mulVec z.1) = z.1
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show g.1 * g⁻¹.1 = 1 from
    congrArg Units.val (mul_inv_cancel g)]
  simp [Matrix.map_one]

private lemma glActVec_mul_inv (p n : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : primVec p n) :
    glActVec p n g⁻¹ (glActVec p n g z) = z := by
  simpa using glActVec_inv_mul p n g⁻¹ z

private lemma image_glAct_padicBall (p n k : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : primVecMod p n k) :
    glActVec p n g⁻¹ '' padicBall p n k x = padicBall p n k (glActMod p n k g⁻¹ x) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change redProj p n k (glActVec p n g⁻¹ w) = glActMod p n k g⁻¹ x
    rw [redProj_glAct, show redProj p n k w = x from hw]
  · intro hz
    refine ⟨glActVec p n g z, ?_, glActVec_mul_inv p n g z⟩
    change redProj p n k (glActVec p n g z) = x
    rw [redProj_glAct, show redProj p n k z = glActMod p n k g⁻¹ x from hz]
    apply Subtype.ext
    change (g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec
      ((g⁻¹.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec x.1) = x.1
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show g.1 * g⁻¹.1 = 1 from
      congrArg Units.val (mul_inv_cancel g)]
    simp [Matrix.map_one]

-- Every compact open U ⊆ primVec p n is a union of level-k balls for some k.
private lemma exists_level_of_compact_open {p n : ℕ} [Fact p.Prime]
    {U : Set (primVec p n)} (hU_comp : IsCompact U) (hU_open : IsOpen U) :
    ∃ k : ℕ, ∀ z ∈ U, padicBall p n k (redProj p n k z) ⊆ U := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hloc : ∀ z ∈ U, ∃ kz : ℕ, padicBall p n kz (redProj p n kz z) ⊆ U := by
    intro z hz
    rcases (Metric.isOpen_iff.mp hU_open) z hz with ⟨ε, hε, hball⟩
    rcases exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp) with ⟨m, hm⟩
    refine ⟨m, fun w hw => hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
    intro i
    have heq : PadicInt.toZModPow (m + 1) (w.1 i) = PadicInt.toZModPow (m + 1) (z.1 i) :=
      congrArg (fun y => y.1 i) hw
    have hnorm := norm_sub_le_of_toZModPow_eq heq
    have h1 : (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ hp.le (by omega)
    conv_rhs at h1 => rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hnorm.trans h1) hm
  choose kz hkz using fun z : U => hloc z.1 z.2
  have hcov : U ⊆ ⋃ z : U, padicBall p n (kz z) (redProj p n (kz z) z.1) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, rfl⟩
  rcases hU_comp.elim_finite_subcover
    (fun z : U => padicBall p n (kz z) (redProj p n (kz z) z.1))
    (fun z => (padicBall_compact_open p n (kz z) _).2) hcov with ⟨t, ht⟩
  refine ⟨t.sup kz, fun z hz w hw => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hz) with ⟨z₀, hz₀t, hzz₀⟩
  have hle : kz z₀ ≤ t.sup kz := Finset.le_sup hz₀t
  have hwz : redProj p n (kz z₀) w = redProj p n (kz z₀) z :=
    redProj_eq_of_le p n hle hw
  have hwz₀ : w ∈ padicBall p n (kz z₀) (redProj p n (kz z₀) z₀.1) := by
    change redProj p n (kz z₀) w = redProj p n (kz z₀) z₀.1
    exact hwz.trans hzz₀
  exact hkz z₀ hwz₀

-- Finite disjoint union additivity for a distribution μ
private lemma dist_biUnion_finset {p n : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (μ : distSpace p n A) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (B : ι → Set (primVec p n))
    (hB : ∀ i, IsCompact (B i) ∧ IsOpen (B i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hU : IsCompact (⋃ i ∈ s, B i) ∧ IsOpen (⋃ i ∈ s, B i)) :
    μ.1 ⟨⋃ i ∈ s, B i, hU⟩ = ∑ i ∈ s, μ.1 ⟨B i, hB i⟩ := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⟨⋃ i ∈ (∅ : Finset ι), B i, hU⟩ : { S // IsCompact S ∧ IsOpen S }) =
        ⟨∅, ⟨isCompact_empty, isOpen_empty⟩⟩ := Subtype.ext (by simp)
    rw [heq, μ.2.1, Finset.sum_empty]
  | @insert a s ha ih =>
    have hS : IsCompact (⋃ i ∈ s, B i) ∧ IsOpen (⋃ i ∈ s, B i) :=
      ⟨s.isCompact_biUnion fun i _ => (hB i).1, isOpen_biUnion fun i _ => (hB i).2⟩
    have hdisj_a : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a i (fun heq => ha (heq ▸ hi))
    have hUeq : (⟨⋃ i ∈ insert a s, B i, hU⟩ : { S // IsCompact S ∧ IsOpen S }) =
        ⟨B a ∪ ⋃ i ∈ s, B i, ⟨(hB a).1.union hS.1, (hB a).2.union hS.2⟩⟩ :=
      Subtype.ext (by simp)
    rw [hUeq, μ.2.2 ⟨B a, hB a⟩ ⟨⋃ i ∈ s, B i, hS⟩ _ hdisj_a, ih hS, Finset.sum_insert ha]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_11514.main := by
  intro p n _ A _
  classical
  have : ∀ k : ℕ, NeZero (p ^ (k + 1)) := fun k => neZero_pow_prime p (k + 1)
  have hball : ∀ (k : ℕ) (x : primVecMod p n k),
      IsCompact (padicBall p n k x) ∧ IsOpen (padicBall p n k x) :=
    fun k x => padicBall_compact_open p n k x
  let _ := distSpaceAddCommGroup p n A
  let _ := invLimDistAddCommGroup p n A
  -- Forward map: μ ↦ (fun k x => μ (padicBall k x))
  let toLim : distSpace p n A →+ invLimDist p n A :=
    { toFun := fun μ =>
        ⟨fun k x => μ.1 ⟨padicBall p n k x, hball k x⟩,
         fun k => by
           funext x
           set S := (Finset.univ : Finset (primVecMod p n (k + 1))).filter
             (fun y => redStep p n k y = x)
           have hUeq : padicBall p n k x = ⋃ y ∈ S, padicBall p n (k + 1) y := by
             ext z
             simp only [padicBall, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, S,
               Finset.mem_filter, Finset.mem_univ, true_and]
             constructor
             · intro hz
               exact ⟨redProj p n (k + 1) z, (redStep_comp_redProj p n k z).trans hz, rfl⟩
             · rintro ⟨y, hy, hz⟩
               rw [← redStep_comp_redProj p n k z, hz, hy]
           have hdisj : ∀ y₁ y₂ : primVecMod p n (k + 1), y₁ ≠ y₂ →
               Disjoint (padicBall p n (k + 1) y₁) (padicBall p n (k + 1) y₂) := by
             intro y₁ y₂ hne
             rw [Set.disjoint_left]
             intro z h1 h2
             exact hne (h1.symm.trans h2)
           have hU_co : IsCompact (⋃ y ∈ S, padicBall p n (k + 1) y) ∧
               IsOpen (⋃ y ∈ S, padicBall p n (k + 1) y) := by
             rw [← hUeq]; exact hball k x
           have hsum := dist_biUnion_finset μ S (padicBall p n (k + 1)) (hball (k + 1)) hdisj hU_co
           have hsub : (⟨padicBall p n k x, hball k x⟩ : { T // IsCompact T ∧ IsOpen T }) =
               ⟨⋃ y ∈ S, padicBall p n (k + 1) y, hU_co⟩ := Subtype.ext hUeq
           exact (congrArg μ.1 hsub |>.trans hsum).symm⟩
      map_zero' := Subtype.ext (funext fun _ => funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => rfl) }
  -- Helper: levelSum f k U = ∑ x with padicBall k x ⊆ U, f.1 k x
  let levelSum : invLimDist p n A → ℕ → Set (primVec p n) → A := fun f k U =>
    ∑ x ∈ (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ U),
      f.1 k x
  have hlevel_step : ∀ (f : invLimDist p n A) (k : ℕ) (U : Set (primVec p n)),
      (∀ z ∈ U, padicBall p n k (redProj p n k z) ⊆ U) →
      levelSum f (k + 1) U = levelSum f k U := by
    intro f k U hvalid
    dsimp [levelSum]
    have hiff : ∀ y : primVecMod p n (k + 1),
        padicBall p n (k + 1) y ⊆ U ↔ padicBall p n k (redStep p n k y) ⊆ U := by
      intro y
      constructor
      · intro hsub
        rcases redProj_surj p n (k + 1) y with ⟨z, rfl⟩
        have hzU : z ∈ U := hsub rfl
        have := hvalid z hzU
        rwa [← redStep_comp_redProj p n k z] at this
      · intro hsub w hw
        apply hsub
        change redProj p n k w = redStep p n k y
        rw [← redStep_comp_redProj p n k w, hw]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (primVecMod p n (k + 1))).filter
        (fun y => padicBall p n (k + 1) y ⊆ U))
      (t := (Finset.univ : Finset (primVecMod p n k)).filter
        (fun x => padicBall p n k x ⊆ U))
      (g := redStep p n k)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (hiff y).mp hy)]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hfilt : ((Finset.univ : Finset (primVecMod p n (k + 1))).filter
          (fun y => padicBall p n (k + 1) y ⊆ U)).filter (fun y => redStep p n k y = x) =
        (Finset.univ : Finset (primVecMod p n (k + 1))).filter (fun y => redStep p n k y = x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hxy
      exact (hiff y).mpr (by rwa [hxy])
    rw [hfilt]
    exact congrFun (f.2 k) x
  have hlevel_le : ∀ (f : invLimDist p n A) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (U : Set (primVec p n)),
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      levelSum f k₂ U = levelSum f k₁ U := by
    intro f k₁ k₂ hk U hvalid
    induction hk with
    | refl => rfl
    | @step k₂ hk ih =>
      have hvalid2 : ∀ z ∈ U, padicBall p n k₂ (redProj p n k₂ z) ⊆ U := by
        intro z hz w hw
        exact hvalid z hz (redProj_eq_of_le p n hk hw)
      rw [hlevel_step f k₂ U hvalid2, ih]
  have hvalid_mono : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {U : Set (primVec p n)},
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      (∀ z ∈ U, padicBall p n k₂ (redProj p n k₂ z) ⊆ U) := by
    intro k₁ k₂ hk U hvalid z hz w hw
    exact hvalid z hz (redProj_eq_of_le p n hk hw)
  have hlevel_eq : ∀ (f : invLimDist p n A) {k₁ k₂ : ℕ} {U : Set (primVec p n)},
      (∀ z ∈ U, padicBall p n k₁ (redProj p n k₁ z) ⊆ U) →
      (∀ z ∈ U, padicBall p n k₂ (redProj p n k₂ z) ⊆ U) →
      levelSum f k₁ U = levelSum f k₂ U := by
    intro f k₁ k₂ U h1 h2
    have hm1 := hlevel_le f (le_max_left k₁ k₂) U h1
    have hm2 := hlevel_le f (le_max_right k₁ k₂) U h2
    exact hm1.symm.trans hm2
  -- Bijectivity of toLim
  have hbij : Function.Bijective toLim := by
    constructor
    · -- Injectivity
      intro μ₁ μ₂ heq
      apply Subtype.ext; funext ⟨U, hUc, hUo⟩
      rcases exists_level_of_compact_open hUc hUo with ⟨k, hk⟩
      set S := (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ U)
      have hUeq : U = ⋃ x ∈ S, padicBall p n k x := by
        ext z
        simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz; exact ⟨redProj p n k z, hk z hz, rfl⟩
        · rintro ⟨x, hx, hz⟩; exact hx hz
      have hdisj : ∀ x₁ x₂ : primVecMod p n k, x₁ ≠ x₂ →
          Disjoint (padicBall p n k x₁) (padicBall p n k x₂) := by
        intro x₁ x₂ hne; rw [Set.disjoint_left]; intro z h1 h2; exact hne (h1.symm.trans h2)
      have hU_co : IsCompact (⋃ x ∈ S, padicBall p n k x) ∧ IsOpen (⋃ x ∈ S, padicBall p n k x) := by
        rw [← hUeq]; exact ⟨hUc, hUo⟩
      have hsub : (⟨U, ⟨hUc, hUo⟩⟩ : { T // IsCompact T ∧ IsOpen T }) =
          ⟨⋃ x ∈ S, padicBall p n k x, hU_co⟩ := Subtype.ext hUeq
      rw [hsub, dist_biUnion_finset μ₁ S _ (hball k) hdisj hU_co,
          dist_biUnion_finset μ₂ S _ (hball k) hdisj hU_co]
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg (fun f : invLimDist p n A => f.1 k x) heq
    · -- Surjectivity
      intro f
      let μFun : { U : Set (primVec p n) // IsCompact U ∧ IsOpen U } → A :=
        fun U => levelSum f (Classical.choose (exists_level_of_compact_open U.2.1 U.2.2)) U.1
      have hμ_spec : ∀ (U : { S : Set (primVec p n) // IsCompact S ∧ IsOpen S }) (k : ℕ),
          (∀ z ∈ U.1, padicBall p n k (redProj p n k z) ⊆ U.1) →
          μFun U = levelSum f k U.1 := fun U k hk =>
        hlevel_eq f (Classical.choose_spec (exists_level_of_compact_open U.2.1 U.2.2)) hk
      let μ : distSpace p n A :=
        ⟨μFun,
         fun h => by
           rw [hμ_spec ⟨∅, h⟩ 0 (fun _ hz => hz.elim)]
           dsimp [levelSum]
           apply Finset.sum_eq_zero
           intro x hx
           simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
           rcases redProj_surj p n 0 x with ⟨z, hz⟩
           exact (hx hz).elim,
         fun U V hUV hdisj => by
           rcases exists_level_of_compact_open U.2.1 U.2.2 with ⟨kU, hkU⟩
           rcases exists_level_of_compact_open V.2.1 V.2.2 with ⟨kV, hkV⟩
           set k := max kU kV
           have hU' := hvalid_mono (le_max_left kU kV) hkU
           have hV' := hvalid_mono (le_max_right kU kV) hkV
           have hUV' : ∀ z ∈ U.1 ∪ V.1, padicBall p n k (redProj p n k z) ⊆ U.1 ∪ V.1 := by
             intro z hz
             rcases hz with hzU | hzV
             · exact (hU' z hzU).trans Set.subset_union_left
             · exact (hV' z hzV).trans Set.subset_union_right
           rw [hμ_spec ⟨U.1 ∪ V.1, hUV⟩ k hUV', hμ_spec U k hU', hμ_spec V k hV']
           dsimp [levelSum]
           set SU := (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ U.1)
           set SV := (Finset.univ : Finset (primVecMod p n k)).filter (fun x => padicBall p n k x ⊆ V.1)
           have hdisj_S : Disjoint SU SV := by
             rw [Finset.disjoint_left]
             intro x h1 h2
             simp only [SU, SV, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
             rcases redProj_surj p n k x with ⟨z, hz⟩
             exact Set.disjoint_left.mp hdisj (h1 hz) (h2 hz)
           have hunion_S : (Finset.univ : Finset (primVecMod p n k)).filter
               (fun x => padicBall p n k x ⊆ U.1 ∪ V.1) = SU ∪ SV := by
             ext x
             simp only [SU, SV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
             constructor
             · intro hsub
               rcases redProj_surj p n k x with ⟨z, hz⟩
               rcases hsub hz with hzU | hzV
               · left; have := hU' z hzU; rwa [hz] at this
               · right; have := hV' z hzV; rwa [hz] at this
             · rintro (h1 | h2)
               · exact h1.trans Set.subset_union_left
               · exact h2.trans Set.subset_union_right
           rw [hunion_S, Finset.sum_union hdisj_S]⟩
      refine ⟨μ, Subtype.ext (funext fun k => funext fun x => ?_)⟩
      change μFun ⟨padicBall p n k x, hball k x⟩ = f.1 k x
      rw [hμ_spec ⟨padicBall p n k x, hball k x⟩ k (fun z hz => by
        change padicBall p n k (redProj p n k z) ⊆ padicBall p n k x
        rw [show redProj p n k z = x from hz])]
      dsimp [levelSum]
      have hfilt : (Finset.univ : Finset (primVecMod p n k)).filter
          (fun y => padicBall p n k y ⊆ padicBall p n k x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hsub
          rcases redProj_surj p n k y with ⟨z, hz⟩
          have hz' : redProj p n k z = x := hsub hz
          exact hz.symm.trans hz'
        · rintro rfl; exact Set.Subset.rfl
      rw [hfilt, Finset.sum_singleton]
  refine ⟨hball, AddEquiv.ofBijective toLim hbij, fun _ _ _ => rfl, ?_⟩
  intro g μ₁ μ₂ hμ k x
  change μ₂.1 ⟨padicBall p n k x, hball k x⟩ = μ₁.1 ⟨padicBall p n k (glActMod p n k g⁻¹ x), hball k _⟩
  have heq_img := image_glAct_padicBall p n k g x
  have hU_img : IsCompact (glActVec p n g⁻¹ '' padicBall p n k x) ∧
      IsOpen (glActVec p n g⁻¹ '' padicBall p n k x) := by
    rw [heq_img]; exact hball k _
  rw [hμ ⟨padicBall p n k x, hball k x⟩ hU_img]
  exact congrArg μ₁.1 (Subtype.ext heq_img)
