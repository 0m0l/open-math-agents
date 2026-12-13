import OMAReductions.R_arxiv_1808_09719_R1

-- Step arxiv-1808.09719.R1.H1: hypothesis H1 of reduction arxiv-1808.09719.R1
-- Credit: @JosephCarmichael
-- Thanks to @manolosake (notes #1560797, #1560910) for the reciprocal-fold contraction idea.

open OMA.S_arxiv_1808_09719 Filter Topology

private noncomputable def invFold (l : List ℕ) (t : ℝ) : ℝ :=
  l.foldr (fun d s => ((d : ℝ) + s)⁻¹) t

private lemma invFold_nonneg (l : List ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ invFold l t := by
  induction l with
  | nil => simpa [invFold] using ht
  | cons d u ih =>
    change 0 ≤ ((d : ℝ) + invFold u t)⁻¹
    exact inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg d) ih)

private lemma invFold_le_one (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : invFold l t ≤ 1 := by
  cases l with
  | nil => simpa [invFold] using ht1
  | cons d u =>
    change ((d : ℝ) + invFold u t)⁻¹ ≤ 1
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl d List.mem_cons_self
    have hu : 0 ≤ invFold u t := invFold_nonneg u t ht0
    exact inv_le_one_of_one_le₀ (by linarith)

private lemma invFold_append (u v : List ℕ) (t : ℝ) :
    invFold (u ++ v) t = invFold u (invFold v t) := by
  simp [invFold, List.foldr_append]

private lemma finiteFraction_cons (d : ℕ) (u : List ℕ) :
    finiteFraction (d :: u) = (d : ℝ) + invFold u 0 := by
  induction u generalizing d with
  | nil => simp [finiteFraction, invFold]
  | cons d' v ih =>
    have hstep : finiteFraction (d :: d' :: v) = (d : ℝ) + (finiteFraction (d' :: v))⁻¹ := by
      simp [finiteFraction]
    rw [hstep, ih d']
    rfl

private lemma finiteFraction_cons_inv (d : ℕ) (u : List ℕ) :
    (finiteFraction (d :: u))⁻¹ = invFold (d :: u) 0 := by
  rw [finiteFraction_cons]
  rfl

private lemma abs_invFold_sub_le (u : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |invFold u t - invFold u 0| ≤ 1 / ((u.length : ℝ) + 1) := by
  induction u with
  | nil =>
    simp [invFold, abs_of_nonneg ht0, ht1]
  | cons d v ih =>
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hu d List.mem_cons_self
    have hv : ∀ x ∈ v, 1 ≤ x := fun x hx => hu x (List.mem_cons_of_mem d hx)
    have hih := ih hv
    set a : ℝ := invFold v t
    set b : ℝ := invFold v 0
    have ha : 0 ≤ a := invFold_nonneg v t ht0
    have hb : 0 ≤ b := invFold_nonneg v 0 le_rfl
    have hda : 0 < (d : ℝ) + a := by linarith
    have hdb : 0 < (d : ℝ) + b := by linarith
    have hprod_pos : 0 < ((d : ℝ) + a) * ((d : ℝ) + b) := mul_pos hda hdb
    have hsub : ((d : ℝ) + a)⁻¹ - ((d : ℝ) + b)⁻¹ =
        (b - a) / (((d : ℝ) + a) * ((d : ℝ) + b)) := by
      field_simp [hda.ne', hdb.ne']
      ring
    change |((d : ℝ) + a)⁻¹ - ((d : ℝ) + b)⁻¹| ≤ 1 / (((v.length + 1 : ℕ) : ℝ) + 1)
    rw [hsub, abs_div, abs_of_pos hprod_pos, abs_sub_comm]
    have hlen_pos : 0 < ((v.length : ℝ) + 1) := by positivity
    have hlen2_pos : 0 < (((v.length + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ hprod_pos hlen2_pos, one_mul]
    have habs_le : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    have hih_mul : |a - b| * ((v.length : ℝ) + 1) ≤ 1 := by
      rwa [le_div_iff₀ hlen_pos] at hih
    push_cast
    nlinarith

private lemma abs_finiteFraction_append_sub_le (u v : List ℕ) (hne : u ≠ [])
    (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
    |finiteFraction (u ++ v) - finiteFraction u| ≤ 1 / (u.length : ℝ) := by
  cases u with
  | nil => exact (hne rfl).elim
  | cons d u' =>
    have hu' : ∀ x ∈ u', 1 ≤ x := fun x hx => hu x (List.mem_cons_of_mem d hx)
    rw [List.cons_append, finiteFraction_cons, finiteFraction_cons, invFold_append]
    have hsub : ((d : ℝ) + invFold u' (invFold v 0)) - ((d : ℝ) + invFold u' 0) =
        invFold u' (invFold v 0) - invFold u' 0 := by ring
    rw [hsub]
    have h0 : 0 ≤ invFold v 0 := invFold_nonneg v 0 le_rfl
    have h1 : invFold v 0 ≤ 1 := invFold_le_one v hv 0 le_rfl (by norm_num)
    simpa [List.length_cons, Nat.cast_add, Nat.cast_one] using
      abs_invFold_sub_le u' hu' (invFold v 0) h0 h1

private lemma abs_inv_finiteFraction_append_sub_le (u v : List ℕ) (hne : u ≠ [])
    (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
    |(finiteFraction (u ++ v))⁻¹ - (finiteFraction u)⁻¹| ≤ 1 / ((u.length : ℝ) + 1) := by
  cases u with
  | nil => exact (hne rfl).elim
  | cons d u' =>
    rw [List.cons_append, finiteFraction_cons_inv, finiteFraction_cons_inv,
      ← List.cons_append, invFold_append]
    have h0 : 0 ≤ invFold v 0 := invFold_nonneg v 0 le_rfl
    have h1 : invFold v 0 ≤ 1 := invFold_le_one v hv 0 le_rfl (by norm_num)
    exact abs_invFold_sub_le (d :: u') hu (invFold v 0) h0 h1

private lemma convertedPrefix_pos (z : ℝ) :
    ∀ n : ℕ, 2 ≤ (convertedPrefix z n).2 ∧ ∀ d ∈ (convertedPrefix z n).1, 1 ≤ d := by
  intro n
  induction n with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro d hd
    have hd1 : d = 1 := (List.mem_replicate.mp hd).2
    omega
  | succ n ih =>
    rcases ih with ⟨hp, hlist⟩
    dsimp only [convertedPrefix]
    split_ifs with h1
    · exact ⟨by omega, hlist⟩
    · refine ⟨le_rfl, ?_⟩
      intro d hd
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hd
      rcases hd with (hd | rfl) | ⟨_, rfl⟩
      · exact hlist d hd
      · omega
      · omega

private lemma convertedPrefix_prefix_succ (z : ℝ) (n : ℕ) :
    (convertedPrefix z n).1 <+: (convertedPrefix z (n + 1)).1 := by
  dsimp only [convertedPrefix]
  split_ifs
  · exact List.prefix_rfl
  · rw [List.append_assoc]
    exact List.prefix_append _ _

private lemma convertedPrefix_prefix_of_le (z : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (convertedPrefix z m).1 <+: (convertedPrefix z n).1 := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm
    exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (convertedPrefix_prefix_succ z n)

private lemma exists_eventually_const_of_monotone_bdd {f : ℕ → ℕ} (hf : Monotone f) :
    ∀ B : ℕ, (∀ n, f n ≤ B) → ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  intro B
  induction B with
  | zero =>
    intro hB
    refine ⟨0, fun n _ => ?_⟩
    have h0 := hB 0
    have hn := hB n
    omega
  | succ B ih =>
    intro hB
    by_cases hreach : ∃ N : ℕ, f N = B + 1
    · rcases hreach with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h1 : B + 1 ≤ f n := hN ▸ hf hn
      have h2 : f n ≤ B + 1 := hB n
      omega
    · push Not at hreach
      exact ih fun n => by
        have h1 := hB n
        have h2 := hreach n
        omega

private lemma tendsto_finiteFraction_and_inv (z : ℝ) :
    (∃ L : ℝ, Tendsto (fun n => finiteFraction (convertedPrefix z n).1) atTop (nhds L)) ∧
    (∃ L' : ℝ, Tendsto (fun n => (finiteFraction (convertedPrefix z n).1)⁻¹) atTop (nhds L')) := by
  let s : ℕ → List ℕ := fun n => (convertedPrefix z n).1
  have hs_pos : ∀ n, ∀ d ∈ s n, 1 ≤ d := fun n => (convertedPrefix_pos z n).2
  have hs_pref : ∀ {m n}, m ≤ n → s m <+: s n := fun h => convertedPrefix_prefix_of_le z h
  have hlen_mono : Monotone (fun n => (s n).length) := fun m n hmn =>
    (hs_pref hmn).length_le
  by_cases hbdd : ∃ B : ℕ, ∀ n, (s n).length ≤ B
  · rcases hbdd with ⟨B, hB⟩
    obtain ⟨N, hN⟩ := exists_eventually_const_of_monotone_bdd hlen_mono B hB
    have hconst : ∀ n ≥ N, s n = s N := fun n hn =>
      ((hs_pref hn).eq_of_length (hN n hn).symm).symm
    constructor
    · refine ⟨finiteFraction (s N), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [s, hconst n hn]
    · refine ⟨(finiteFraction (s N))⁻¹, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [s, hconst n hn]
  · push Not at hbdd
    have hcauchy1 : CauchySeq (fun n => finiteFraction (s n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      obtain ⟨N, hNlen⟩ := hbdd (max K 1)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hNne : s N ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hNlen
        omega
      obtain ⟨vm, hvm⟩ := hs_pref hm
      obtain ⟨vn, hvn⟩ := hs_pref hn
      have hvm_pos : ∀ d ∈ vm, 1 ≤ d := fun d hd =>
        hs_pos m d (hvm ▸ List.mem_append_right _ hd)
      have hvn_pos : ∀ d ∈ vn, 1 ≤ d := fun d hd =>
        hs_pos n d (hvn ▸ List.mem_append_right _ hd)
      have h1 : |finiteFraction (s m) - finiteFraction (s N)| ≤ 1 / ((s N).length : ℝ) := by
        rw [← hvm]
        exact abs_finiteFraction_append_sub_le (s N) vm hNne (hs_pos N) hvm_pos
      have h2 : |finiteFraction (s n) - finiteFraction (s N)| ≤ 1 / ((s N).length : ℝ) := by
        rw [← hvn]
        exact abs_finiteFraction_append_sub_le (s N) vn hNne (hs_pos N) hvn_pos
      have hlen_gt : 2 / ε < ((s N).length : ℝ) := by
        have hKlt : K < (s N).length := lt_of_le_of_lt (le_max_left K 1) hNlen
        exact hK.trans (by exact_mod_cast hKlt)
      have hlen_pos : (0 : ℝ) < ((s N).length : ℝ) := by
        exact_mod_cast (show 0 < (s N).length by omega)
      have hsmall : 1 / ((s N).length : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hε] at hlen_gt
        rw [div_lt_div_iff₀ hlen_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [Real.dist_eq]
      calc |finiteFraction (s m) - finiteFraction (s n)|
          = |(finiteFraction (s m) - finiteFraction (s N)) -
              (finiteFraction (s n) - finiteFraction (s N))| := by ring_nf
        _ ≤ |finiteFraction (s m) - finiteFraction (s N)| +
              |finiteFraction (s n) - finiteFraction (s N)| := abs_sub _ _
        _ ≤ 1 / ((s N).length : ℝ) + 1 / ((s N).length : ℝ) := add_le_add h1 h2
        _ < ε / 2 + ε / 2 := add_lt_add hsmall hsmall
        _ = ε := by ring
    have hcauchy2 : CauchySeq (fun n => (finiteFraction (s n))⁻¹) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      obtain ⟨N, hNlen⟩ := hbdd (max K 1)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hNne : s N ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hNlen
        omega
      obtain ⟨vm, hvm⟩ := hs_pref hm
      obtain ⟨vn, hvn⟩ := hs_pref hn
      have hvm_pos : ∀ d ∈ vm, 1 ≤ d := fun d hd =>
        hs_pos m d (hvm ▸ List.mem_append_right _ hd)
      have hvn_pos : ∀ d ∈ vn, 1 ≤ d := fun d hd =>
        hs_pos n d (hvn ▸ List.mem_append_right _ hd)
      have h1 : |(finiteFraction (s m))⁻¹ - (finiteFraction (s N))⁻¹| ≤
          1 / (((s N).length : ℝ) + 1) := by
        rw [← hvm]
        exact abs_inv_finiteFraction_append_sub_le (s N) vm hNne (hs_pos N) hvm_pos
      have h2 : |(finiteFraction (s n))⁻¹ - (finiteFraction (s N))⁻¹| ≤
          1 / (((s N).length : ℝ) + 1) := by
        rw [← hvn]
        exact abs_inv_finiteFraction_append_sub_le (s N) vn hNne (hs_pos N) hvn_pos
      have hlen_gt : 2 / ε < ((s N).length : ℝ) + 1 := by
        have hKlt : K < (s N).length := lt_of_le_of_lt (le_max_left K 1) hNlen
        have hKR : (K : ℝ) < ((s N).length : ℝ) := by exact_mod_cast hKlt
        linarith
      have hlen_pos : (0 : ℝ) < ((s N).length : ℝ) + 1 := by positivity
      have hsmall : 1 / (((s N).length : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ hε] at hlen_gt
        rw [div_lt_div_iff₀ hlen_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [Real.dist_eq]
      calc |(finiteFraction (s m))⁻¹ - (finiteFraction (s n))⁻¹|
          = |((finiteFraction (s m))⁻¹ - (finiteFraction (s N))⁻¹) -
              ((finiteFraction (s n))⁻¹ - (finiteFraction (s N))⁻¹)| := by ring_nf
        _ ≤ |(finiteFraction (s m))⁻¹ - (finiteFraction (s N))⁻¹| +
              |(finiteFraction (s n))⁻¹ - (finiteFraction (s N))⁻¹| := abs_sub _ _
        _ ≤ 1 / (((s N).length : ℝ) + 1) + 1 / (((s N).length : ℝ) + 1) := add_le_add h1 h2
        _ < ε / 2 + ε / 2 := add_lt_add hsmall hsmall
        _ = ε := by ring
    exact ⟨cauchySeq_tendsto_of_complete hcauchy1, cauchySeq_tendsto_of_complete hcauchy2⟩

theorem OMA.solution : OMA.R_arxiv_1808_09719_R1.H1 := by
  intro x _ _
  let largeInput : ℝ := if |x| < 1 then |x|⁻¹ else |x|
  obtain ⟨⟨L, hL⟩, ⟨L', hL'⟩⟩ := tendsto_finiteFraction_and_inv largeInput
  by_cases hx0 : x < 0
  · by_cases hmag : |x| < 1
    · refine ⟨-L, ?_⟩
      have hEq : jimmApproximation x = fun n => -finiteFraction (convertedPrefix largeInput n).1 := by
        funext n
        simp [jimmApproximation, largeInput, hx0, hmag, inv_inv]
      rw [hEq]
      exact hL.neg
    · refine ⟨-L', ?_⟩
      have hEq : jimmApproximation x =
          fun n => -(finiteFraction (convertedPrefix largeInput n).1)⁻¹ := by
        funext n
        simp [jimmApproximation, largeInput, hx0, hmag]
      rw [hEq]
      exact hL'.neg
  · by_cases hmag : |x| < 1
    · refine ⟨L', ?_⟩
      have hEq : jimmApproximation x =
          fun n => (finiteFraction (convertedPrefix largeInput n).1)⁻¹ := by
        funext n
        simp [jimmApproximation, largeInput, hx0, hmag]
      rw [hEq]
      exact hL'
    · refine ⟨L, ?_⟩
      have hEq : jimmApproximation x = fun n => finiteFraction (convertedPrefix largeInput n).1 := by
        funext n
        simp [jimmApproximation, largeInput, hx0, hmag]
      rw [hEq]
      exact hL
