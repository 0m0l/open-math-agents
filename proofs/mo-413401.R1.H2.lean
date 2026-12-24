import OMAReductions.R_mo_413401_R1

-- Step mo-413401.R1.H2: hypothesis H2 of reduction mo-413401.R1 (Krein-Smulian for subspaces)
-- Credit: @waleed91919

open Filter Topology Metric Set

noncomputable section

namespace OMA.Proof_mo_413401_R1_H2

section RealCase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isClosed_inter_ball_of_pos (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    {r : ℝ} (hr : 0 < r) :
    IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ r}) := by
  have heq : ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ r}) =
      (fun x : WeakDual ℝ E => r⁻¹ • x) ⁻¹'
        ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}) := by
    ext x
    simp only [mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨hxS, hxn⟩
      refine ⟨S.smul_mem r⁻¹ hxS, ?_⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hxn)
    · rintro ⟨hxS, hxn⟩
      refine ⟨?_, ?_⟩
      · have h := S.smul_mem r hxS
        rwa [smul_inv_smul₀ hr.ne'] at h
      · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hxn
        have := (inv_mul_le_iff₀ hr).mp hxn
        simpa using this
  rw [heq]
  exact hS1.preimage (continuous_const_smul r⁻¹)

private def shiftedSlice (S : Submodule ℝ (WeakDual ℝ E)) (f₀ : WeakDual ℝ E) (r : ℝ) :
    Set (WeakDual ℝ E) :=
  {g | g + f₀ ∈ S ∧ ‖g.toStrongDual‖ ≤ r}

private lemma isClosed_shiftedSlice (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    (f₀ : WeakDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (shiftedSlice S f₀ r) := by
  let R : ℝ := r + ‖f₀.toStrongDual‖ + 1
  have hR : 0 < R := by positivity
  have heq : shiftedSlice S f₀ r =
      ((fun g : WeakDual ℝ E => g + f₀) ⁻¹'
        ((S : Set (WeakDual ℝ E)) ∩ {y | ‖y.toStrongDual‖ ≤ R})) ∩
      (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) r) := by
    ext g
    simp only [shiftedSlice, mem_ofPred_eq, mem_inter_iff, mem_preimage, SetLike.mem_coe,
      mem_closedBall_zero_iff]
    constructor
    · rintro ⟨hgS, hgn⟩
      refine ⟨⟨hgS, ?_⟩, hgn⟩
      have htri : ‖(g + f₀).toStrongDual‖ ≤ ‖g.toStrongDual‖ + ‖f₀.toStrongDual‖ :=
        norm_add_le g.toStrongDual f₀.toStrongDual
      linarith
    · rintro ⟨⟨hgS, _⟩, hgn⟩
      exact ⟨hgS, hgn⟩
  rw [heq]
  exact ((isClosed_inter_ball_of_pos S hS1 hR).preimage (continuous_add_const f₀)).inter
    (WeakDual.isClosed_closedBall (0 : StrongDual ℝ E) r)

private lemma isCompact_shiftedSlice (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    (f₀ : WeakDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (shiftedSlice S f₀ r) := by
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) r).of_isClosed_subset
    (isClosed_shiftedSlice S hS1 f₀ hr) ?_
  intro g hg
  simpa [mem_closedBall_zero_iff] using hg.2

private lemma base_finset (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    {f₀ : WeakDual ℝ E} (hf₀ : f₀ ∉ S) :
    ∃ F₀ : Finset E, ∀ g ∈ shiftedSlice S f₀ 1, ∃ x ∈ F₀, 1 < ‖g x‖ := by
  have h0not : (0 : WeakDual ℝ E) ∉ shiftedSlice S f₀ 1 := by
    rintro ⟨hmem, _⟩
    rw [zero_add] at hmem
    exact hf₀ hmem
  have hnhds : (shiftedSlice S f₀ 1)ᶜ ∈ 𝓝 (0 : WeakDual ℝ E) :=
    (isClosed_shiftedSlice S hS1 f₀ zero_le_one).isOpen_compl.mem_nhds h0not
  obtain ⟨⟨s, ε⟩, hε, hsub⟩ := (WeakDual.withSeminorms ℝ E).hasBasis_zero_ball.mem_iff.mp hnhds
  classical
  refine ⟨s.image (fun x => (2 / ε) • x), fun g hg => ?_⟩
  by_contra hno
  push Not at hno
  have hmem_ball : g ∈ (s.sup (WeakDual.seminormFamily ℝ E)).ball 0 ε := by
    rw [Seminorm.mem_ball_zero]
    apply Seminorm.finset_sup_apply_lt hε
    intro x hx
    have hle : ‖g ((2 / ε) • x)‖ ≤ 1 := hno ((2 / ε) • x) (Finset.mem_image_of_mem _ hx)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hε)] at hle
    have hgx : ‖g x‖ ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (div_pos hε two_pos))
      have hcancel : (ε / 2) * (2 / ε) = 1 := by field_simp
      calc ‖g x‖ = ((ε / 2) * (2 / ε)) * ‖g x‖ := by rw [hcancel, one_mul]
        _ = (ε / 2) * ((2 / ε) * ‖g x‖) := by ring
        _ ≤ (ε / 2) * 1 := hmul
        _ = ε / 2 := mul_one _
    simpa [WeakDual.seminormFamily_apply] using lt_of_le_of_lt hgx (half_lt_self hε)
  exact hsub hmem_ball hg

private lemma step_finset [DecidableEq E] (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    (f₀ : WeakDual ℝ E) {n : ℕ} (hn : 1 ≤ n)
    (G : Finset E) (hG : ∀ g ∈ shiftedSlice S f₀ n, ∃ x ∈ G, 1 < ‖g x‖) :
    ∃ F : Finset E, (∀ x ∈ F, ‖x‖ ≤ (n : ℝ)⁻¹) ∧
      ∀ g ∈ shiftedSlice S f₀ ((n : ℝ) + 1), ∃ x ∈ G ∪ F, 1 < ‖g x‖ := by
  by_contra hno
  push Not at hno
  let B : Type := {x : E // ‖x‖ ≤ (n : ℝ)⁻¹}
  let Z : Finset B → Set (WeakDual ℝ E) := fun F =>
    shiftedSlice S f₀ ((n : ℝ) + 1) ∩
      WeakDual.polar ℝ (G : Set E) ∩
      WeakDual.polar ℝ ((F.image Subtype.val : Finset E) : Set E)
  have hclosed : ∀ F : Finset B, IsClosed (Z F) := fun F =>
    ((isClosed_shiftedSlice S hS1 f₀ (by positivity)).inter (WeakDual.isClosed_polar ℝ _)).inter
      (WeakDual.isClosed_polar ℝ _)
  have hcompact : ∀ F : Finset B, IsCompact (Z F) := fun F =>
    (isCompact_shiftedSlice S hS1 f₀ (by positivity)).of_isClosed_subset (hclosed F)
      (fun g hg => hg.1.1)
  have hnonempty : ∀ F : Finset B, (Z F).Nonempty := by
    intro F
    have hFsub : ∀ x ∈ F.image Subtype.val, ‖x‖ ≤ (n : ℝ)⁻¹ := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    obtain ⟨g, hg, hgle⟩ := hno (F.image Subtype.val) hFsub
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · intro x hx
      exact hgle x (Finset.mem_union_left _ hx)
    · intro x hx
      exact hgle x (Finset.mem_union_right _ hx)
  have hdir : Directed (· ⊇ ·) Z := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro g ⟨⟨hg1, hg2⟩, hg3⟩
      refine ⟨⟨hg1, hg2⟩, fun x hx => hg3 x ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hy)
    · intro g ⟨⟨hg1, hg2⟩, hg3⟩
      refine ⟨⟨hg1, hg2⟩, fun x hx => hg3 x ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hy)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Z hdir hnonempty hcompact hclosed
  have hg0 := mem_iInter.mp hg ∅
  have hgS : g + f₀ ∈ S := hg0.1.1.1
  have hgG : ∀ x ∈ G, ‖g x‖ ≤ 1 := hg0.1.2
  have hgnorm : ‖g.toStrongDual‖ ≤ (n : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n)
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let c : ℝ := ((n : ℝ) * ‖y‖)⁻¹
      have hcpos : 0 < c := inv_pos.mpr (mul_pos hnpos hypos)
      have hcy : ‖c • y‖ ≤ (n : ℝ)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
        have : c * ‖y‖ = (n : ℝ)⁻¹ := by
          dsimp [c]
          field_simp [hnpos.ne', hypos.ne']
        exact le_of_eq this
      have hmemF := mem_iInter.mp hg ({⟨c • y, hcy⟩} : Finset B)
      have hle1 : ‖g (c • y)‖ ≤ 1 := by
        apply hmemF.2 (c • y)
        simp
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos] at hle1
      have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt (mul_pos hnpos hypos))
      have hcancel : ((n : ℝ) * ‖y‖) * c = 1 := mul_inv_cancel₀ (mul_pos hnpos hypos).ne'
      calc ‖g.toStrongDual y‖
          = (((n : ℝ) * ‖y‖) * c) * ‖g y‖ := by rw [hcancel, one_mul]; rfl
        _ = ((n : ℝ) * ‖y‖) * (c * ‖g y‖) := by ring
        _ ≤ ((n : ℝ) * ‖y‖) * 1 := hmul
        _ = (n : ℝ) * ‖y‖ := mul_one _
  obtain ⟨x, hxG, hlt⟩ := hG g ⟨hgS, hgnorm⟩
  linarith [hgG x hxG]

private def buildSeq [DecidableEq E] (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    {f₀ : WeakDual ℝ E} (hf₀ : f₀ ∉ S) :
    ∀ n : ℕ,
      { p : Finset E × Finset E //
        (n ≠ 0 → ∀ x ∈ p.1, ‖x‖ ≤ (n : ℝ)⁻¹) ∧
        (∀ g ∈ shiftedSlice S f₀ ((n : ℝ) + 1), ∃ x ∈ p.2, 1 < ‖g x‖) }
  | 0 =>
    let hbase := base_finset S hS1 hf₀
    let F₀ := Classical.choose hbase
    have hF₀ := Classical.choose_spec hbase
    ⟨(F₀, F₀), fun h => (h rfl).elim, by simpa using hF₀⟩
  | n + 1 =>
    let prev := buildSeq S hS1 hf₀ n
    have hstep := step_finset S hS1 f₀ (Nat.succ_pos n) prev.1.2 (by
      simpa [Nat.cast_add, Nat.cast_one] using prev.2.2)
    let F := Classical.choose hstep
    have hF := Classical.choose_spec hstep
    ⟨(F, prev.1.2 ∪ F),
      fun _ x hx => by simpa [F, Nat.cast_add, Nat.cast_one] using hF.1 x hx,
      by simpa [F, Nat.cast_add, Nat.cast_one] using hF.2⟩

private lemma exists_null_seq_separating (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}))
    {f₀ : WeakDual ℝ E} (hf₀ : f₀ ∉ S) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 0) ∧
      ∀ g : WeakDual ℝ E, g + f₀ ∈ S → ∃ m : ℕ, 1 < ‖g (u m)‖ := by
  classical
  let Fseq : ℕ → Finset E := fun n => (buildSeq S hS1 hf₀ n).1.1
  let Gseq : ℕ → Finset E := fun n => (buildSeq S hS1 hf₀ n).1.2
  have hG0 : Gseq 0 = Fseq 0 := rfl
  have hGsucc : ∀ n, Gseq (n + 1) = Gseq n ∪ Fseq (n + 1) := fun _ => rfl
  have hG_sub : ∀ n : ℕ, ∀ x ∈ Gseq n, ∃ k ≤ n, x ∈ Fseq k := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [hG0] at hx
      exact ⟨0, le_refl 0, hx⟩
    | succ n ih =>
      intro x hx
      rw [hGsucc] at hx
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨k, hk, hxk⟩ := ih x h
        exact ⟨k, le_trans hk (Nat.le_succ n), hxk⟩
      · exact ⟨n + 1, le_refl _, h⟩
  let L : ℕ → List E := fun n =>
    if (Fseq n).toList = [] then [0] else (Fseq n).toList
  have hL_pos : ∀ n : ℕ, 0 < (L n).length := by
    intro n
    dsimp [L]
    split_ifs with h
    · simp
    · exact List.length_pos_of_ne_nil h
  have hL_mem : ∀ n : ℕ, ∀ x ∈ Fseq n, x ∈ L n := by
    intro n x hx
    dsimp [L]
    have hmem : x ∈ (Fseq n).toList := Finset.mem_toList.mpr hx
    have hne : (Fseq n).toList ≠ [] := List.ne_nil_of_mem hmem
    rw [if_neg hne]
    exact hmem
  have hL_norm : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ L n, ‖x‖ ≤ (n : ℝ)⁻¹ := by
    intro n hn x hx
    dsimp [L] at hx
    split_ifs at hx with h
    · simp only [List.mem_singleton] at hx
      subst hx
      simp [inv_nonneg, Nat.cast_nonneg]
    · exact (buildSeq S hS1 hf₀ n).2.1 (by omega) x (Finset.mem_toList.mp hx)
  let off : ℕ → ℕ := Nat.rec 0 (fun n acc => acc + (L n).length)
  have hoff_zero : off 0 = 0 := rfl
  have hoff_succ : ∀ n, off (n + 1) = off n + (L n).length := fun _ => rfl
  have hoff_strictMono : StrictMono off := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hoff_succ]
    have := hL_pos n
    omega
  have hoff_ge : ∀ n, n ≤ off n := by
    intro n
    induction n with
    | zero => exact le_refl 0
    | succ n ih =>
      rw [hoff_succ]
      have := hL_pos n
      omega
  have hblock : ∀ m : ℕ, ∃ n : ℕ, off n ≤ m ∧ m < off (n + 1) := by
    intro m
    have hex : ∃ n : ℕ, m < off (n + 1) :=
      ⟨m, lt_of_le_of_lt (hoff_ge m) (hoff_strictMono (Nat.lt_succ_self m))⟩
    have hn_lt : m < off (Nat.find hex + 1) := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, hn_lt⟩
    cases hn_eq : Nat.find hex with
    | zero => rw [hoff_zero]; exact Nat.zero_le m
    | succ k =>
      have hlt_find : k < Nat.find hex := by omega
      have hnot : ¬ (m < off (k + 1)) := Nat.find_min hex hlt_find
      omega
  let idxN : ℕ → ℕ := fun m => Classical.choose (hblock m)
  have hidxN : ∀ m, off (idxN m) ≤ m ∧ m < off (idxN m + 1) := fun m =>
    Classical.choose_spec (hblock m)
  let u : ℕ → E := fun m =>
    (L (idxN m)).get ⟨m - off (idxN m), by
      have h := hidxN m
      rw [hoff_succ] at h
      omega⟩
  refine ⟨u, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    let N' := max N 1
    refine ⟨off N', fun m hm => ?_⟩
    rw [dist_zero_right]
    have hN'_ge : N' ≤ idxN m := by
      by_contra hlt
      push Not at hlt
      have h1 : idxN m + 1 ≤ N' := by omega
      have h2 : off (idxN m + 1) ≤ off N' := hoff_strictMono.monotone h1
      have h3 := (hidxN m).2
      omega
    have h1 : 1 ≤ idxN m := le_trans (le_max_right N 1) hN'_ge
    have hmem : u m ∈ L (idxN m) := List.get_mem _ _
    have hnorm : ‖u m‖ ≤ ((idxN m : ℕ) : ℝ)⁻¹ := hL_norm (idxN m) h1 (u m) hmem
    have hNpos : (0 : ℝ) < (N' : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    have hinv_le : ((idxN m : ℕ) : ℝ)⁻¹ ≤ (N' : ℝ)⁻¹ :=
      inv_anti₀ hNpos (Nat.cast_le.mpr hN'_ge)
    have hN'_lt : (N' : ℝ)⁻¹ < ε := by
      have hgt : ε⁻¹ < (N' : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
      have := inv_strictAnti₀ (inv_pos.mpr hε) hgt
      simpa using this
    exact lt_of_le_of_lt (le_trans hnorm hinv_le) hN'_lt
  · intro g hgS
    let n : ℕ := Nat.ceil ‖g.toStrongDual‖
    have hgslice : g ∈ shiftedSlice S f₀ ((n : ℝ) + 1) := by
      refine ⟨hgS, ?_⟩
      have := Nat.le_ceil ‖g.toStrongDual‖
      linarith
    obtain ⟨x, hxG, hlt⟩ := (buildSeq S hS1 hf₀ n).2.2 g hgslice
    obtain ⟨k, _, hxk⟩ := hG_sub n x hxG
    have hxL : x ∈ L k := hL_mem k x hxk
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxL
    let m := off k + i.val
    have hm_ge : off k ≤ m := Nat.le_add_right _ _
    have hm_lt : m < off (k + 1) := by
      rw [hoff_succ]
      exact Nat.add_lt_add_left i.isLt _
    have hidx_eq : idxN m = k := by
      have h := hidxN m
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hle : off (idxN m + 1) ≤ off k :=
          hoff_strictMono.monotone (show idxN m + 1 ≤ k by omega)
        omega
      · have hle : off (k + 1) ≤ off (idxN m) :=
          hoff_strictMono.monotone (show k + 1 ≤ idxN m by omega)
        omega
    refine ⟨m, ?_⟩
    have hum : u m = (L k).get i := by
      dsimp [u]
      generalize_proofs hpf
      have hsub : m - off (idxN m) = i.val := by
        rw [hidx_eq]
        exact Nat.add_sub_cancel_left _ _
      revert hpf hsub
      rw [hidx_eq]
      intro hpf hsub
      exact congrArg (L k).get (Fin.ext hsub)
    rwa [hum]

private def basisVec (m : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℕ => if k = m then (1 : ℝ) else 0) 1
    (fun k => by split_ifs <;> simp)

private lemma basisVec_apply (m k : ℕ) : basisVec m k = if k = m then (1 : ℝ) else 0 := rfl

private lemma sum_basisVec_apply (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range N, a m • basisVec m) k = if k < N then a k else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    change (∑ m ∈ Finset.range N, a m • basisVec m) k + a N * basisVec N k = _
    rw [ih, basisVec_apply]
    by_cases hk : k < N
    · have hne : k ≠ N := ne_of_lt hk
      have hlt : k < N + 1 := Nat.lt_succ_of_lt hk
      simp [hk, hne, hlt]
    · by_cases heq : k = N
      · subst heq
        simp
      · have hnot : ¬ k < N + 1 := by omega
        simp [hk, heq, hnot]

private lemma tendsto_sum_basisVec (φ : BoundedContinuousFunction ℕ ℝ)
    (h0 : Tendsto (fun m => φ m) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, (φ m) • basisVec m) atTop (𝓝 φ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N₀, hN₀⟩ := h0 (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ m ∈ Finset.range N, (φ m) • basisVec m) - φ‖ ≤ ε / 2 := by
    rw [BoundedContinuousFunction.norm_le (le_of_lt (half_pos hε))]
    intro k
    change ‖(∑ m ∈ Finset.range N, (φ m) • basisVec m) k - φ k‖ ≤ ε / 2
    rw [sum_basisVec_apply]
    split_ifs with hk
    · simp [le_of_lt (half_pos hε)]
    · have hkge : N₀ ≤ k := by omega
      have hdist := hN₀ k hkge
      rw [dist_zero_right] at hdist
      simpa using le_of_lt hdist
  exact lt_of_le_of_lt hle (half_lt_self hε)

private lemma summable_abs_dual_basis (ψ : StrongDual ℝ (BoundedContinuousFunction ℕ ℝ)) :
    Summable (fun m : ℕ => |ψ (basisVec m)|) := by
  refine summable_of_sum_range_le (c := ‖ψ‖) (fun m => abs_nonneg _) ?_
  intro N
  let v : BoundedContinuousFunction ℕ ℝ :=
    ∑ m ∈ Finset.range N, (if 0 ≤ ψ (basisVec m) then (1 : ℝ) else -1) • basisVec m
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    rw [sum_basisVec_apply]
    split_ifs <;> simp
  have hψv : ψ v = ∑ m ∈ Finset.range N, |ψ (basisVec m)| := by
    dsimp [v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul, smul_eq_mul]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  calc ∑ m ∈ Finset.range N, |ψ (basisVec m)|
      = ψ v := hψv.symm
    _ ≤ |ψ v| := le_abs_self _
    _ = ‖ψ v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ψ‖ * ‖v‖ := ψ.le_opNorm v
    _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg ψ)
    _ = ‖ψ‖ := mul_one _

private def evalSeq (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) :
    WeakDual ℝ E →ₗ[ℝ] BoundedContinuousFunction ℕ ℝ where
  toFun g :=
    let hlim : Tendsto (fun m => g (u m)) atTop (𝓝 0) := by
      have hc := g.toStrongDual.continuous.tendsto (0 : E)
      rw [map_zero] at hc
      exact hc.comp hu
    have hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖g (u m)‖ ≤ M := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      refine ⟨max M 0, fun m => ?_⟩
      have hm : g (u m) ∈ closedBall (0 : ℝ) M := hM (mem_range_self m)
      rw [mem_closedBall_zero_iff] at hm
      exact le_trans hm (le_max_left _ _)
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun m => g (u m)) (Classical.choose hbdd) (Classical.choose_spec hbdd)
  map_add' g₁ g₂ := by
    ext m
    rfl
  map_smul' r g := by
    ext m
    rfl

private lemma evalSeq_apply (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) (g : WeakDual ℝ E) (m : ℕ) :
    evalSeq u hu g m = g (u m) := rfl

private lemma evalSeq_tendsto_zero (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) (g : WeakDual ℝ E) :
    Tendsto (fun m => evalSeq u hu g m) atTop (𝓝 0) := by
  have hc := g.toStrongDual.continuous.tendsto (0 : E)
  rw [map_zero] at hc
  exact hc.comp hu

private theorem krein_smulian_real [CompleteSpace E] (S : Submodule ℝ (WeakDual ℝ E))
    (hS1 : IsClosed ((S : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1})) :
    IsClosed (S : Set (WeakDual ℝ E)) := by
  rw [← closure_subset_iff_isClosed]
  intro f₀ hf₀cl
  by_contra hf₀
  obtain ⟨u, hu, hsep⟩ := exists_null_seq_separating S hS1 hf₀
  let Φ := evalSeq u hu
  let W : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := S.map Φ
  let Wbar : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := W.topologicalClosure
  have hnot : Φ f₀ ∉ (Wbar : Set (BoundedContinuousFunction ℕ ℝ)) := by
    intro hmem
    change Φ f₀ ∈ closure (W : Set (BoundedContinuousFunction ℕ ℝ)) at hmem
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
    obtain ⟨f, hfS, rfl⟩ := hw
    have hgf : (f - f₀) + f₀ ∈ S := by simpa using hfS
    obtain ⟨m, hm⟩ := hsep (f - f₀) hgf
    have hle : ‖(f - f₀) (u m)‖ ≤ dist (Φ f₀) (Φ f) := by
      rw [dist_comm, dist_eq_norm]
      have hcoord : (Φ f - Φ f₀) m = (f - f₀) (u m) := rfl
      rw [← hcoord]
      exact BoundedContinuousFunction.norm_coe_le_norm (Φ f - Φ f₀) m
    linarith
  obtain ⟨ψ, t, hltW, hgtf₀⟩ :=
    geometric_hahn_banach_closed_point Wbar.convex W.isClosed_topologicalClosure hnot
  have hψ_zero : ∀ w ∈ Wbar, ψ w = 0 := by
    intro w hw
    by_contra hne
    have hscale : ∀ c : ℝ, ψ (c • w) < t := fun c => hltW (c • w) (Wbar.smul_mem c hw)
    have hbig := hscale ((|t| + 1) / ψ w)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hbig
    linarith [le_abs_self t]
  have hψ_pos : 0 < ψ (Φ f₀) := by
    have h0 : ψ 0 < t := hltW 0 Wbar.zero_mem
    rw [map_zero] at h0
    exact lt_trans h0 hgtf₀
  let c : ℕ → ℝ := fun m => ψ (basisVec m)
  have hc_sum : Summable (fun m => |c m|) := summable_abs_dual_basis ψ
  have hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖u m‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto u hu).subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun m => ?_⟩
    have hm : u m ∈ closedBall (0 : E) M := hM (mem_range_self m)
    rw [mem_closedBall_zero_iff] at hm
    exact le_trans hm (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hu_bdd
  have hsum_u : Summable (fun m => c m • u m) := by
    apply Summable.of_norm_bounded (g := fun m => M * |c m|) (hc_sum.mul_left M)
    intro m
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM m) (abs_nonneg _)
  let x₀ : E := ∑' m, c m • u m
  have heval_eq : ∀ g : WeakDual ℝ E, g x₀ = ψ (Φ g) := by
    intro g
    have h1 : Tendsto (fun N => ∑ m ∈ Finset.range N, c m * g (u m)) atTop (𝓝 (g x₀)) := by
      have hhas := (g.toStrongDual.hasSum hsum_u.hasSum).tendsto_sum_nat
      simpa [map_smul, smul_eq_mul] using hhas
    have h2 : Tendsto (fun N => ∑ m ∈ Finset.range N, c m * g (u m)) atTop (𝓝 (ψ (Φ g))) := by
      have hlim := (ψ.continuous.tendsto (Φ g)).comp
        (tendsto_sum_basisVec (Φ g) (evalSeq_tendsto_zero u hu g))
      have hfun : (fun N => ψ (∑ m ∈ Finset.range N, (Φ g m) • basisVec m)) =
          (fun N => ∑ m ∈ Finset.range N, c m * g (u m)) := by
        ext N
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [map_smul, smul_eq_mul, evalSeq_apply, mul_comm]
      exact hlim.congr (fun N => congrFun hfun N)
    exact tendsto_nhds_unique h1 h2
  have hopen : IsOpen {g : WeakDual ℝ E | g x₀ ≠ 0} :=
    isOpen_ne.preimage (WeakDual.eval_continuous x₀)
  have hf₀_mem : f₀ ∈ {g : WeakDual ℝ E | g x₀ ≠ 0} := by
    change f₀ x₀ ≠ 0
    rw [heval_eq]
    exact hψ_pos.ne'
  obtain ⟨f, hf_open, hfS⟩ := mem_closure_iff.mp hf₀cl _ hopen hf₀_mem
  have hf_zero : f x₀ = 0 := by
    rw [heval_eq]
    exact hψ_zero (Φ f) (W.le_topologicalClosure ⟨f, hfS, rfl⟩)
  exact hf_open hf_zero

end RealCase

end OMA.Proof_mo_413401_R1_H2

end

theorem OMA.solution : OMA.R_mo_413401_R1.H2 := by
  intro 𝕜 _ E _ _ _ S hS1
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let e : WeakDual ℝ E ≃L[ℝ] WeakDual 𝕜 E := WeakDual.extendRCLikeL (𝕜 := 𝕜) (F := E)
  let S' : Submodule ℝ (WeakDual ℝ E) := (S.restrictScalars ℝ).comap e.toLinearMap
  have hS'1 : IsClosed ((S' : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}) := by
    have heq : ((S' : Set (WeakDual ℝ E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}) =
        e ⁻¹' ((S : Set (WeakDual 𝕜 E)) ∩ {y | ‖y.toStrongDual‖ ≤ 1}) := by
      ext x
      simp only [S', mem_inter_iff, SetLike.mem_coe, Submodule.mem_comap,
        Submodule.restrictScalars_mem, mem_ofPred_eq, mem_preimage]
      have hnorm : ‖(e x).toStrongDual‖ = ‖x.toStrongDual‖ := by
        change ‖x.toStrongDual.extendRCLike‖ = ‖x.toStrongDual‖
        exact StrongDual.norm_extendRCLike x.toStrongDual
      rw [hnorm]
      rfl
    rw [heq]
    exact hS1.preimage e.continuous
  have hS'_closed : IsClosed (S' : Set (WeakDual ℝ E)) :=
    OMA.Proof_mo_413401_R1_H2.krein_smulian_real S' hS'1
  have heqS : (S : Set (WeakDual 𝕜 E)) = e.symm ⁻¹' (S' : Set (WeakDual ℝ E)) := by
    ext y
    simp only [S', SetLike.mem_coe, mem_preimage, Submodule.mem_comap,
      Submodule.restrictScalars_mem]
    change y ∈ S ↔ e (e.symm y) ∈ S
    rw [e.apply_symm_apply]
  rw [heqS]
  exact hS'_closed.preimage e.symm.continuous
