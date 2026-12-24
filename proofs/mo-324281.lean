import OMAStatements.S_mo_324281

open OMA.S_mo_324281 Matrix Finset
open scoped BigOperators

namespace OMA.P_mo_324281

variable {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]

private abbrev Rank (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P] (n : ℕ) :=
  ↥({x : P | grade ℕ x = n} : Set P)

private theorem step {x y : P} (h : x ⋖ y) : grade ℕ x + 1 = grade ℕ y :=
  Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)

private theorem extend {r : ℕ} (hr : 0 < r)
    (hf : ∀ n, Set.Finite {x : P | grade ℕ x = n})
    (hc : ∀ x y : P, x ≠ y →
      {z : P | z ⋖ x ∧ z ⋖ y}.ncard = {z : P | x ⋖ z ∧ y ⋖ z}.ncard)
    (hd : ∀ x : P, {z : P | x ⋖ z}.ncard = {z : P | z ⋖ x}.ncard + r)
    {a b : P} (hab : a ⋖ b) (hb : ∀ x, x ⋖ b → x = a)
    (ha : {x : P | x ⋖ a}.ncard ≤ 1) :
    ∃ c, b ⋖ c ∧ ∀ x, x ⋖ c → x = b := by
  classical
  have fu (x : P) : Set.Finite {y : P | x ⋖ y} :=
    (hf _).subset fun _ h => (step h).symm
  have down : {x : P | x ⋖ b} = {a} := by
    ext x
    exact ⟨hb x, fun h => (Set.mem_singleton_iff.mp h).symm ▸ hab⟩
  by_contra! h
  have bad (z : P) (hz : z ∈ {y : P | b ⋖ y}) : ∃ d, d ⋖ z ∧ d ≠ b := h z hz
  let f (z : P) : P := if hz : b ⋖ z then (bad z hz).choose else b
  have fs {z : P} (hz : b ⋖ z) : f z ⋖ z ∧ f z ≠ b := by
    simpa [f, hz] using (bad z hz).choose_spec
  have bound {d : P} (hne : d ≠ b) :
      {z : P | b ⋖ z ∧ d ⋖ z}.ncard ≤ 1 := by
    rw [← hc b d hne.symm]
    exact (Set.ncard_le_ncard (fun x hx => hb x hx.1) (Set.finite_singleton a)).trans_eq
      (Set.ncard_singleton a)
  have maps (z : P) (hz : z ∈ {y : P | b ⋖ y}) :
      f z ∈ {d : P | a ⋖ d} \ {b} := by
    refine ⟨?_, (fs hz).2⟩
    have hp : 0 < {w : P | b ⋖ w ∧ f z ⋖ w}.ncard :=
      (Set.ncard_pos ((fu b).subset fun _ h => h.1)).2 ⟨z, hz, (fs hz).1⟩
    rw [← hc b (f z) (fs hz).2.symm] at hp
    obtain ⟨x, hxb, hxf⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hp)
    exact hb x hxb ▸ hxf
  have inj : Set.InjOn f {y : P | b ⋖ y} := by
    intro z hz w hw he
    exact (Set.ncard_le_one_iff ((fu b).subset fun _ h => h.1)).1
      (bound (fs hz).2) ⟨hz, (fs hz).1⟩ ⟨hw, he ▸ (fs hw).1⟩
  have hle := Set.ncard_le_ncard_of_injOn f maps inj ((fu a).subset Set.sdiff_subset)
  have hadd := Set.ncard_sdiff_singleton_add_one (s := {y : P | a ⋖ y}) hab (fu a)
  rw [hd b, down, Set.ncard_singleton] at hle
  have hdeg := hd a
  omega

private theorem chain {r : ℕ} (h : IsDifferential r P) (n : ℕ) :
    ∃ a b : P, grade ℕ a = n ∧ a ⋖ b ∧
      (∀ x, x ⋖ b → x = a) ∧ {x : P | x ⋖ a}.ncard ≤ 1 ∧
      (0 < n → 0 < {x : P | x ⋖ a}.ncard) := by
  rcases h with ⟨hr, hf, hc, hd⟩
  induction n with
  | zero =>
    have h0 : {x : P | x ⋖ (⊥ : P)} = ∅ := by ext x; simp [CovBy, not_lt_bot]
    have hp := hd (⊥ : P)
    rw [h0, Set.ncard_empty, zero_add] at hp
    obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (hp.symm ▸ Nat.ne_of_gt hr)
    refine ⟨⊥, b, grade_bot, hb, ?_, by simp [h0], by omega⟩
    intro x hx
    by_contra hn
    exact hb.2 (bot_lt_iff_ne_bot.mpr hn) hx.1
  | succ n ih =>
    obtain ⟨a, b, hn, hab, hb, ha, _⟩ := ih
    obtain ⟨c, hbc, hc'⟩ := extend hr hf hc hd hab hb ha
    have he : {x : P | x ⋖ b} = {a} := by
      ext x
      exact ⟨hb x, fun hx => (Set.mem_singleton_iff.mp hx).symm ▸ hab⟩
    exact ⟨b, c, (step hab).symm.trans (congrArg (· + 1) hn), hbc, hc',
      by simp [he], by simp [he]⟩

private theorem count {n : ℕ} [Fintype (Rank P n)] (q : P → Prop)
    [DecidablePred q] (hs : ∀ x, q x → grade ℕ x = n) :
    (∑ x : Rank P n, if q x.val then (1 : ℝ) else 0) = {x | q x}.ncard := by
  let s : Set P := {x | q x}
  let e : {x : Rank P n // q x.val} ≃ s :=
    ⟨fun x => ⟨x.val.val, x.property⟩, fun x => ⟨⟨x.val, hs _ x.property⟩, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  letI : Fintype s := Fintype.ofEquiv _ e
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e, Set.fintypeCard_eq_ncard]

private noncomputable def incidence (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P] (n : ℕ) :
    Matrix (Rank P (n+1)) (Rank P n) ℝ :=
  fun x y => by classical exact if y.val ⋖ x.val then 1 else 0

end OMA.P_mo_324281

open OMA.P_mo_324281

theorem OMA.solution : type_of% @OMA.S_mo_324281.main := by
  classical
  intro r P _ _ _ h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  letI (i : ℕ) : Fintype (Rank P i) := (h.2.1 i).fintype
  let M := incidence P (k+1)
  let N := incidence P k
  have gram : Mᵀ * M = N * Nᵀ + (r : ℝ) • 1 := by
    ext x y
    simp only [M, N, mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases he : x = y
    · subst y
      simp only [incidence, one_apply_eq, mul_one, ite_mul, one_mul, zero_mul,
        ← ite_and, and_self]
      erw [count (n := k+1+1) (fun z => x.val ⋖ z) (fun z hz => (step hz).symm.trans (congrArg (· + 1) x.property)),
        count (n := k) (fun z => z ⋖ x.val) (fun z hz => by have hh := step hz; have hg : grade ℕ x.val = k+1 := x.property; omega)]
      exact_mod_cast h.2.2.2 x.val
    · rw [one_apply_ne he, mul_zero, add_zero]
      simp only [incidence, ite_mul, one_mul, zero_mul, ← ite_and]
      erw [count (n := k+1+1) (fun z => x.val ⋖ z ∧ y.val ⋖ z) (fun z hz => (step hz.1).symm.trans (congrArg (· + 1) x.property)),
        count (n := k) (fun z => z ⋖ x.val ∧ z ⋖ y.val)
          (fun z hz => by have hh := step hz.1; have hg : grade ℕ x.val = k+1 := x.property; omega),
        h.2.2.1 x.val y.val (fun hh => he (Subtype.ext hh))]
  have norms (v : Rank P (k+1) → ℝ) :
      ∑ x, v x * v x ≤ ∑ x, (M *ᵥ v) x * (M *ᵥ v) x := by
    have eqn := congrArg (fun A => v ⬝ᵥ (A *ᵥ v)) gram
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, add_mulVec, ← mulVec_mulVec,
      dotProduct_add, ← transpose_transpose N, dotProduct_transpose_mulVec,
      transpose_transpose, Matrix.smul_mulVec, one_mulVec, dotProduct_smul] at eqn
    simp only [dotProduct, smul_eq_mul] at eqn
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast h.1
    have hs (i : ℕ) (v : Rank P i → ℝ) : 0 ≤ ∑ x, v x * v x :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith [hs k (Nᵀ *ᵥ v), mul_nonneg (sub_nonneg.mpr hr) (hs _ v)]
  let U := M.mulVecLin
  have hker (v : Rank P (k+1) → ℝ) (hv : U v = 0) : v = 0 := by
    have hz := norms v
    change M *ᵥ v = 0 at hv
    rw [hv] at hz
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hz
    ext x
    have := (single_le_sum (f := fun y => v y * v y)
      (fun _ _ => mul_self_nonneg _) (mem_univ x)).trans hz
    exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))
  have hi : Function.Injective U :=
    (LinearMap.ker_eq_bot).mp (LinearMap.ker_eq_bot'.mpr hker)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  by_contra! hle'
  have he : Module.finrank ℝ (Rank P (k+1) → ℝ) = Module.finrank ℝ (Rank P (k+1+1) → ℝ) := by
    apply le_antisymm hle
    simp only [Module.finrank_fintype_fun_eq_card]
    change Fintype.card ({x : P | grade ℕ x = k+1+1} : Set P) ≤
      Fintype.card ({x : P | grade ℕ x = k+1} : Set P)
    simpa only [Set.fintypeCard_eq_ncard, rankSize] using hle'
  have surj := (U.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  obtain ⟨a, b, ha, hab, hb, _, hpos⟩ := chain h (k+1)
  let A : Rank P (k+1) := ⟨a, ha⟩
  let B : Rank P (k+1+1) := ⟨b, (step hab).symm.trans (congrArg (· + 1) ha)⟩
  obtain ⟨v, hv⟩ := surj (Pi.single B 1)
  change M *ᵥ v = _ at hv
  have va : v A = 1 := by
    have hh := congrFun hv B
    rw [Pi.single_eq_same] at hh
    unfold mulVec dotProduct at hh
    refine Eq.trans ?_ hh
    symm
    rw [sum_eq_single A]
    · simp [M, incidence, A, B, hab]
    · intro x _ hx
      have hh : ¬ x.val ⋖ b := fun hc => hx (Subtype.ext (hb _ hc))
      simp [M, incidence, B, hh]
    · simp
  have vs := norms v
  rw [hv, sum_eq_single B] at vs
  · simp only [Pi.single_eq_same, one_mul] at vs
    have hvz (x : Rank P (k+1)) (hx : x ≠ A) : v x = 0 := by
      have hh : ∑ y ∈ ({A, x} : Finset _), v y * v y ≤ ∑ y, v y * v y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _
      simp [hx, Ne.symm hx, va] at hh
      nlinarith [hh.trans vs, sq_nonneg (v x)]
    have lt : 1 < {x : P | a ⋖ x}.ncard := by
      have hp := h.2.2.2 a
      have := hpos (by omega)
      have := h.1
      omega
    obtain ⟨c, hac, hcb⟩ := Set.exists_ne_of_one_lt_ncard lt b
    let C : Rank P (k+1+1) := ⟨c, (step hac).symm.trans (congrArg (· + 1) ha)⟩
    have hCB : C ≠ B := fun hh => hcb (congrArg Subtype.val hh)
    have hh := congrFun hv C
    rw [Pi.single_eq_of_ne hCB] at hh
    unfold mulVec dotProduct at hh
    rw [sum_eq_single A] at hh
    · change (if a ⋖ c then (1 : ℝ) else 0) * v A = 0 at hh
      simp only [va, mul_one, ite_eq_right_iff, one_ne_zero, imp_false] at hh
      exact hh hac
    · intro x _ hx
      simp [hvz x hx]
    · simp
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · simp
