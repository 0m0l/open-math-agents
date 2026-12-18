import OMAStatements.S_mo_373895

open OMA.S_mo_373895

namespace OMA.P_mo_373895

lemma vval (n : ℕ) : ((vertex n : X) : ℝ) = 1 / ((n:ℝ) + 1) := rfl

lemma pval : ((p : X) : ℝ) = 0 := rfl

lemma vpos (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity

lemma vanti (n m : ℕ) (h : n ≤ m) : 1 / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
  apply one_div_le_one_div_of_le (by positivity)
  have : (n:ℝ) ≤ m := by exact_mod_cast h
  linarith

lemma maxval (a b : X) : ((max a b : X) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Subtype.coe_le_coe.mpr h)]
  · rw [max_eq_left h, max_eq_left (Subtype.coe_le_coe.mpr h)]

lemma qval (n : ℕ) (x : X) : ((q n x : X) : ℝ) = max (1 / ((n:ℝ) + 1)) (x : ℝ) := by
  rw [q, maxval, vval]

lemma maxiff (v x y : ℝ) : max v x = max v y ↔ x = y ∨ (x ≤ v ∧ y ≤ v) := by
  constructor
  · intro h
    rcases le_total x v with hx | hx <;> rcases le_total y v with hy | hy
    · exact Or.inr ⟨hx, hy⟩
    · rw [max_eq_left hx, max_eq_right hy] at h
      exact Or.inr ⟨hx, by linarith⟩
    · rw [max_eq_right hx, max_eq_left hy] at h
      exact Or.inr ⟨by linarith, hy⟩
    · rw [max_eq_right hx, max_eq_right hy] at h
      exact Or.inl h
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [max_eq_left hx, max_eq_left hy]

lemma inj_real (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, max (1 / ((n:ℝ) + 1)) x = max (1 / ((n:ℝ) + 1)) y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_lt hx hlt)
    have h0 := h n
    rw [max_eq_right hn.le] at h0
    have h1 : max (1 / ((n:ℝ) + 1)) x < y := max_lt hn hlt
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_lt hy hlt)
    have h0 := h n
    rw [max_eq_right hn.le] at h0
    have h1 : max (1 / ((n:ℝ) + 1)) y < x := max_lt hn hlt
    linarith

lemma surj_real (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n = max (1 / ((n:ℝ) + 1)) (a (n+1)))
    (hv : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ a n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ a 0 ∧ ∀ n : ℕ, max (1 / ((n:ℝ) + 1)) r = a n := by
  have chain : ∀ k n, a n = max (1 / ((n:ℝ) + 1)) (a (n+k)) := by
    intro k
    induction k with
    | zero => intro n; rw [Nat.add_zero, max_eq_right (hv n)]
    | succ k ih =>
      intro n
      rw [show n + (k+1) = (n+k) + 1 by omega, ih n, ha (n+k), ← max_assoc,
        max_eq_left (vanti n (n+k) (by omega))]
  by_cases hex : ∃ n : ℕ, 1 / ((n:ℝ) + 1) < a n
  · obtain ⟨n0, hn0⟩ := hex
    refine ⟨a n0, by linarith [vpos n0, hv n0], ?_, ?_⟩
    · have h0 := chain n0 0
      rw [Nat.zero_add] at h0
      calc a n0 ≤ max _ (a n0) := le_max_right _ _
        _ = a 0 := h0.symm
    · intro n
      rcases le_total n n0 with h | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        exact (chain k n).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 := chain k n0
        have h2 : a (n0 + k) = a n0 := by
          rcases le_total (a (n0+k)) (1 / ((n0:ℝ) + 1)) with h3 | h3
          · rw [max_eq_left h3] at h1
            exfalso; linarith
          · rw [max_eq_right h3] at h1
            exact h1.symm
        rw [← h2]
        exact max_eq_right (hv _)
  · push_neg at hex
    refine ⟨0, le_refl _, by linarith [hv 0, vpos 0], fun n => ?_⟩
    rw [max_eq_left (vpos n).le]
    exact le_antisymm (hv n) (hex n)

lemma hq (n : ℕ) : Continuous (q n) := by
  apply continuous_induced_rng.2
  have h : (Subtype.val ∘ q n) = fun x : X => max (1 / ((n:ℝ) + 1)) (x : ℝ) := by
    funext x; exact qval n x
  rw [h]
  exact continuous_const.max continuous_subtype_val

noncomputable def F (x : X) : Limit :=
  ⟨fun n => ⟨q n x, x, rfl⟩, fun n => by
    apply Subtype.ext
    show ((q n (q (n+1) x) : X) : ℝ) = ((q n x : X) : ℝ)
    simp only [qval]
    rw [← max_assoc, max_eq_left (vanti n (n+1) (by omega))]⟩

lemma Fcont : Continuous F :=
  Continuous.subtype_mk (continuous_pi fun n => Continuous.subtype_mk (hq n) _) _

lemma Finj : Function.Injective F := by
  intro x y h
  apply Subtype.ext
  apply inj_real _ _ x.2.1 y.2.1
  intro n
  have h0 : ((q n x : X) : ℝ) = ((q n y : X) : ℝ) :=
    congrArg (fun z : Limit => ((z.val n).val : ℝ)) h
  rwa [qval, qval] at h0

lemma Fsurj : Function.Surjective F := by
  intro z
  have ha : ∀ n : ℕ, ((z.val n).val : ℝ) = max (1 / ((n:ℝ) + 1)) ((z.val (n+1)).val : ℝ) := by
    intro n
    rw [← qval, z.2 n]
  have hv : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ ((z.val n).val : ℝ) := by
    intro n
    obtain ⟨y, hy⟩ := (z.val n).2
    rw [← hy, qval]
    exact le_max_left _ _
  obtain ⟨r, h0, h1, hr⟩ := surj_real (fun n => ((z.val n).val : ℝ)) ha hv
  refine ⟨⟨r, h0, le_trans h1 (z.val 0).val.2.2⟩, ?_⟩
  apply Subtype.ext
  funext n
  apply Subtype.ext
  apply Subtype.ext
  show ((q n ⟨r, h0, le_trans h1 (z.val 0).val.2.2⟩ : X) : ℝ) = ((z.val n).val : ℝ)
  rw [qval]
  exact hr n

lemma Kimage (n : ℕ) : (Subtype.val '' K n : Set ℝ) = Set.Icc 0 (1 / ((n:ℝ) + 1)) := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2.1, hx⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨r, h0, le_trans h1 (vertex n).2.2⟩, h1, rfl⟩

lemma vne (n : ℕ) : (⟨vertex n, Or.inr ⟨n, rfl⟩⟩ : V) ≠ ⟨p, Or.inl rfl⟩ := by
  intro h
  have h0 : ((vertex n : X) : ℝ) = ((p : X) : ℝ) := congrArg (fun v : V => ((v.val : X) : ℝ)) h
  rw [vval, pval] at h0
  linarith [vpos n]

end OMA.P_mo_373895

open OMA.P_mo_373895 in
theorem OMA.solution : type_of% @OMA.S_mo_373895.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ⟨⟨p, (vertex n).2.1⟩, ?_⟩, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Kimage]
      exact isCompact_Icc
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Kimage]
      exact isPreconnected_Icc
    · intro x hx
      have h0 : (x : ℝ) ≤ 1 / (((n+1 : ℕ) : ℝ) + 1) := hx
      show (x : ℝ) ≤ 1 / ((n:ℝ) + 1)
      exact le_trans h0 (vanti n (n+1) (by omega))
  · ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      show (x : ℝ) = 0
      by_contra hne
      have hpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have h1 : (x : ℝ) ≤ 1 / ((n:ℝ) + 1) := h n
      linarith
    · rintro rfl n
      exact (vertex n).2.1
  · intro n x y
    rw [Subtype.ext_iff, qval, qval, maxiff, Subtype.ext_iff]
    exact Iff.rfl
  · exact ⟨Fcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨Finj, Fsurj⟩),
      fun x n => rfl⟩
  · have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0, by norm_num, by norm_num⟩)
    exact PathConnectedSpace.joined p (vertex 0)
  · rw [cycle, Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, sub_self]
  · intro hmem
    have key : Submodule.span ℤ (Set.range boundary) ≤
        LinearMap.ker (Finsupp.lapply (R := ℤ) (M := ℤ) (⟨p, Or.inl rfl⟩ : V)) := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, boundary, Finsupp.sub_apply,
        Finsupp.single_apply, Finsupp.single_apply, if_neg (vne n), if_neg (vne (n+1)), sub_self]
    have h0 := key hmem
    rw [LinearMap.mem_ker, Finsupp.lapply_apply, cycle, Finsupp.sub_apply, Finsupp.single_apply,
      Finsupp.single_apply, if_pos rfl, if_neg (vne 0)] at h0
    norm_num at h0
