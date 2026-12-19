import OMAStatements.S_mo_435674

open OMA.S_mo_435674

/-!
Every nonempty finite `T` is parquettable, so the constant algorithm `true` decides the question.

Greedy tiling: enumerate the plane and, whenever the current point `z` is not yet covered, add a
copy of `T` through `z` that avoids the finitely many covered points `C`. Such a copy exists: with
`t0 ∈ T`, use `L = shL r k`, `(x, y) ↦ (x + k (y + r x), y + r x)`, and the translation sending
`L t0` to `z`. For large `r` every nonzero difference `t - t0` gets a nonzero second coordinate
`y + r x`, so for each `t ≠ t0` the image point is injective in `k` and lies in `C` for only
finitely many `k`; any other `k` works.
-/

private def shL (r k : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun v := (v.1 + k * (v.2 + r * v.1), v.2 + r * v.1)
  invFun w := (w.1 - k * w.2, w.2 - r * (w.1 - k * w.2))
  map_add' a b := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c a := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv v := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

private lemma shL_apply (r k : ℤ) (v : Point) :
    shL r k v = (v.1 + k * (v.2 + r * v.1), v.2 + r * v.1) := rfl

private lemma key (T : Finset Point) (hT : T.Nonempty) (C : Finset Point) (z : Point)
    (hz : z ∉ C) : ∃ P : Finset Point, IsPiece T P ∧ z ∈ P ∧ Disjoint P C := by
  obtain ⟨t0, ht0⟩ := hT
  have hS : 0 ≤ ∑ t ∈ T, |(t - t0).2| := Finset.sum_nonneg fun t _ => abs_nonneg _
  set r : ℤ := 1 + ∑ t ∈ T, |(t - t0).2| with hr
  have hrpos : 0 < r := by rw [hr]; linarith
  have hc : ∀ t ∈ T, t ≠ t0 → (t - t0).2 + r * (t - t0).1 ≠ 0 := by
    intro t ht hne h
    have hle : |(t - t0).2| ≤ ∑ s ∈ T, |(s - t0).2| :=
      Finset.single_le_sum (f := fun s => |(s - t0).2|) (fun s _ => abs_nonneg _) ht
    by_cases h1 : (t - t0).1 = 0
    · rw [h1, mul_zero, add_zero] at h
      exact hne (sub_eq_zero.1 (Prod.ext h1 h))
    · have h1' : 1 ≤ |(t - t0).1| := Int.one_le_abs h1
      have habs : |(t - t0).2| = r * |(t - t0).1| := by
        rw [show (t - t0).2 = -(r * (t - t0).1) by linarith, abs_neg, abs_mul, abs_of_pos hrpos]
      have : r * 1 ≤ r * |(t - t0).1| := mul_le_mul_of_nonneg_left h1' hrpos.le
      linarith
  let f : Point → ℤ → Point := fun t k => shL r k t + (z - shL r k t0)
  have hinj : ∀ t ∈ T, t ≠ t0 → Function.Injective (f t) := by
    intro t ht hne k k' hkk
    have h1 := congrArg Prod.fst hkk
    simp only [f, shL_apply, Prod.fst_add, Prod.fst_sub] at h1
    have h2 : k * ((t - t0).2 + r * (t - t0).1) = k' * ((t - t0).2 + r * (t - t0).1) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination h1
    exact mul_right_cancel₀ (hc t ht hne) h2
  have hB : (⋃ t ∈ ((T.erase t0 : Finset Point) : Set Point), (f t) ⁻¹' (C : Set Point)).Finite := by
    refine Set.Finite.biUnion (T.erase t0).finite_toSet fun t ht => ?_
    rw [Finset.mem_coe, Finset.mem_erase] at ht
    exact C.finite_toSet.preimage (hinj t ht.2 ht.1).injOn
  obtain ⟨k, hk⟩ := hB.infinite_compl.nonempty
  refine ⟨T.image (fun x => shL r k x + (z - shL r k t0)), ?_, ?_, ?_⟩
  · unfold IsPiece
    exact ⟨shL r k, z - shL r k t0, rfl⟩
  · rw [Finset.mem_image]
    exact ⟨t0, ht0, by abel⟩
  · rw [Finset.disjoint_left]
    intro p hp hpC
    rw [Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    by_cases hne : t = t0
    · subst hne
      have hz' : shL r k t + (z - shL r k t) = z := by abel
      rw [hz'] at hpC
      exact hz hpC
    · apply hk
      rw [Set.mem_iUnion₂]
      exact ⟨t, by simp [ht, hne], hpC⟩

/-- The greedy sequence of finite families of pieces. -/
private def seqP (F : Finset Point → Point → Finset Point) (e : ℕ → Point) :
    ℕ → Finset (Finset Point)
  | 0 => ∅
  | n + 1 =>
    if e n ∈ (seqP F e n).biUnion id then seqP F e n
    else insert (F ((seqP F e n).biUnion id) (e n)) (seqP F e n)

private lemma seqP_succ (F : Finset Point → Point → Finset Point) (e : ℕ → Point) (n : ℕ) :
    seqP F e (n + 1) =
      if e n ∈ (seqP F e n).biUnion id then seqP F e n
      else insert (F ((seqP F e n).biUnion id) (e n)) (seqP F e n) := rfl

private lemma seqP_mono_succ (F : Finset Point → Point → Finset Point) (e : ℕ → Point) (n : ℕ) :
    seqP F e n ⊆ seqP F e (n + 1) := by
  rw [seqP_succ]
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

private lemma seqP_mono (F : Finset Point → Point → Finset Point) (e : ℕ → Point) {m n : ℕ}
    (h : m ≤ n) : seqP F e m ⊆ seqP F e n :=
  monotone_nat_of_le_succ (fun n => seqP_mono_succ F e n) h

section

variable (T : Finset Point) (F : Finset Point → Point → Finset Point)
  (hF : ∀ C z, z ∉ C → IsPiece T (F C z) ∧ z ∈ F C z ∧ Disjoint (F C z) C) (e : ℕ → Point)
include hF

private lemma seqP_piece (n : ℕ) : ∀ Q ∈ seqP F e n, IsPiece T Q := by
  induction n with
  | zero =>
    intro Q hQ
    change Q ∈ (∅ : Finset (Finset Point)) at hQ
    simp at hQ
  | succ n ih =>
    intro Q hQ
    rw [seqP_succ] at hQ
    split_ifs at hQ with h
    · exact ih Q hQ
    · rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact (hF _ _ h).1
      · exact ih Q hQ

private lemma seqP_disj (n : ℕ) :
    ∀ Q ∈ seqP F e n, ∀ R ∈ seqP F e n, Q ≠ R → Disjoint Q R := by
  induction n with
  | zero =>
    intro Q hQ
    change Q ∈ (∅ : Finset (Finset Point)) at hQ
    simp at hQ
  | succ n ih =>
    intro Q hQ R hR hQR
    rw [seqP_succ] at hQ hR
    split_ifs at hQ hR with h
    · exact ih Q hQ R hR hQR
    · have hPn := (hF _ _ h).2.2
      have hsub : ∀ S ∈ seqP F e n, S ⊆ (seqP F e n).biUnion id :=
        fun S hS y hy => Finset.mem_biUnion.2 ⟨S, hS, hy⟩
      rcases Finset.mem_insert.1 hQ with rfl | hQ <;> rcases Finset.mem_insert.1 hR with rfl | hR
      · exact absurd rfl hQR
      · exact hPn.mono_right (hsub R hR)
      · exact (hPn.mono_right (hsub Q hQ)).symm
      · exact ih Q hQ R hR hQR

private lemma seqP_cover (n : ℕ) : e n ∈ (seqP F e (n + 1)).biUnion id := by
  rw [seqP_succ]
  split_ifs with h
  · exact h
  · rw [Finset.mem_biUnion]
    exact ⟨_, Finset.mem_insert_self _ _, (hF _ _ h).2.1⟩

end

private lemma parq (T : Finset Point) (hT : T.Nonempty) : Parquettable T := by
  choose! F hF using key T hT
  obtain ⟨e, he⟩ := exists_surjective_nat Point
  unfold Parquettable
  refine ⟨{Q | ∃ n, Q ∈ seqP F e n}, ?_, ?_⟩
  · rintro Q ⟨n, hQ⟩
    exact seqP_piece T F hF e n Q hQ
  · intro x
    obtain ⟨n, hn⟩ := he x
    have hcov := seqP_cover T F hF e n
    rw [hn] at hcov
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hcov
    refine ⟨Q, ⟨⟨n + 1, hQ⟩, hxQ⟩, ?_⟩
    rintro R ⟨⟨m, hR⟩, hxR⟩
    by_contra hne
    have hdisj := seqP_disj T F hF e (max m (n + 1)) R (seqP_mono F e (le_max_left _ _) hR) Q
      (seqP_mono F e (le_max_right _ _) hQ) hne
    exact Finset.disjoint_left.1 hdisj hxR hxQ

theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  refine ⟨fun _ => true, Computable.const true, ?_⟩
  intro input hne
  exact ⟨fun _ => parq _ ((List.toFinset_nonempty_iff input).2 hne), fun _ => rfl⟩
