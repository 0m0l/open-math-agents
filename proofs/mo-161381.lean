import OMAStatements.S_mo_161381

open OMA.S_mo_161381

namespace OMA.P_mo_161381

private lemma mem_addSubgroup_closure_addSubmonoid {G : Type*} [AddCommGroup G]
    (M : AddSubmonoid G) {x : G} :
    x ∈ AddSubgroup.closure (M : Set G) ↔ ∃ a ∈ M, ∃ b ∈ M, x = a - b := by
  constructor
  · intro hx
    let H : AddSubgroup G :=
      { carrier := {y | ∃ a ∈ M, ∃ b ∈ M, y = a - b}
        zero_mem' := ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, M.add_mem ha₁ ha₂, b₁ + b₂, M.add_mem hb₁ hb₂, by abel⟩
        neg_mem' := by
          rintro y ⟨a, ha, b, hb, rfl⟩
          exact ⟨b, hb, a, ha, by abel⟩ }
    have hle : AddSubgroup.closure (M : Set G) ≤ H := by
      rw [AddSubgroup.closure_le]
      intro m hm
      exact ⟨m, hm, 0, M.zero_mem, by simp⟩
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact sub_mem (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)

private lemma subset_saturation {n : ℕ} (S : AddSubmonoid (Lattice n)) :
    (S : Set (Lattice n)) ⊆ saturation S := by
  intro s hs
  exact ⟨AddSubgroup.subset_closure hs, 1, Nat.one_pos, by simpa using hs⟩

private lemma saturation_add_mem {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {x y : Lattice n} (hx : x ∈ saturation S) (hy : y ∈ saturation S) :
    x + y ∈ saturation S := by
  rcases hx with ⟨hxG, k₁, hk₁, hkx⟩
  rcases hy with ⟨hyG, k₂, hk₂, hky⟩
  refine ⟨add_mem hxG hyG, k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
  rw [smul_add, mul_comm k₁ k₂, mul_smul, mul_comm k₂ k₁, mul_smul]
  exact S.add_mem (S.nsmul_mem hkx k₂) (S.nsmul_mem hky k₁)

private lemma mem_closure_finset_iff {n : ℕ} (A : Finset (Lattice n)) {x : Lattice n} :
    x ∈ AddSubmonoid.closure (A : Set (Lattice n)) ↔
      ∃ c : Lattice n → ℕ, ∑ a ∈ A, c a • a = x := by
  classical
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
    · intro a ha
      refine ⟨fun b => if b = a then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [hba]
      · intro ha'
        exact absurd ha ha'
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨fun a => c₁ a + c₂ a, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
  · rintro ⟨c, rfl⟩
    refine AddSubmonoid.sum_mem _ fun a ha => ?_
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) (c a)

private def IsIdeal {n : ℕ} (S : AddSubmonoid (Lattice n)) (I : Set (Lattice n)) : Prop :=
  I ⊆ (S : Set (Lattice n)) ∧ ∀ x ∈ I, ∀ s ∈ S, x + s ∈ I

private def HasFaceDecomp {n : ℕ} (S : AddSubmonoid (Lattice n)) (I : Set (Lattice n)) : Prop :=
  ∃ L : Finset (Lattice n × AddSubmonoid (Lattice n)),
    (∀ p ∈ L, p.1 ∈ S ∧ IsFace S p.2 ∧ ∀ f ∈ p.2, p.1 + f ∉ I) ∧
    (∀ s ∈ S, s ∉ I → ∃ p ∈ L, ∃ f ∈ p.2, s = p.1 + f)

private lemma hasFaceDecomp_of_eq_self {n : ℕ} (S : AddSubmonoid (Lattice n)) :
    HasFaceDecomp S (S : Set (Lattice n)) := by
  refine ⟨∅, ?_, ?_⟩
  · simp
  · intro s hs hns
    exact absurd hs hns

private lemma hasFaceDecomp_of_prime {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {I : Set (Lattice n)} (hI : IsIdeal S I) (h0 : (0 : Lattice n) ∉ I)
    (hprime : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ I → x ∈ I ∨ y ∈ I) :
    HasFaceDecomp S I := by
  let F : AddSubmonoid (Lattice n) :=
    { carrier := {x | x ∈ S ∧ x ∉ I}
      zero_mem' := ⟨S.zero_mem, h0⟩
      add_mem' := by
        rintro x y ⟨hxS, hxI⟩ ⟨hyS, hyI⟩
        refine ⟨S.add_mem hxS hyS, fun hxy => ?_⟩
        rcases hprime x hxS y hyS hxy with h | h
        · exact hxI h
        · exact hyI h }
  have hF : IsFace S F := by
    refine ⟨fun x hx => hx.1, ?_⟩
    intro x hx y hy
    constructor
    · rintro ⟨_, hxyI⟩
      refine ⟨⟨hx, fun hxI => hxyI (hI.2 x hxI y hy)⟩,
        ⟨hy, fun hyI => hxyI (by rw [add_comm]; exact hI.2 y hyI x hx)⟩⟩
    · rintro ⟨hxF, hyF⟩
      exact F.add_mem hxF hyF
  refine ⟨{(0, F)}, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    refine ⟨S.zero_mem, hF, fun f hf => ?_⟩
    simpa using hf.2
  · intro s hs hns
    exact ⟨(0, F), Finset.mem_singleton_self _, s, ⟨hs, hns⟩, by simp⟩

private lemma ideal_step {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {I : Set (Lattice n)} (hI : IsIdeal S I) (hnot : ¬ HasFaceDecomp S I) :
    ∃ J : Set (Lattice n), IsIdeal S J ∧ ¬ HasFaceDecomp S J ∧ I ⊂ J := by
  classical
  have h0 : (0 : Lattice n) ∉ I := by
    intro h0
    apply hnot
    have hEq : I = (S : Set (Lattice n)) := by
      ext s
      constructor
      · exact fun hs => hI.1 hs
      · intro hs
        have := hI.2 0 h0 s hs
        simpa using this
    rw [hEq]
    exact hasFaceDecomp_of_eq_self S
  have hnp : ¬ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ I → x ∈ I ∨ y ∈ I) :=
    fun hp => hnot (hasFaceDecomp_of_prime hI h0 hp)
  push_neg at hnp
  rcases hnp with ⟨x, hxS, y, hyS, hxyI, hxI, hyI⟩
  let I₁ : Set (Lattice n) := I ∪ {z | ∃ s ∈ S, z = x + s}
  let I₂ : Set (Lattice n) := {s | s ∈ S ∧ x + s ∈ I}
  have hI₁ : IsIdeal S I₁ := by
    refine ⟨?_, ?_⟩
    · rintro z (hz | ⟨s, hs, rfl⟩)
      · exact hI.1 hz
      · exact S.add_mem hxS hs
    · rintro z (hz | ⟨u, hu, rfl⟩) s hs
      · exact Or.inl (hI.2 z hz s hs)
      · exact Or.inr ⟨u + s, S.add_mem hu hs, by abel⟩
  have hI₂ : IsIdeal S I₂ := by
    refine ⟨fun s hs => hs.1, ?_⟩
    rintro z ⟨hzS, hxz⟩ s hs
    refine ⟨S.add_mem hzS hs, ?_⟩
    have := hI.2 (x + z) hxz s hs
    simpa [add_assoc] using this
  have hsub₁ : I ⊂ I₁ := by
    refine ⟨Set.subset_union_left, ?_⟩
    intro hle
    have hxmem : x ∈ I₁ := Or.inr ⟨0, S.zero_mem, by simp⟩
    exact hxI (hle hxmem)
  have hsub₂ : I ⊂ I₂ := by
    refine ⟨fun z hz => ⟨hI.1 hz, by rw [add_comm]; exact hI.2 z hz x hxS⟩, ?_⟩
    intro hle
    have hymem : y ∈ I₂ := ⟨hyS, hxyI⟩
    exact hyI (hle hymem)
  by_cases h1 : HasFaceDecomp S I₁
  · by_cases h2 : HasFaceDecomp S I₂
    · exfalso
      apply hnot
      rcases h1 with ⟨L₁, hL₁a, hL₁b⟩
      rcases h2 with ⟨L₂, hL₂a, hL₂b⟩
      refine ⟨L₁ ∪ L₂.image (fun p => (x + p.1, p.2)), ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · rcases hL₁a p hp₁ with ⟨hpS, hpF, hpdisj⟩
          exact ⟨hpS, hpF, fun f hf hmem => hpdisj f hf (Or.inl hmem)⟩
        · rcases Finset.mem_image.mp hp₂ with ⟨q, hq, rfl⟩
          rcases hL₂a q hq with ⟨hqS, hqF, hqdisj⟩
          refine ⟨S.add_mem hxS hqS, hqF, fun f hf hmem => ?_⟩
          apply hqdisj f hf
          refine ⟨S.add_mem hqS (hqF.1 hf), ?_⟩
          simpa [add_assoc] using hmem
      · intro s hs hns
        by_cases hs₁ : s ∈ I₁
        · rcases hs₁ with hsI | ⟨u, huS, rfl⟩
          · exact absurd hsI hns
          · have hu₂ : u ∉ I₂ := fun huI₂ => hns huI₂.2
            rcases hL₂b u huS hu₂ with ⟨q, hq, f, hf, rfl⟩
            refine ⟨(x + q.1, q.2), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),
              f, hf, by rw [add_assoc]⟩
        · rcases hL₁b s hs hs₁ with ⟨p, hp, f, hf, rfl⟩
          exact ⟨p, Finset.mem_union_left _ hp, f, hf, rfl⟩
    · exact ⟨I₂, hI₂, h2, hsub₂⟩
  · exact ⟨I₁, hI₁, h1, hsub₁⟩

private lemma hasFaceDecomp_of_isIdeal {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {A : Finset (Lattice n)} (hA : AddSubmonoid.closure (A : Set (Lattice n)) = S)
    {I : Set (Lattice n)} (hI : IsIdeal S I) :
    HasFaceDecomp S I := by
  classical
  by_contra hnot
  let Bad := {J : Set (Lattice n) // IsIdeal S J ∧ ¬ HasFaceDecomp S J}
  have hstep : ∀ b : Bad, ∃ b' : Bad, b.1 ⊂ b'.1 := by
    intro b
    rcases ideal_step b.2.1 b.2.2 with ⟨J, hJ₁, hJ₂, hsub⟩
    exact ⟨⟨J, hJ₁, hJ₂⟩, hsub⟩
  let seq : ℕ → Bad := Nat.rec ⟨I, hI, hnot⟩ (fun _ b => Classical.choose (hstep b))
  have hseq_succ : ∀ k : ℕ, (seq k).1 ⊂ (seq (k + 1)).1 :=
    fun k => Classical.choose_spec (hstep (seq k))
  have hseq_mono : ∀ i j : ℕ, i ≤ j → (seq i).1 ⊆ (seq j).1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hseq_succ _).1
  have hpick : ∀ k : ℕ, ∃ c : A → ℕ,
      (∑ a : A, c a • a.1) ∈ (seq (k + 1)).1 ∧ (∑ a : A, c a • a.1) ∉ (seq k).1 := by
    intro k
    have hss := hseq_succ k
    obtain ⟨x, hx₁, hx₀⟩ : ∃ x, x ∈ (seq (k + 1)).1 ∧ x ∉ (seq k).1 := by
      by_contra h
      push_neg at h
      exact hss.2 h
    have hxS : x ∈ S := (seq (k + 1)).2.1.1 hx₁
    rw [← hA, mem_closure_finset_iff] at hxS
    rcases hxS with ⟨c, rfl⟩
    refine ⟨fun a => c a.1, ?_, ?_⟩
    · rwa [Finset.sum_coe_sort A (fun a => c a • a)]
    · rwa [Finset.sum_coe_sort A (fun a => c a • a)]
  let cs : ℕ → (A → ℕ) := fun k => Classical.choose (hpick k)
  have hcs : ∀ k : ℕ,
      (∑ a : A, cs k a • a.1) ∈ (seq (k + 1)).1 ∧ (∑ a : A, cs k a • a.1) ∉ (seq k).1 :=
    fun k => Classical.choose_spec (hpick k)
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := A → ℕ) cs
  have hxi : (∑ a : A, cs i a • a.1) ∈ (seq j).1 :=
    hseq_mono (i + 1) j hij (hcs i).1
  have hdiffS : (∑ a : A, (cs j a - cs i a) • a.1) ∈ S := by
    rw [← hA]
    refine AddSubmonoid.sum_mem _ fun a _ => ?_
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure a.2) _
  have hsum : (∑ a : A, cs i a • a.1) + (∑ a : A, (cs j a - cs i a) • a.1) =
      ∑ a : A, cs j a • a.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, Nat.add_sub_of_le (hle a)]
  have hxj : (∑ a : A, cs j a • a.1) ∈ (seq j).1 := by
    rw [← hsum]
    exact (seq j).2.1.2 _ hxi _ hdiffS
  exact (hcs j).2 hxj

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma saturation_fin_gen_over_S {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {A : Finset (Lattice n)} (hA : AddSubmonoid.closure (A : Set (Lattice n)) = S) :
    ∃ T : Finset (Lattice n),
      (∀ t ∈ T, t ∈ saturation S) ∧
      (∀ x ∈ saturation S, ∃ t ∈ T, ∃ s ∈ S, x = t + s) := by
  classical
  let B : ℕ := ∑ a ∈ A, ∑ i : Fin n, (a i).natAbs
  let Box : Finset (Lattice n) :=
    Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ))
  let T : Finset (Lattice n) := Box.filter (fun t => t ∈ saturation S)
  refine ⟨T, fun t ht => (Finset.mem_filter.mp ht).2, ?_⟩
  intro x hx
  rcases hx with ⟨hxG, k, hk, hkx⟩
  rw [← hA, mem_closure_finset_iff] at hkx
  rcases hkx with ⟨c, hc⟩
  let q : Lattice n → ℕ := fun a => c a / k
  let r : Lattice n → ℕ := fun a => c a % k
  let s : Lattice n := ∑ a ∈ A, q a • a
  have hsS : s ∈ S := by
    rw [← hA, mem_closure_finset_iff]
    exact ⟨q, rfl⟩
  let t : Lattice n := x - s
  have hkt : k • t = ∑ a ∈ A, r a • a := by
    have h1 : k • x = ∑ a ∈ A, (k * q a + r a) • a := by
      rw [← hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.div_add_mod]
    have h2 : k • s = ∑ a ∈ A, (k * q a) • a := by
      simp only [s, Finset.smul_sum, smul_smul]
    have h3 : k • x = k • s + ∑ a ∈ A, r a • a := by
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [add_smul]
    have h4 : k • t = k • x - k • s := smul_sub k x s
    rw [h4, h3, add_sub_cancel_left]
  have hktS : k • t ∈ S := by
    rw [hkt, ← hA, mem_closure_finset_iff]
    exact ⟨r, rfl⟩
  have htG : t ∈ AddSubgroup.closure (S : Set (Lattice n)) :=
    sub_mem hxG (AddSubgroup.subset_closure hsS)
  have htSat : t ∈ saturation S := ⟨htG, k, hk, hktS⟩
  have htBox : t ∈ Box := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hkti : (k : ℤ) * t i = ∑ a ∈ A, (r a : ℤ) * a i := by
      have h := congr_fun hkt i
      simpa [Pi.smul_apply, Finset.sum_apply, zsmul_eq_mul, nsmul_eq_mul] using h
    have habs : k * (t i).natAbs ≤ k * B := by
      calc
        k * (t i).natAbs = ((k : ℤ) * t i).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = (∑ a ∈ A, (r a : ℤ) * a i).natAbs := by rw [hkti]
        _ ≤ ∑ a ∈ A, ((r a : ℤ) * a i).natAbs := natAbs_sum_le _ _
        _ = ∑ a ∈ A, r a * (a i).natAbs := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ a ∈ A, k * (a i).natAbs := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.mod_lt (c a) hk))
        _ = k * ∑ a ∈ A, (a i).natAbs := by rw [← Finset.mul_sum]
        _ ≤ k * B := by
          refine Nat.mul_le_mul_left k ?_
          refine Finset.sum_le_sum fun a _ => ?_
          exact Finset.single_le_sum (f := fun j => (a j).natAbs)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hle : (t i).natAbs ≤ B := Nat.le_of_mul_le_mul_left habs hk
    have hleZ : |t i| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hle
    exact abs_le.mp hleZ
  exact ⟨t, Finset.mem_filter.mpr ⟨htBox, htSat⟩, s, hsS, by dsimp [t]; abel⟩

private lemma exists_irredundant_subfamily {n : ℕ} (S : AddSubmonoid (Lattice n)) :
    ∀ (m : ℕ) (fam : Finset (Set (Lattice n))),
      fam.card = m →
      (∀ C ∈ fam, translatesFaceLattice S C) →
      saturation S ⊓ (⋃ C ∈ (fam : Set (Set (Lattice n))), C) =
        saturation S \ (S : Set (Lattice n)) →
      ∃ fam' : Finset (Set (Lattice n)), DescribesHoles S fam' := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro fam hcard htr hcov
    by_cases hirr : ∀ C ∈ fam, ∃ x ∈ saturation S, x ∈ C ∧ ∀ D ∈ fam, D ≠ C → x ∉ D
    · exact ⟨fam, htr, hcov, hirr⟩
    · push_neg at hirr
      rcases hirr with ⟨C, hC, hred⟩
      let fam' := fam.erase C
      have hcard' : fam'.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hC
      have htr' : ∀ D ∈ fam', translatesFaceLattice S D :=
        fun D hD => htr D (Finset.mem_of_mem_erase hD)
      have hcov' :
          saturation S ⊓ (⋃ D ∈ (fam' : Set (Set (Lattice n))), D) =
            saturation S \ (S : Set (Lattice n)) := by
        rw [← hcov]
        ext x
        simp only [Set.inf_eq_inter, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
        constructor
        · rintro ⟨hx, D, hD, hxD⟩
          exact ⟨hx, D, Finset.mem_of_mem_erase hD, hxD⟩
        · rintro ⟨hx, D, hD, hxD⟩
          by_cases hDC : D = C
          · subst hDC
            rcases hred x hx hxD with ⟨E, hE, hEC, hxE⟩
            exact ⟨hx, E, Finset.mem_erase.mpr ⟨hEC, hE⟩, hxE⟩
          · exact ⟨hx, D, Finset.mem_erase.mpr ⟨hDC, hD⟩, hxD⟩
      exact ih fam'.card hcard' fam' rfl htr' hcov'

private lemma exists_describesHoles {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {A : Finset (Lattice n)} (hA : AddSubmonoid.closure (A : Set (Lattice n)) = S) :
    ∃ family : Finset (Set (Lattice n)), DescribesHoles S family := by
  classical
  rcases saturation_fin_gen_over_S hA with ⟨T, hTsat, hTgen⟩
  have hdecomp : ∀ t : Lattice n,
      HasFaceDecomp S {s | s ∈ S ∧ t + s ∈ S} := by
    intro t
    refine hasFaceDecomp_of_isIdeal hA ⟨fun s hs => hs.1, ?_⟩
    rintro x ⟨hxS, htxS⟩ s hs
    refine ⟨S.add_mem hxS hs, ?_⟩
    simpa [add_assoc] using S.add_mem htxS hs
  let L : Lattice n → Finset (Lattice n × AddSubmonoid (Lattice n)) :=
    fun t => Classical.choose (hdecomp t)
  have hL : ∀ t : Lattice n,
      (∀ p ∈ L t, p.1 ∈ S ∧ IsFace S p.2 ∧ ∀ f ∈ p.2, p.1 + f ∉ {s | s ∈ S ∧ t + s ∈ S}) ∧
      (∀ s ∈ S, s ∉ {s | s ∈ S ∧ t + s ∈ S} → ∃ p ∈ L t, ∃ f ∈ p.2, s = p.1 + f) :=
    fun t => Classical.choose_spec (hdecomp t)
  let mkC : Lattice n → Lattice n × AddSubmonoid (Lattice n) → Set (Lattice n) :=
    fun t p => {x | x - (t + p.1) ∈ AddSubgroup.closure (p.2 : Set (Lattice n))}
  let fam₀ : Finset (Set (Lattice n)) :=
    T.biUnion (fun t => (L t).image (mkC t))
  have htr : ∀ C ∈ fam₀, translatesFaceLattice S C := by
    intro C hC
    rcases Finset.mem_biUnion.mp hC with ⟨t, ht, hC'⟩
    rcases Finset.mem_image.mp hC' with ⟨p, hp, rfl⟩
    rcases (hL t).1 p hp with ⟨hpS, hpF, _⟩
    exact ⟨t + p.1, p.2, saturation_add_mem (hTsat t ht) (subset_saturation S hpS), hpF, rfl⟩
  have hcov :
      saturation S ⊓ (⋃ C ∈ (fam₀ : Set (Set (Lattice n))), C) =
        saturation S \ (S : Set (Lattice n)) := by
    ext x
    simp only [Set.inf_eq_inter, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop,
      Set.mem_diff]
    constructor
    · rintro ⟨hxSat, C, hC, hxC⟩
      refine ⟨hxSat, fun hxS => ?_⟩
      rcases Finset.mem_biUnion.mp hC with ⟨t, _, hC'⟩
      rcases Finset.mem_image.mp hC' with ⟨p, hp, rfl⟩
      rcases (hL t).1 p hp with ⟨hpS, hpF, hpdisj⟩
      rw [Set.mem_setOf_eq, mem_addSubgroup_closure_addSubmonoid] at hxC
      rcases hxC with ⟨f₁, hf₁, f₂, hf₂, hxeq⟩
      have hts : t + (p.1 + f₁) = x + f₂ := by
        have := congr_arg (fun z => z + (t + p.1) + f₂) hxeq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
      apply hpdisj f₁ hf₁
      refine ⟨S.add_mem hpS (hpF.1 hf₁), ?_⟩
      rw [hts]
      exact S.add_mem hxS (hpF.1 hf₂)
    · rintro ⟨hxSat, hxnotS⟩
      refine ⟨hxSat, ?_⟩
      rcases hTgen x hxSat with ⟨t, ht, s, hsS, rfl⟩
      have hsnotI : s ∉ {s | s ∈ S ∧ t + s ∈ S} := fun h => hxnotS h.2
      rcases (hL t).2 s hsS hsnotI with ⟨p, hp, f, hf, rfl⟩
      refine ⟨mkC t p, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hp⟩, ?_⟩
      show (t + (p.1 + f)) - (t + p.1) ∈ AddSubgroup.closure (p.2 : Set (Lattice n))
      have : (t + (p.1 + f)) - (t + p.1) = f := by abel
      rw [this]
      exact AddSubgroup.subset_closure hf
  exact exists_irredundant_subfamily S fam₀.card fam₀ rfl htr hcov

private lemma nsmul_not_mem_closure_face {n : ℕ} {S F : AddSubmonoid (Lattice n)}
    (hF : IsFace S F) {x : Lattice n} (hxS : x ∈ S) (hxF : x ∉ F) :
    ∀ m : ℕ, 0 < m → m • x ∉ AddSubgroup.closure (F : Set (Lattice n)) := by
  intro m hm hmem
  rw [mem_addSubgroup_closure_addSubmonoid] at hmem
  rcases hmem with ⟨a, ha, b, hb, heq⟩
  have hsum : m • x + b = a := by
    rw [heq]
    abel
  have hmxF : m • x ∈ F := by
    have := (hF.2 (m • x) (S.nsmul_mem hxS m) b (hF.1 hb)).mp (by rw [hsum]; exact ha)
    exact this.1
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨k, rfl⟩
  rw [succ_nsmul] at hmxF
  have := (hF.2 (k • x) (S.nsmul_mem hxS k) x hxS).mp hmxF
  exact hxF this.2

private lemma coset_subset_of_cover {n : ℕ} {S F : AddSubmonoid (Lattice n)}
    (hF : IsFace S F) {q : Lattice n}
    {fam : Finset (Set (Lattice n))}
    (hfam : ∀ D ∈ fam, translatesFaceLattice S D)
    (hcov : ∀ f ∈ F, ∃ D ∈ fam, q + f ∈ D) :
    ∃ D ∈ fam, {x | x - q ∈ AddSubgroup.closure (F : Set (Lattice n))} ⊆ D := by
  classical
  by_contra hnone
  push_neg at hnone
  let G : Finset (Set (Lattice n)) := fam.filter (fun D => ∃ f ∈ F, q + f ∈ D)
  have hGcov : ∀ f ∈ F, ∃ D ∈ G, q + f ∈ D := by
    intro f hf
    rcases hcov f hf with ⟨D, hD, hqf⟩
    exact ⟨D, Finset.mem_filter.mpr ⟨hD, f, hf, hqf⟩, hqf⟩
  have hGne : G.Nonempty := by
    rcases hGcov 0 F.zero_mem with ⟨D, hD, _⟩
    exact ⟨D, hD⟩
  have hGdir : ∀ D ∈ G, ∃ (qD : Lattice n) (FD : AddSubmonoid (Lattice n)) (fD : Lattice n),
      D = {x | x - qD ∈ AddSubgroup.closure (FD : Set (Lattice n))} ∧
      fD ∈ F ∧ ∀ m : ℕ, 0 < m → m • fD ∉ AddSubgroup.closure (FD : Set (Lattice n)) := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDfam, f₀, hf₀, hqf₀⟩
    rcases hfam D hDfam with ⟨qD, FD, _, hFD, rfl⟩
    have hnotle : ¬ (F ≤ FD) := by
      intro hle
      have hsub : {x | x - q ∈ AddSubgroup.closure (F : Set (Lattice n))} ⊆
          {x | x - qD ∈ AddSubgroup.closure (FD : Set (Lattice n))} := by
        intro x hx
        have h1 : q + f₀ - qD ∈ AddSubgroup.closure (FD : Set (Lattice n)) := hqf₀
        have h2 : f₀ ∈ AddSubgroup.closure (FD : Set (Lattice n)) :=
          AddSubgroup.subset_closure (hle hf₀)
        have h3 : q - qD ∈ AddSubgroup.closure (FD : Set (Lattice n)) := by
          have : q - qD = (q + f₀ - qD) - f₀ := by abel
          rw [this]
          exact sub_mem h1 h2
        have h4 : x - q ∈ AddSubgroup.closure (FD : Set (Lattice n)) :=
          AddSubgroup.closure_mono hle hx
        have h5 : x - qD = (x - q) + (q - qD) := by abel
        rw [Set.mem_setOf_eq, h5]
        exact add_mem h4 h3
      exact hnone _ hDfam hsub
    have hex : ∃ fD ∈ F, fD ∉ FD := by
      by_contra h
      push_neg at h
      exact hnotle h
    rcases hex with ⟨fD, hfDF, hfDFD⟩
    exact ⟨qD, FD, fD, rfl, hfDF, nsmul_not_mem_closure_face hFD (hF.1 hfDF) hfDFD⟩
  let r := G.card
  have hrpos : 0 < r := Finset.card_pos.mpr hGne
  let e : Fin r ≃ {D // D ∈ G} := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let qD : Fin r → Lattice n := fun i => Classical.choose (hGdir (e i).1 (e i).2)
  let FD : Fin r → AddSubmonoid (Lattice n) :=
    fun i => Classical.choose (Classical.choose_spec (hGdir (e i).1 (e i).2))
  let fD : Fin r → Lattice n :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hGdir (e i).1 (e i).2)))
  have hspec : ∀ i : Fin r,
      (e i).1 = {x | x - qD i ∈ AddSubgroup.closure (FD i : Set (Lattice n))} ∧
      fD i ∈ F ∧
      ∀ m : ℕ, 0 < m → m • fD i ∉ AddSubgroup.closure (FD i : Set (Lattice n)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hGdir (e i).1 (e i).2)))
  let X := Fin r → Fin (r + 1)
  let B : Fin r → Finset X :=
    fun i => Finset.univ.filter (fun c : X => q + ∑ j : Fin r, (c j : ℕ) • fD j ∈ (e i).1)
  have hXcov : (Finset.univ : Finset X) ⊆ Finset.univ.biUnion B := by
    intro c _
    have hsumF : (∑ j : Fin r, (c j : ℕ) • fD j) ∈ F :=
      F.sum_mem fun j _ => F.nsmul_mem (hspec j).2.1 _
    rcases hGcov _ hsumF with ⟨D, hD, hmem⟩
    refine Finset.mem_biUnion.mpr ⟨e.symm ⟨D, hD⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [Equiv.apply_symm_apply] using hmem
  have hcard_le : Fintype.card X ≤ ∑ i : Fin r, (B i).card := by
    calc
      Fintype.card X = (Finset.univ : Finset X).card := (Finset.card_univ).symm
      _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hXcov
      _ ≤ ∑ i : Fin r, (B i).card := Finset.card_biUnion_le
  have hBi_le : ∀ i : Fin r, (B i).card ≤ (r + 1) ^ (r - 1) := by
    intro i
    let π : X → ({j : Fin r // j ≠ i} → Fin (r + 1)) := fun c j => c j.1
    have hinj : Set.InjOn π (B i : Set X) := by
      intro c₁ hc₁ c₂ hc₂ hπ
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      have hmem₁ := hc₁.2
      have hmem₂ := hc₂.2
      rw [(hspec i).1, Set.mem_setOf_eq] at hmem₁ hmem₂
      have hdiff :
          ((q + ∑ j : Fin r, (c₁ j : ℕ) • fD j) - qD i) -
          ((q + ∑ j : Fin r, (c₂ j : ℕ) • fD j) - qD i) ∈
            AddSubgroup.closure (FD i : Set (Lattice n)) :=
        sub_mem hmem₁ hmem₂
      have hsimp :
          ((q + ∑ j : Fin r, (c₁ j : ℕ) • fD j) - qD i) -
          ((q + ∑ j : Fin r, (c₂ j : ℕ) • fD j) - qD i) =
            (c₁ i : ℕ) • fD i - (c₂ i : ℕ) • fD i := by
        have h1 :
            ((q + ∑ j : Fin r, (c₁ j : ℕ) • fD j) - qD i) -
            ((q + ∑ j : Fin r, (c₂ j : ℕ) • fD j) - qD i) =
              ∑ j : Fin r, ((c₁ j : ℕ) • fD j - (c₂ j : ℕ) • fD j) := by
          rw [Finset.sum_sub_distrib]
          abel
        rw [h1, Finset.sum_eq_single i]
        · intro j _ hji
          have hcj : c₁ j = c₂ j := congr_fun hπ ⟨j, hji⟩
          simp [hcj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsimp] at hdiff
      have hci : c₁ i = c₂ i := by
        apply Fin.ext
        rcases le_total (c₁ i : ℕ) (c₂ i : ℕ) with hle | hle
        · have hneg : (c₂ i : ℕ) • fD i - (c₁ i : ℕ) • fD i ∈
              AddSubgroup.closure (FD i : Set (Lattice n)) := by
            have := neg_mem hdiff
            simpa [neg_sub] using this
          have hsub : ((c₂ i : ℕ) - (c₁ i : ℕ)) • fD i =
              (c₂ i : ℕ) • fD i - (c₁ i : ℕ) • fD i := by
            rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hle]
          rw [← hsub] at hneg
          by_contra hne
          have hpos : 0 < (c₂ i : ℕ) - (c₁ i : ℕ) := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
          exact (hspec i).2.2 _ hpos hneg
        · have hsub : ((c₁ i : ℕ) - (c₂ i : ℕ)) • fD i =
              (c₁ i : ℕ) • fD i - (c₂ i : ℕ) • fD i := by
            rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hle]
          rw [← hsub] at hdiff
          by_contra hne
          have hpos : 0 < (c₁ i : ℕ) - (c₂ i : ℕ) :=
            Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
          exact (hspec i).2.2 _ hpos hdiff
      funext j
      by_cases hji : j = i
      · subst hji; exact hci
      · exact congr_fun hπ ⟨j, hji⟩
    have hle1 : (B i).card ≤ Fintype.card ({j : Fin r // j ≠ i} → Fin (r + 1)) :=
      Finset.card_le_card_of_injOn π (fun _ _ => Finset.mem_univ _) hinj
    have hcard_dom : Fintype.card {j : Fin r // j ≠ i} = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simpa [Fintype.card_fun, Fintype.card_fin, hcard_dom] using hle1
  have hbound : (r + 1) ^ r ≤ r * (r + 1) ^ (r - 1) := by
    calc
      (r + 1) ^ r = Fintype.card X := by simp [X, Fintype.card_fun, Fintype.card_fin]
      _ ≤ ∑ i : Fin r, (B i).card := hcard_le
      _ ≤ ∑ _i : Fin r, (r + 1) ^ (r - 1) := Finset.sum_le_sum fun i _ => hBi_le i
      _ = r * (r + 1) ^ (r - 1) := by simp
  have hpow : (r + 1) ^ r = (r + 1) * (r + 1) ^ (r - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos) with ⟨k, hk⟩
    rw [hk, Nat.succ_sub_one, pow_succ']
  have hpos_pow : 0 < (r + 1) ^ (r - 1) := pow_pos (Nat.succ_pos r) _
  rw [hpow] at hbound
  have : r + 1 ≤ r := Nat.le_of_mul_le_mul_right hbound hpos_pow
  omega

private lemma describesHoles_unique {n : ℕ} {S : AddSubmonoid (Lattice n)}
    {fam₁ fam₂ : Finset (Set (Lattice n))}
    (h₁ : DescribesHoles S fam₁) (h₂ : DescribesHoles S fam₂) :
    fam₁ = fam₂ := by
  have hsub : ∀ {A B : Finset (Set (Lattice n))},
      DescribesHoles S A → DescribesHoles S B →
      ∀ C ∈ A, ∃ D ∈ B, C ⊆ D := by
    intro A B hA hB C hC
    rcases hA.1 C hC with ⟨q, F, hqSat, hF, rfl⟩
    refine coset_subset_of_cover hF hB.1 ?_
    intro f hf
    have hqfSat : q + f ∈ saturation S :=
      saturation_add_mem hqSat (subset_saturation S (hF.1 hf))
    have hqfC : q + f ∈ {x | x - q ∈ AddSubgroup.closure (F : Set (Lattice n))} := by
      simpa using AddSubgroup.subset_closure hf
    have hqfDiff : q + f ∈ saturation S \ (S : Set (Lattice n)) := by
      rw [← hA.2.1]
      exact ⟨hqfSat, Set.mem_iUnion₂.mpr ⟨_, hC, hqfC⟩⟩
    rw [← hB.2.1] at hqfDiff
    rcases Set.mem_iUnion₂.mp hqfDiff.2 with ⟨D, hD, hqfD⟩
    exact ⟨D, hD, hqfD⟩
  ext C
  constructor
  · intro hC
    rcases hsub h₁ h₂ C hC with ⟨D, hD, hCD⟩
    rcases hsub h₂ h₁ D hD with ⟨C', hC', hDC'⟩
    rcases h₁.2.2 C hC with ⟨x, _, hxC, hxonly⟩
    have hCC' : C' = C := by
      by_contra hne
      exact hxonly C' hC' hne (hDC' (hCD hxC))
    rw [hCC'] at hDC'
    have hEq : C = D := Set.Subset.antisymm hCD hDC'
    rwa [hEq]
  · intro hC
    rcases hsub h₂ h₁ C hC with ⟨D, hD, hCD⟩
    rcases hsub h₁ h₂ D hD with ⟨C', hC', hDC'⟩
    rcases h₂.2.2 C hC with ⟨x, _, hxC, hxonly⟩
    have hCC' : C' = C := by
      by_contra hne
      exact hxonly C' hC' hne (hDC' (hCD hxC))
    rw [hCC'] at hDC'
    have hEq : C = D := Set.Subset.antisymm hCD hDC'
    rwa [hEq]

end OMA.P_mo_161381

theorem OMA.solution : type_of% @OMA.S_mo_161381.main := by
  intro n S ⟨A, hA⟩
  rcases OMA.P_mo_161381.exists_describesHoles hA with ⟨family, hfam⟩
  exact ⟨family, hfam, fun fam' hfam' => OMA.P_mo_161381.describesHoles_unique hfam' hfam⟩
