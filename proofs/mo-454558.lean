import OMAStatements.S_mo_454558
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2I
open OMA.S_mo_454558 AddMonoidAlgebra

section Comb
variable {r : ℕ}

/-- restriction of an exponent vector to the coordinates in `A` -/
def resA (A : Finset (Fin r)) : (Fin r → ℤ) →+ (Fin r → ℤ) where
  toFun n k := if k ∈ A then n k else 0
  map_zero' := by ext k; simp
  map_add' n m := by ext k; by_cases h : k ∈ A <;> simp [h]

theorem resA_apply (A : Finset (Fin r)) (n : Fin r → ℤ) (k : Fin r) :
    resA A n k = if k ∈ A then n k else 0 := rfl

theorem resA_resA (A B : Finset (Fin r)) (n : Fin r → ℤ) :
    resA A (resA B n) = resA (A ∩ B) n := by
  ext k; simp only [resA_apply, Finset.mem_inter]
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha, hb]

noncomputable def piA (A : Finset (Fin r)) : LaurentRing r →+* LaurentRing r :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (resA A)

theorem piA_single (A : Finset (Fin r)) (n : Fin r → ℤ) (c : ℤ) :
    piA A (single n c) = single (resA A n) c := by
  simp [piA, mapDomain_single]

theorem piA_piA (A B : Finset (Fin r)) (x : LaurentRing r) :
    piA A (piA B x) = piA (A ∩ B) x := by
  have : (piA A).comp (piA B) = piA (A ∩ B) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp [piA_single]
    · intro n; simp [piA_single, resA_resA]
  exact RingHom.congr_fun this x

theorem piA_univ (x : LaurentRing r) : piA Finset.univ x = x := by
  have : piA (Finset.univ : Finset (Fin r)) = RingHom.id _ := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp [piA_single]
    · intro n; simp only [piA_single, RingHom.id_apply]; congr 1; ext k; simp [resA_apply]
  rw [this]; rfl

theorem piA_gen (A : Finset (Fin r)) (i : Fin r) :
    piA A (laurentGen r i) = if i ∈ A then laurentGen r i else 1 := by
  rw [laurentGen, piA_single]
  split_ifs with h
  · congr 1; ext k; by_cases hk : k = i
    · subst hk; simp [resA_apply, h]
    · simp [resA_apply, Pi.single_apply, hk]
  · rw [AddMonoidAlgebra.one_def]; congr 1; ext k; by_cases hk : k = i
    · subst hk; simp [resA_apply, h]
    · simp [resA_apply, Pi.single_apply, hk]

theorem gen_ne_one (i : Fin r) : (1 : LaurentRing r) - laurentGen r i ≠ 0 := by
  intro h
  have h2 : laurentGen r i = 1 := (sub_eq_zero.mp h).symm
  rw [laurentGen, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj one_ne_zero] at h2
  have := congrFun h2 i
  simp at this

/-- SR-type ideal of an arbitrary predicate on subsets -/
noncomputable def JD (Δ : Finset (Fin r) → Prop) : Ideal (LaurentRing r) :=
  Ideal.span { p : LaurentRing r |
    ∃ S : Finset (Fin r), ¬ Δ S ∧ p = ∏ i ∈ S, (1 - laurentGen r i) }

theorem pow_gen_mem (i : Fin r) (k : ℤ) :
    single (k • Pi.single i (1 : ℤ)) (1 : ℤ) - 1 ∈
      Ideal.span {(1 : LaurentRing r) - laurentGen r i} := by
  set I := Ideal.span {(1 : LaurentRing r) - laurentGen r i}
  have hinv : single (-(Pi.single i (1 : ℤ) : Fin r → ℤ)) (1 : ℤ) * laurentGen r i = 1 := by
    rw [laurentGen, single_mul_single, AddMonoidAlgebra.one_def]; simp
  have hg : laurentGen r i - 1 ∈ I := by
    have := I.neg_mem (Ideal.subset_span (Set.mem_singleton _))
    rwa [neg_sub] at this
  induction k using Int.induction_on with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    have hs : single (((k : ℤ) + 1) • Pi.single i (1 : ℤ)) (1 : ℤ) =
        single ((k : ℤ) • Pi.single i (1 : ℤ)) 1 * laurentGen r i := by
      rw [laurentGen, single_mul_single, add_smul, one_smul, mul_one]
    have e : single (((k : ℤ) + 1) • Pi.single i (1 : ℤ)) (1 : ℤ) - 1 =
        laurentGen r i * (single ((k : ℤ) • Pi.single i (1 : ℤ)) 1 - 1) + (laurentGen r i - 1) := by
      rw [hs]; ring
    rw [e]; exact I.add_mem (I.mul_mem_left _ ih) hg
  | pred k ih =>
    have hs : single ((-(k : ℤ) - 1) • Pi.single i (1 : ℤ)) (1 : ℤ) =
        single (-(k : ℤ) • Pi.single i (1 : ℤ)) 1 * single (-(Pi.single i (1 : ℤ) : Fin r → ℤ)) 1 := by
      rw [single_mul_single, sub_smul, one_smul, mul_one, sub_eq_add_neg]
    have e : single ((-(k : ℤ) - 1) • Pi.single i (1 : ℤ)) (1 : ℤ) - 1 =
        single (-(Pi.single i (1 : ℤ) : Fin r → ℤ)) 1 * (single (-(k : ℤ) • Pi.single i (1 : ℤ)) 1 - 1) +
          single (-(Pi.single i (1 : ℤ) : Fin r → ℤ)) 1 * (1 - laurentGen r i) := by
      rw [hs]; linear_combination hinv
    rw [e]
    exact I.add_mem (I.mul_mem_left _ ih) (I.mul_mem_left _ (Ideal.subset_span rfl))

theorem decomp (C : Finset (Fin r)) (i : Fin r) (hi : i ∈ C) (x : LaurentRing r) :
    piA C x - piA (C.erase i) x ∈ Ideal.span {(1 : LaurentRing r) - laurentGen r i} := by
  set I := Ideal.span {(1 : LaurentRing r) - laurentGen r i}
  have : (Ideal.Quotient.mk I).comp (piA C) = (Ideal.Quotient.mk I).comp (piA (C.erase i)) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp [piA_single]
    · intro n
      simp only [RingHom.comp_apply, piA_single]
      have hsplit : resA C n = resA (C.erase i) n + (n i) • Pi.single i (1 : ℤ) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [resA_apply, hi]
        · simp [resA_apply, hk, Pi.single_apply]
      have hm : single (resA (C.erase i) n + (n i) • Pi.single i (1 : ℤ)) (1 : ℤ) =
          single (resA (C.erase i) n) 1 * single ((n i) • Pi.single i (1 : ℤ)) 1 := by
        rw [single_mul_single, mul_one]
      rw [hsplit, hm, map_mul]
      have h1 : Ideal.Quotient.mk I (single ((n i) • Pi.single i (1 : ℤ)) (1 : ℤ)) = 1 := by
        rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
        exact pow_gen_mem i (n i)
      rw [h1, mul_one]
  rw [← Ideal.Quotient.eq]
  exact RingHom.congr_fun this x

theorem piA_one_sub (A : Finset (Fin r)) (i : Fin r) :
    piA A (1 - laurentGen r i) = if i ∈ A then 1 - laurentGen r i else 0 := by
  rw [map_sub, map_one, piA_gen]
  split_ifs <;> simp

theorem one_mem_JD (Δ : Finset (Fin r) → Prop) (h0 : ¬ Δ ∅) (x : LaurentRing r) : x ∈ JD Δ := by
  have : (1 : LaurentRing r) ∈ JD Δ := Ideal.subset_span ⟨∅, h0, by simp⟩
  simpa using (JD Δ).mul_mem_left x this

theorem jd_mul (Δ : Finset (Fin r) → Prop) (i : Fin r) (x : LaurentRing r)
    (hx : x ∈ JD (fun A => Δ (insert i A))) : x * (1 - laurentGen r i) ∈ JD Δ := by
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨S, hS, rfl⟩ := hp
    by_cases hiS : i ∈ S
    · change ¬ Δ (insert i S) at hS
      rw [Finset.insert_eq_of_mem hiS] at hS
      exact (JD Δ).mul_mem_right _ (Ideal.subset_span ⟨S, hS, rfl⟩)
    · refine Ideal.subset_span ⟨insert i S, hS, ?_⟩
      rw [Finset.prod_insert hiS, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact (JD Δ).mul_mem_left a hx

theorem injL (B : Finset (Fin r)) : ∀ (K : Finset (Fin r)) (Δ : Finset (Fin r) → Prop),
    Disjoint B K → (∀ A A', A ⊆ A' → Δ A' → Δ A) → ∀ h : LaurentRing r,
    (∀ A ⊆ B, Δ A → piA (A ∪ K) h = 0) → piA (B ∪ K) h ∈ JD Δ := by
  induction B using Finset.induction_on with
  | empty =>
    intro K Δ _ _ h hyp
    by_cases h0 : Δ ∅
    · rw [hyp ∅ (Finset.Subset.refl _) h0]; exact zero_mem _
    · exact one_mem_JD Δ h0 _
  | insert i B₀ hi ih =>
    intro K Δ hdisj hdc h hyp
    have hiK : i ∉ K := (Finset.disjoint_insert_left.mp hdisj).1
    have hB₀K : Disjoint B₀ K := (Finset.disjoint_insert_left.mp hdisj).2
    set C := insert i B₀ ∪ K with hCdef
    have hiC : i ∈ C := by simp [C]
    have hCe : C.erase i = B₀ ∪ K := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [hi, hiK]
      · simp [C, hk]
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton'.mp (decomp C i hiC h)
    rw [hCe] at hq₀
    set q := piA C q₀ with hqdef
    have hq : piA C h - piA (B₀ ∪ K) h = q * (1 - laurentGen r i) := by
      have := congrArg (piA C) hq₀
      simp only [map_mul, map_sub, map_one, piA_piA, Finset.inter_self, piA_gen, if_pos hiC]
        at this
      rw [Finset.inter_eq_right.mpr (by rw [← hCe]; exact Finset.erase_subset i C)] at this
      rw [← this]
    have part1 : piA (B₀ ∪ K) h ∈ JD Δ :=
      ih K Δ hB₀K hdc h (fun A hA hΔ => hyp A (hA.trans (Finset.subset_insert i B₀)) hΔ)
    have part2 : q ∈ JD (fun A => Δ (insert i A)) := by
      have hdisj2 : Disjoint B₀ (insert i K) := by
        rw [Finset.disjoint_insert_right]; exact ⟨hi, hB₀K⟩
      have hdc2 : ∀ A A', A ⊆ A' → Δ (insert i A') → Δ (insert i A) :=
        fun A A' hAA' hΔ => hdc _ _ (Finset.insert_subset_insert i hAA') hΔ
      have key := ih (insert i K) (fun A => Δ (insert i A)) hdisj2 hdc2 q (by
        intro A hA hΔA
        set D := A ∪ insert i K with hDdef
        have hiD : i ∈ D := by simp [D]
        have hDC : D ⊆ C := by
          intro k hk
          simp only [D, C, Finset.mem_union, Finset.mem_insert] at hk ⊢
          rcases hk with h1 | h1 | h1
          · exact Or.inl (Or.inr (hA h1))
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h1
        have e1 : insert i A ∪ K = D := by
          ext k; simp [D]
        have e2 : D ∩ (B₀ ∪ K) = A ∪ K := by
          ext k; simp only [D, Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨h1 | h1 | h1, h2⟩
            · exact Or.inl h1
            · subst h1; rcases h2 with h2 | h2
              · exact absurd h2 hi
              · exact absurd h2 hiK
            · exact Or.inr h1
          · rintro (h1 | h1)
            · exact ⟨Or.inl h1, Or.inl (hA h1)⟩
            · exact ⟨Or.inr (Or.inr h1), Or.inr h1⟩
        have := congrArg (piA D) hq
        simp only [map_sub, map_mul, map_one, piA_piA, piA_gen, if_pos hiD] at this
        rw [Finset.inter_eq_left.mpr hDC, e2] at this
        have z1 : piA D h = 0 := by
          rw [← e1]
          exact hyp (insert i A) (Finset.insert_subset_insert i hA) hΔA
        have z2 : piA (A ∪ K) h = 0 :=
          hyp A (hA.trans (Finset.subset_insert i B₀)) (hdc _ _ (Finset.subset_insert i A) hΔA)
        rw [z1, z2, sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_right (gen_ne_one i))
      have e : B₀ ∪ insert i K = C := by ext k; simp [C]
      rw [e, hqdef, piA_piA, Finset.inter_self] at key
      exact key
    have : piA C h = piA (B₀ ∪ K) h + q * (1 - laurentGen r i) := by rw [← hq]; ring
    rw [this]
    exact add_mem part1 (jd_mul Δ i q part2)

theorem glueL (B : Finset (Fin r)) : ∀ (K : Finset (Fin r)) (Δ : Finset (Fin r) → Prop),
    Disjoint B K → (∀ A A', A ⊆ A' → Δ A' → Δ A) → ∀ H : Finset (Fin r) → LaurentRing r,
    (∀ A A', A ⊆ A' → A' ⊆ B → Δ A' → piA (A ∪ K) (H A') = H A) →
    ∃ g : LaurentRing r, ∀ A ⊆ B, Δ A → piA (A ∪ K) g = H A := by
  induction B using Finset.induction_on with
  | empty =>
    intro K Δ _ _ H hc
    refine ⟨H ∅, fun A hA hΔ => ?_⟩
    rw [Finset.subset_empty.mp hA]
    exact hc ∅ ∅ (Finset.Subset.refl _) (Finset.Subset.refl _) (by rwa [Finset.subset_empty.mp hA] at hΔ)
  | insert i B₀ hi ih =>
    intro K Δ hdisj hdc H hc
    have hiK : i ∉ K := (Finset.disjoint_insert_left.mp hdisj).1
    have hB₀K : Disjoint B₀ K := (Finset.disjoint_insert_left.mp hdisj).2
    obtain ⟨g₀, hg₀⟩ := ih K Δ hB₀K hdc H
      (fun A A' h1 h2 h3 => hc A A' h1 (h2.trans (Finset.subset_insert i B₀)) h3)
    let Dv : Finset (Fin r) → LaurentRing r :=
      fun A => H (insert i A) - piA (insert i A ∪ K) g₀
    have hex : ∀ A, ∃ e : LaurentRing r, A ⊆ B₀ → Δ (insert i A) →
        e * (1 - laurentGen r i) = Dv A := by
      intro A
      by_cases hc' : A ⊆ B₀ ∧ Δ (insert i A)
      · obtain ⟨hA, hΔ⟩ := hc'
        have hiA : i ∉ A := fun h => hi (hA h)
        set C := insert i A ∪ K with hCdef
        have hiC : i ∈ C := by simp [C]
        have hCe : C.erase i = A ∪ K := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [hiA, hiK]
          · simp [C, hk]
        have hm := decomp C i hiC (Dv A)
        rw [hCe] at hm
        have f1 : piA C (Dv A) = Dv A := by
          simp only [Dv, map_sub, piA_piA, hCdef, Finset.inter_self]
          rw [hc (insert i A) (insert i A) (Finset.Subset.refl _)
            (Finset.insert_subset_insert i hA) hΔ]
        have f2 : piA (A ∪ K) (Dv A) = 0 := by
          simp only [Dv, map_sub, piA_piA]
          rw [Finset.inter_eq_left.mpr (Finset.union_subset_union (Finset.subset_insert i A)
            (Finset.Subset.refl K)),
            hc A (insert i A) (Finset.subset_insert i A) (Finset.insert_subset_insert i hA) hΔ,
            hg₀ A hA (hdc _ _ (Finset.subset_insert i A) hΔ), sub_self]
        rw [f1, f2, sub_zero] at hm
        obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hm
        exact ⟨e, fun _ _ => he⟩
      · exact ⟨0, fun hA hΔ => absurd ⟨hA, hΔ⟩ hc'⟩
    choose E hE using hex
    have hdisj2 : Disjoint B₀ (insert i K) := by
      rw [Finset.disjoint_insert_right]; exact ⟨hi, hB₀K⟩
    have hdc2 : ∀ A A', A ⊆ A' → Δ (insert i A') → Δ (insert i A) :=
      fun A A' hAA' hΔ => hdc _ _ (Finset.insert_subset_insert i hAA') hΔ
    obtain ⟨q, hq⟩ := ih (insert i K) (fun A => Δ (insert i A)) hdisj2 hdc2 E (by
      intro A A' hAA' hA' hΔ
      change Δ (insert i A') at hΔ
      set D := A ∪ insert i K with hDdef
      have hiD : i ∈ D := by simp [D]
      have e1 : insert i A ∪ K = D := by ext k; simp [D]
      have hDsub : D ⊆ insert i A' ∪ K := by
        intro k hk
        simp only [D, Finset.mem_union, Finset.mem_insert] at hk ⊢
        rcases hk with h1 | h1 | h1
        · exact Or.inl (Or.inr (hAA' h1))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
      apply mul_right_cancel₀ (gen_ne_one i)
      have t1 : piA D (E A') * (1 - laurentGen r i) =
          piA D (E A' * (1 - laurentGen r i)) := by
        rw [map_mul, piA_one_sub, if_pos hiD]
      rw [t1, hE A' hA' hΔ, hE A (hAA'.trans hA') (hdc2 _ _ hAA' hΔ)]
      simp only [Dv, map_sub, piA_piA]
      rw [Finset.inter_eq_left.mpr hDsub, ← e1,
        hc (insert i A) (insert i A') (Finset.insert_subset_insert i hAA')
          (Finset.insert_subset_insert i hA') hΔ])
    refine ⟨g₀ + q * (1 - laurentGen r i), fun A hA hΔ => ?_⟩
    by_cases hiA : i ∈ A
    · set A₀ := A.erase i with hA₀
      have hA₀B : A₀ ⊆ B₀ := by
        intro k hk
        have hk' := Finset.mem_erase.mp hk
        rcases Finset.mem_insert.mp (hA hk'.2) with h1 | h1
        · exact absurd h1 hk'.1
        · exact h1
      have hAe : A = insert i A₀ := (Finset.insert_erase hiA).symm
      rw [hAe] at hΔ ⊢
      have e1 : insert i A₀ ∪ K = A₀ ∪ insert i K := by ext k; simp
      rw [map_add, map_mul, piA_one_sub, if_pos (by simp), e1, hq A₀ hA₀B hΔ, hE A₀ hA₀B hΔ]
      simp only [Dv]
      rw [e1]; ring
    · have hAB : A ⊆ B₀ := by
        intro k hk
        rcases Finset.mem_insert.mp (hA hk) with h1 | h1
        · exact absurd (h1 ▸ hk) hiA
        · exact h1
      rw [map_add, map_mul, piA_one_sub, if_neg (by simp [hiA, hiK]), mul_zero, add_zero]
      exact hg₀ A hAB hΔ

end Comb
end OMA.X210w2I

namespace OMA.X210w2I
open OMA.S_mo_454558 AddMonoidAlgebra

section Toric
variable {d r : ℕ} (F : SmoothFan d r)

def cvHom : (Fin d → ℤ) →+ (Fin r → ℤ) where
  toFun m i := ∑ a : Fin d, m a * F.rays i a
  map_zero' := by ext i; simp
  map_add' m m' := by ext i; simp [add_mul, Finset.sum_add_distrib]

theorem cvHom_apply (m : Fin d → ℤ) (i : Fin r) :
    cvHom F m i = ∑ a : Fin d, m a * F.rays i a := rfl

theorem charMonomial_eq (m : Fin d → ℤ) : charMonomial F m = single (cvHom F m) 1 := rfl

noncomputable def dualV (σ : { s : Finset (Fin r) // s ∈ F.cones }) : σ.1 → Fin d → ℤ :=
  Classical.choose (F.smooth σ.2)

theorem dualV_spec (σ : { s : Finset (Fin r) // s ∈ F.cones }) (i j : σ.1) :
    ∑ a : Fin d, dualV F σ i a * F.rays j.1 a = if i = j then 1 else 0 :=
  Classical.choose_spec (F.smooth σ.2) i j

noncomputable def Lmap (σ : { s : Finset (Fin r) // s ∈ F.cones }) : (Fin r → ℤ) →+ (Fin d → ℤ) where
  toFun n := ∑ i : σ.1, n i.1 • dualV F σ i
  map_zero' := by simp
  map_add' n n' := by simp [add_smul, Finset.sum_add_distrib]

theorem cv_L (σ : { s : Finset (Fin r) // s ∈ F.cones }) (n : Fin r → ℤ) (k : Fin r)
    (hk : k ∈ σ.1) : cvHom F (Lmap F σ n) k = n k := by
  simp only [cvHom_apply, Lmap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_mul _ _ _), Finset.sum_comm]
  have : ∀ i : σ.1, ∑ a : Fin d, n i.1 * dualV F σ i a * F.rays k a =
      n i.1 * (if i = ⟨k, hk⟩ then 1 else 0) := by
    intro i
    rw [← dualV_spec F σ i ⟨k, hk⟩, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp

theorem L_res (σ : { s : Finset (Fin r) // s ∈ F.cones }) (n : Fin r → ℤ) :
    Lmap F σ (resA σ.1 n) = Lmap F σ n := by
  simp only [Lmap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, resA_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos i.2]

noncomputable def PhiP (σ : { s : Finset (Fin r) // s ∈ F.cones }) :
    LaurentRing r →+* CharRing d ⧸ conePerpIdeal F σ.1 :=
  (Ideal.Quotient.mk _).comp (AddMonoidAlgebra.mapDomainRingHom ℤ (Lmap F σ))

theorem PhiP_single (σ : { s : Finset (Fin r) // s ∈ F.cones }) (n : Fin r → ℤ) (c : ℤ) :
    PhiP F σ (single n c) = Ideal.Quotient.mk _ (single (Lmap F σ n) c) := by
  simp [PhiP, mapDomain_single]

theorem perp_single (τ : Finset (Fin r)) (a b : Fin d → ℤ)
    (h : ∀ k ∈ τ, cvHom F a k = cvHom F b k) :
    Ideal.Quotient.mk (conePerpIdeal F τ) (single a (1 : ℤ)) =
      Ideal.Quotient.mk (conePerpIdeal F τ) (single b 1) := by
  rw [Ideal.Quotient.eq]
  have e : single a (1 : ℤ) - single b 1 = single b 1 * (single (a - b) 1 - 1) := by
    rw [mul_sub, single_mul_single, mul_one, add_sub_cancel, mul_one]
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a - b, fun i hi => ?_, rfl⟩)
  show cvHom F (a - b) i = 0
  rw [map_sub, Pi.sub_apply, h i hi, sub_self]

noncomputable def GamP (σ : Finset (Fin r)) : CharRing d →+* LaurentRing r :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ((resA σ).comp (cvHom F))

theorem GamP_single (σ : Finset (Fin r)) (m : Fin d → ℤ) (c : ℤ) :
    GamP F σ (single m c) = single (resA σ (cvHom F m)) c := by
  simp [GamP, mapDomain_single]

theorem GamP_kills (σ : Finset (Fin r)) : conePerpIdeal F σ ≤ RingHom.ker (GamP F σ) := by
  apply Ideal.span_le.mpr
  rintro p ⟨m, hm, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, GamP_single]
  have : resA σ (cvHom F m) = 0 := by
    ext k; simp only [resA_apply, Pi.zero_apply]
    split_ifs with hk
    · rw [cvHom_apply]; exact hm k hk
    · rfl
  rw [this, ← AddMonoidAlgebra.one_def, sub_self]

noncomputable def GamQ (σ : Finset (Fin r)) : CharRing d ⧸ conePerpIdeal F σ →+* LaurentRing r :=
  Ideal.Quotient.lift _ (GamP F σ) (fun _ hx => GamP_kills F σ hx)

theorem GamQ_mk (σ : Finset (Fin r)) (x : CharRing d) :
    GamQ F σ (Ideal.Quotient.mk _ x) = GamP F σ x := rfl

theorem Gam_Phi (σ : { s : Finset (Fin r) // s ∈ F.cones }) (x : LaurentRing r) :
    GamQ F σ.1 (PhiP F σ x) = piA σ.1 x := by
  have : (GamQ F σ.1).comp (PhiP F σ) = piA σ.1 := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, PhiP_single, GamQ_mk, GamP_single, piA_single, map_zero]
    · intro n
      simp only [RingHom.comp_apply, PhiP_single, GamQ_mk, GamP_single, piA_single]
      congr 1
      ext k
      simp only [resA_apply]
      split_ifs with hk
      · exact cv_L F σ n k hk
      · rfl
  exact RingHom.congr_fun this x

theorem Phi_Gam (σ : { s : Finset (Fin r) // s ∈ F.cones })
    (y : CharRing d ⧸ conePerpIdeal F σ.1) : PhiP F σ (GamQ F σ.1 y) = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : (PhiP F σ).comp (GamP F σ.1) = Ideal.Quotient.mk _ := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, GamP_single, PhiP_single, map_zero]
    · intro m
      simp only [RingHom.comp_apply, GamP_single, PhiP_single]
      apply perp_single
      intro k hk
      rw [cv_L F σ _ k hk, resA_apply, if_pos hk]
  rw [GamQ_mk]
  exact RingHom.congr_fun this x

theorem Phi_pi (σ : { s : Finset (Fin r) // s ∈ F.cones }) (x : LaurentRing r) :
    PhiP F σ (piA σ.1 x) = PhiP F σ x := by
  have : (PhiP F σ).comp (piA σ.1) = PhiP F σ := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, piA_single, map_zero]
    · intro n; simp only [RingHom.comp_apply, piA_single, PhiP_single, L_res]
  exact RingHom.congr_fun this x

theorem Phi_compat (σ τ : { s : Finset (Fin r) // s ∈ F.cones }) (h : τ.1 ⊆ σ.1)
    (x : LaurentRing r) : coneRes F h (PhiP F σ x) = PhiP F τ x := by
  have : (coneRes F h).comp (PhiP F σ) = PhiP F τ := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, PhiP_single, map_zero, coneRes]
      rfl
    · intro n
      simp only [RingHom.comp_apply, PhiP_single, coneRes]
      erw [Ideal.Quotient.factor_mk]
      apply perp_single
      intro k hk
      rw [cv_L F σ n k (h hk), cv_L F τ n k hk]
  exact RingHom.congr_fun this x

theorem pi_Gam (σ τ : { s : Finset (Fin r) // s ∈ F.cones }) (h : τ.1 ⊆ σ.1)
    (y : CharRing d ⧸ conePerpIdeal F σ.1) :
    piA τ.1 (GamQ F σ.1 y) = GamQ F τ.1 (coneRes F h y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : (piA τ.1).comp (GamP F σ.1) = GamP F τ.1 := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, GamP_single, piA_single, map_zero]
    · intro m
      simp only [RingHom.comp_apply, GamP_single, piA_single, resA_resA]
      rw [Finset.inter_eq_left.mpr h]
  show piA τ.1 (GamP F σ.1 x) = GamP F τ.1 x
  exact RingHom.congr_fun this x

end Toric
end OMA.X210w2I

namespace OMA.X210w2I
open OMA.S_mo_454558 AddMonoidAlgebra

section Glob
variable {d r : ℕ} (F : SmoothFan d r)

noncomputable def PhiAll : LaurentRing r →+* PE F :=
  (RingHom.pi (fun σ => PhiP F σ)).codRestrict (PE F)
    (fun x σ τ h => Phi_compat F σ τ h x)

theorem PhiAll_apply (x : LaurentRing r) (σ : { s : Finset (Fin r) // s ∈ F.cones }) :
    (PhiAll F x : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones },
      CharRing d ⧸ conePerpIdeal F σ.1) σ = PhiP F σ x := rfl

theorem ker_PhiAll : RingHom.ker (PhiAll F) = kStanleyReisnerIdeal F := by
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker] at hg
    have h0 : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones }, PhiP F σ g = 0 := by
      intro σ
      have := congrArg (fun p : PE F => (p : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones },
        CharRing d ⧸ conePerpIdeal F σ.1) σ) hg
      simpa [PhiAll_apply] using this
    have key := injL (Finset.univ : Finset (Fin r)) ∅ (fun A => A ∈ F.cones)
      (Finset.disjoint_empty_right _) (fun A A' h1 h2 => F.down_closed h2 h1) g (by
        intro A _ hA
        rw [Finset.union_empty]
        have := Gam_Phi F ⟨A, hA⟩ g
        rw [h0 ⟨A, hA⟩, map_zero] at this
        exact this.symm)
    rw [Finset.union_empty, piA_univ] at key
    exact key
  · apply Ideal.span_le.mpr
    rintro p ⟨S, hS, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    apply Subtype.ext
    funext σ
    rw [PhiAll_apply]
    show PhiP F σ _ = 0
    obtain ⟨i, hiS, hiσ⟩ : ∃ i ∈ S, i ∉ σ.1 := by
      by_contra hcon
      push Not at hcon
      exact hS (F.down_closed σ.2 hcon)
    rw [← Phi_pi, map_prod]
    rw [Finset.prod_eq_zero hiS (by rw [piA_one_sub, if_neg hiσ]), map_zero]

theorem surj_PhiAll : Function.Surjective (PhiAll F) := by
  intro f
  let H : Finset (Fin r) → LaurentRing r := fun A =>
    if hA : A ∈ F.cones then GamQ F A ((f : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones },
      CharRing d ⧸ conePerpIdeal F σ.1) ⟨A, hA⟩) else 0
  obtain ⟨g, hg⟩ := glueL (Finset.univ : Finset (Fin r)) ∅ (fun A => A ∈ F.cones)
    (Finset.disjoint_empty_right _) (fun A A' h1 h2 => F.down_closed h2 h1) H (by
      intro A A' hAA' _ hA'
      have hA : A ∈ F.cones := F.down_closed hA' hAA'
      rw [Finset.union_empty]
      simp only [H, dif_pos hA, dif_pos hA']
      rw [pi_Gam F ⟨A', hA'⟩ ⟨A, hA⟩ hAA']
      congr 1
      exact f.2 ⟨A', hA'⟩ ⟨A, hA⟩ hAA')
  refine ⟨g, Subtype.ext (funext fun σ => ?_)⟩
  rw [PhiAll_apply, ← Phi_pi]
  have := hg σ.1 (Finset.subset_univ _) σ.2
  rw [Finset.union_empty] at this
  rw [this]
  simp only [H, dif_pos σ.2]
  exact Phi_Gam F σ _

theorem Phi_charMonomial (m : Fin d → ℤ) :
    PhiAll F (charMonomial F m) = rtMap F (single m 1) := by
  apply Subtype.ext
  funext σ
  rw [PhiAll_apply, charMonomial_eq, PhiP_single]
  show _ = Ideal.Quotient.mk _ (single m 1)
  apply perp_single
  intro k hk
  rw [cv_L F σ _ k hk]

noncomputable def eIso : KSR F ≃+* PE F :=
  (Ideal.quotEquivOfEq (ker_PhiAll F).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surj_PhiAll F))

theorem eIso_mk (x : LaurentRing r) :
    eIso F (Ideal.Quotient.mk (kStanleyReisnerIdeal F) x) = PhiAll F x := by
  simp [eIso, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem part1 : ∃ e : KSR F ≃+* PE F,
        ∀ m : Fin d → ℤ,
          e (Ideal.Quotient.mk (kStanleyReisnerIdeal F) (charMonomial F m)) =
            rtMap F (AddMonoidAlgebra.single m (1 : ℤ)) :=
  ⟨eIso F, fun m => by rw [eIso_mk, Phi_charMonomial]⟩

theorem map_mult : Ideal.map (PhiAll F) (multLinearIdeal F) =
    Ideal.map (rtMap F) (augIdeal d) := by
  rw [multLinearIdeal, augIdeal, Ideal.map_span, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨m, rfl⟩, rfl⟩
    exact ⟨single m 1 - 1, ⟨m, rfl⟩, by rw [map_sub, map_sub, map_one, map_one,
      Phi_charMonomial]⟩
  · rintro ⟨q, ⟨m, rfl⟩, rfl⟩
    exact ⟨charMonomial F m - 1, ⟨m, rfl⟩, by rw [map_sub, map_sub, map_one, map_one,
      Phi_charMonomial]⟩

theorem part2 : Nonempty (KPres F ≃+* K0Toric F) := by
  let Ψ : LaurentRing r →+* K0Toric F :=
    (Ideal.Quotient.mk (Ideal.map (rtMap F) (augIdeal d))).comp (PhiAll F)
  have hΨ : Function.Surjective Ψ :=
    (Ideal.Quotient.mk_surjective).comp (surj_PhiAll F)
  have hker : RingHom.ker Ψ = kStanleyReisnerIdeal F ⊔ multLinearIdeal F := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← map_mult, Ideal.comap_map_of_surjective _
      (surj_PhiAll F), ← RingHom.ker_eq_comap_bot, ker_PhiAll, sup_comm]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hΨ)⟩

theorem cm_add (m m' : Fin d → ℤ) :
    charMonomial F (m + m') = charMonomial F m * charMonomial F m' := by
  rw [charMonomial_eq, charMonomial_eq, charMonomial_eq, single_mul_single, map_add, mul_one]

theorem cm_zero : charMonomial F 0 = 1 := by
  rw [charMonomial_eq, map_zero, AddMonoidAlgebra.one_def]

theorem part3 : multLinearIdeal F =
        Ideal.span { p : LaurentRing r |
          ∃ a : Fin d, p = charMonomial F (Pi.single a (1 : ℤ)) - 1 } := by
  set I' := Ideal.span { p : LaurentRing r |
          ∃ a : Fin d, p = charMonomial F (Pi.single a (1 : ℤ)) - 1 }
  apply le_antisymm
  · let S : AddSubgroup (Fin d → ℤ) :=
      { carrier := { m | charMonomial F m - 1 ∈ I' }
        add_mem' := by
          intro m m' hm hm'
          simp only [Set.mem_ofPred_eq] at *
          have : charMonomial F (m + m') - 1 =
              charMonomial F m * (charMonomial F m' - 1) + (charMonomial F m - 1) := by
            rw [cm_add]; ring
          rw [this]; exact I'.add_mem (I'.mul_mem_left _ hm') hm
        zero_mem' := by simp [cm_zero]
        neg_mem' := by
          intro m hm
          simp only [Set.mem_ofPred_eq] at *
          have h1 : charMonomial F (-m) * charMonomial F m = 1 := by
            rw [← cm_add, neg_add_cancel, cm_zero]
          have : charMonomial F (-m) - 1 = -(charMonomial F (-m) * (charMonomial F m - 1)) := by
            linear_combination h1
          rw [this]; exact I'.neg_mem (I'.mul_mem_left _ hm) }
    have hS : ∀ m, m ∈ S := by
      intro m
      have hm : m = ∑ a : Fin d, m a • Pi.single a (1 : ℤ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hm]
      refine AddSubgroup.sum_mem _ (fun a _ => AddSubgroup.zsmul_mem _ ?_ _)
      exact Ideal.subset_span ⟨a, rfl⟩
    apply Ideal.span_le.mpr
    rintro p ⟨m, rfl⟩
    exact hS m
  · apply Ideal.span_le.mpr
    rintro p ⟨a, rfl⟩
    exact Ideal.subset_span ⟨Pi.single a 1, rfl⟩

end Glob
end OMA.X210w2I

theorem OMA.solution : type_of% @OMA.S_mo_454558.main :=
  fun F => ⟨OMA.X210w2I.part1 F, OMA.X210w2I.part2 F, OMA.X210w2I.part3 F⟩
