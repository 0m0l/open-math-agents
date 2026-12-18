import OMAReductions.R_Erdos241_erdos_241_R3

/-!
Normalize a set with unique triple sums by translating its minimum to zero and
choosing the more balanced of the two orientations of its span.
-/

namespace OMA.Erdos241Normalization

open Finset

private def TripleUnique (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = 3 → t.card = 3 →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

private lemma affine_sum (g : ℕ → ℕ) (a b : ℤ) (s : Multiset ℕ)
    (h : ∀ x ∈ s, (g x : ℤ) = a * (x : ℤ) + b) :
    ((s.map g).sum : ℤ) = a * (s.sum : ℤ) + (s.card : ℤ) * b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

private lemma image_unique {A : Finset ℕ} (hA : TripleUnique A) (f g : ℕ → ℕ)
    (hg : ∀ x ∈ A, g (f x) = x) (a b : ℤ)
    (hab : ∀ y ∈ A.image f, (g y : ℤ) = a * (y : ℤ) + b) :
    TripleUnique (A.image f) := by
  intro s t hs ht hsm htm hsum
  have gmaps : ∀ y ∈ A.image f, g y ∈ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simpa [hg x hx] using hx
  have inv : ∀ y ∈ A.image f, f (g y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hg x hx]
  have hst : s.map g = t.map g := by
    apply hA _ _ (by simpa) (by simpa)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact gmaps y (hsm y hy)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact gmaps y (htm y hy)
    · have h₁ := affine_sum g a b s (fun x hx => hab x (hsm x hx))
      have h₂ := affine_sum g a b t (fun x hx => hab x (htm x hx))
      rw [hs, hsum, ← ht, ← h₂] at h₁
      exact_mod_cast h₁
  have back (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ A.image f) : (m.map g).map f = m := by
    rw [Multiset.map_map]
    calc
      _ = m.map id := Multiset.map_congr rfl (fun x hx => inv x (hm x hx))
      _ = m := Multiset.map_id _
  rw [← back s hsm, ← back t htm, hst]

private lemma cube_le_span {A : Finset ℕ} (hA : TripleUnique A) {d : ℕ}
    (hd : ∀ x ∈ A, x ≤ d) : A.card ^ 3 ≤ 6 * (3 * d + 1) := by
  classical
  -- The symmetric cube injects by summation into the integers from zero to three times the span.
  let vals (s : Sym (↥A) 3) : Multiset ℕ := (s : Multiset (↥A)).map Subtype.val
  have scard (s : Sym (↥A) 3) : (vals s).card = 3 := by
    change ((s : Multiset (↥A)).map Subtype.val).card = _
    rw [Multiset.card_map]
    exact s.property
  have smem (s : Sym (↥A) 3) : ∀ x ∈ vals s, x ∈ A := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact y.property
  let sums (s : Sym (↥A) 3) : Fin (3 * d + 1) :=
    ⟨(vals s).sum, by
      have hh := Multiset.sum_le_card_nsmul (vals s) d (fun x hx => hd x (smem s x hx))
      rw [scard s, Nat.nsmul_eq_mul] at hh
      omega⟩
  have hinj : Function.Injective sums := by
    intro s t h
    apply Sym.coe_injective
    apply Multiset.map_injective Subtype.val_injective
    exact hA _ _ (scard s) (scard t) (smem s) (smem t) (congrArg Fin.val h)
  have hc := Fintype.card_le_of_injective sums hinj
  rw [Fintype.card_fin, Sym.card_sym_eq_choose, Fintype.card_coe] at hc
  have hfac := Nat.ascFactorial_eq_factorial_mul_choose' A.card 3
  norm_num [Nat.ascFactorial_succ, Nat.factorial_succ] at hfac
  have hc' : 6 * (A.card + 3 - 1).choose 3 ≤ 6 * (3 * d + 1) :=
    Nat.mul_le_mul_left 6 hc
  calc
    A.card ^ 3 ≤ (A.card + 2) * ((A.card + 1) * A.card) := by
      nlinarith
    _ = 6 * (A.card + 3 - 1).choose 3 := hfac
    _ ≤ _ := hc'

private lemma sorted_eq {B : Finset ℕ} (hB : TripleUnique B)
    {a b c x y z : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : a + b + c = x + y + z) : a = x ∧ b = y ∧ c = z := by
  have hm : ([a,b,c] : Multiset ℕ) = ([x,y,z] : Multiset ℕ) := by
    refine hB _ _ (by simp) (by simp) ?_ ?_ ?_
    · intro k hk
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    · intro k hk
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    · simpa [Multiset.sum_coe, List.sum_cons, Nat.add_assoc] using he
  have hleft : ([a,b,c] : List ℕ).Pairwise (· ≤ ·) := by
    simp [hab, hbc, hab.trans hbc]
  have hright : ([x,y,z] : List ℕ).Pairwise (· ≤ ·) := by
    simp [hxy, hyz, hxy.trans hyz]
  simpa using List.Perm.eq_of_pairwise' hleft hright (Multiset.coe_eq_coe.mp hm)

private lemma signed_cap {B : Finset ℕ} (hB : TripleUnique B)
    (u : ℤ) (hu : ∀ x ∈ B, u ≠ (x : ℤ)) :
    ((B ×ˢ B ×ˢ B).filter (fun t => (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)).card ≤ 2 := by
  classical
  let T := (B ×ˢ B ×ˢ B).filter (fun t => (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)
  change T.card ≤ 2
  by_cases hn : T.Nonempty
  · obtain ⟨⟨a, b, c⟩, ht⟩ := hn
    have hh := mem_filter.mp ht
    obtain ⟨ha, hb, hc⟩ := by simpa only [mem_product] using hh.1
    have he : (a : ℤ) + b - c = u := hh.2
    have hsub : T ⊆ {(a,b,c), (b,a,c)} := by
      rintro ⟨x,y,z⟩ hs
      have hk := mem_filter.mp hs
      obtain ⟨hx, hy, hz⟩ := by simpa only [mem_product] using hk.1
      have he' : (x : ℤ) + y - z = u := hk.2
      -- Moving the negative terms across gives equal triple sums. Since the value is outside
      -- the set, the negative terms must match, leaving only the order of the positive terms.
      have hm : z ::ₘ a ::ₘ b ::ₘ 0 = c ::ₘ x ::ₘ y ::ₘ 0 := by
        refine hB _ _ (by simp) (by simp) ?_ ?_ ?_
        · intro k h
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
          rcases h with rfl | rfl | rfl <;> assumption
        · intro k h
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
          rcases h with rfl | rfl | rfl <;> assumption
        · simp only [Multiset.sum_cons, Multiset.sum_zero, Nat.add_zero]
          omega
      have hzmem : z ∈ c ::ₘ x ::ₘ y ::ₘ (0 : Multiset ℕ) :=
        hm ▸ Multiset.mem_cons_self _ _
      have hzc : z = c := by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzmem
        rcases hzmem with h | h | h
        · exact h
        · exact (hu y hy (by omega)).elim
        · exact (hu x hx (by omega)).elim
      subst z
      have hpair : a ::ₘ b ::ₘ (0 : Multiset ℕ) = x ::ₘ y ::ₘ 0 :=
        (Multiset.cons_inj_right c).mp hm
      have hxmem : x ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ) :=
        hpair.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hxmem
      rcases hxmem with rfl | rfl
      · have : y = b := by omega
        subst y
        exact mem_insert_self _ _
      · have : y = a := by omega
        subst y
        exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem normalization : OMA.R_Erdos241_erdos_241_R3.H3 := by
  classical
  intro M A hM hA hU
  by_cases hne : A.Nonempty
  · let l := A.min' hne
    let r := A.max' hne
    let d := r - l
    have hl : l ∈ A := min'_mem A hne
    have hr : r ∈ A := max'_mem A hne
    have hlo (x : ℕ) (hx : x ∈ A) : l ≤ x := min'_le A x hx
    have hhi (x : ℕ) (hx : x ∈ A) : x ≤ r := le_max' A x hx
    have hdr : d ≤ M := (Nat.sub_le _ _).trans (mem_Icc.mp (hA hr)).2
    let D := A.image (fun x => x - l)
    let R := A.image (fun x => r - x)
    have hDcard : D.card = A.card := by
      apply card_image_iff.mpr
      intro x hx y hy he
      simp only at he
      have := hlo x hx
      have := hlo y hy
      omega
    have hRcard : R.card = A.card := by
      apply card_image_iff.mpr
      intro x hx y hy he
      simp only at he
      have := hhi x hx
      have := hhi y hy
      omega
    have hDbd (v : ℕ) (hv : v ∈ D) : v ≤ d := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact Nat.sub_le_sub_right (hhi x hx) _
    have hRbd (v : ℕ) (hv : v ∈ R) : v ≤ d := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact Nat.sub_le_sub_left (hlo x hx) _
    have hD : TripleUnique D := by
      refine image_unique (A := A) hU (fun x => x - l) (fun y => y + l) ?_ 1 l ?_
      · intro x hx
        exact Nat.sub_add_cancel (hlo x hx)
      · intro y _
        simp
    have hR : TripleUnique R := by
      refine image_unique (A := A) hU (fun x => r - x) (fun y => r - y) ?_ (-1) r ?_
      · intro x hx
        have := hhi x hx
        omega
      · intro y hy
        rw [Int.ofNat_sub ((hRbd y hy).trans (Nat.sub_le _ _))]
        ring
    by_cases hw : M / 24 < d
    · right
      have hD0 : 0 ∈ D := mem_image.mpr ⟨l, hl, Nat.sub_self _⟩
      have hR0 : 0 ∈ R := mem_image.mpr ⟨r, hr, Nat.sub_self _⟩
      have hDd : d ∈ D := mem_image.mpr ⟨r, hr, rfl⟩
      have hRd : d ∈ R := mem_image.mpr ⟨l, hl, rfl⟩
      -- The two orientations have complementary sums, so one meets the balance inequality.
      have hsum : (∑ x ∈ D, x) + (∑ x ∈ R, x) = A.card * d := by
        rw [show (∑ x ∈ D, x) = ∑ x ∈ A, (x - l) from
          sum_image (card_image_iff.mp hDcard)]
        rw [show (∑ x ∈ R, x) = ∑ x ∈ A, (r - x) from
          sum_image (card_image_iff.mp hRcard)]
        rw [← sum_add_distrib]
        apply sum_const_nat
        intro x hx
        have := hlo x hx
        have := hhi x hx
        omega
      obtain ⟨B, hBc, h0, hd, hb, hu, hbal⟩ :
          ∃ B : Finset ℕ, B.card = A.card ∧ 0 ∈ B ∧ d ∈ B ∧
            (∀ x ∈ B, x ≤ d) ∧ TripleUnique B ∧ 2 * (∑ x ∈ B, x) ≤ B.card * M := by
        by_cases hbal : 2 * (∑ x ∈ D, x) ≤ D.card * M
        · exact ⟨D, hDcard, hD0, hDd, hDbd, hD, hbal⟩
        · refine ⟨R, hRcard, hR0, hRd, hRbd, hR, ?_⟩
          have hle := Nat.mul_le_mul_left A.card hdr
          rw [hRcard]
          rw [hDcard] at hbal
          omega
      refine ⟨B, hBc, h0, fun x hx => mem_Icc.mpr ⟨Nat.zero_le _, (hb x hx).trans hdr⟩,
        ⟨d, hd, hw⟩, hbal, ?_, signed_cap hu⟩
      intro a b c x y z ha hb hc hx hy hz hab hbc hxy hyz he
      exact sorted_eq hu ha hb hc hx hy hz hab hbc hxy hyz he
    · left
      have h := cube_le_span hD hDbd
      rw [hDcard] at h
      omega
  · left
    simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end OMA.Erdos241Normalization

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R3.H3 := by
  exact OMA.Erdos241Normalization.normalization
