import OMAStatements.S_mo_422901

open Ordinal Set OMA.S_mo_422901

namespace OMA.P_mo_422901

private lemma equicardinal_of_countable_infinite {A : Type*} {X Y : Set A}
    (hx : X.Countable) (hy : Y.Countable) (hxi : X.Infinite) (hyi : Y.Infinite) :
    Equicardinal X Y := by
  letI : Countable X := hx
  letI : Countable Y := hy
  letI : Infinite X := hxi.to_subtype
  letI : Infinite Y := hyi.to_subtype
  exact Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 X).trans (Cardinal.mk_eq_aleph0 Y).symm)

private lemma singleton_regular {A : Type*} [LinearOrder A] (a : A) : RegularSet {a} := by
  intro Y hY
  obtain ⟨y, hy, _⟩ := hY.2 a (by simp)
  have hya : y = a := by simpa using hY.1 hy
  have hy' : a ∈ Y := hya ▸ hy
  have heq : Y = {a} := Subset.antisymm hY.1 (by simpa using hy')
  subst Y
  exact ⟨Equiv.refl _⟩

private lemma icc_infinite {A : Type*} [LinearOrder A] {X : Set A}
    (hX : ICC X) : X.Infinite := by
  intro hfin
  rcases hX.1 with ⟨a, ha, b, hb, hab⟩
  obtain ⟨m, hm, hmax⟩ := X.exists_max_image id hfin ⟨a, ha⟩
  have hcof : CofinalIn ({m} : Set A) X :=
    ⟨by simpa using hm, fun x hx => ⟨m, by simp, hmax x hx⟩⟩
  obtain ⟨e⟩ := hX.2.1 _ hcof
  have he : (⟨a, ha⟩ : X) = ⟨b, hb⟩ := e.injective (Subsingleton.elim _ _)
  exact hab (congrArg Subtype.val he)

private lemma no_limit_univ (A : Type*) [LinearOrder A] :
    ¬ ∃ l : A, IsLimit l univ := by
  rintro ⟨l, hl⟩
  exact (lt_irrefl l) ((hl l).2 le_rfl l (by simp))

private lemma finite_nat_prefix (n : ℕ) : Finite (Set.Iio (n : Ordinal)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  rw [Cardinal.mk_Iio_ordinal]
  simp

private lemma finite_of_strict_bound {o : Ordinal} {X : Set (Iio o)} {n : ℕ}
    (h : ∀ x ∈ X, x.val < (n : Ordinal)) : X.Finite := by
  letI := finite_nat_prefix n
  let f : X → Iio (n : Ordinal) := fun x => ⟨x.val.val, h x.val x.property⟩
  apply Finite.of_injective f
  intro a b he
  have hval : a.val.val = b.val.val := congrArg (fun z : Iio (n : Ordinal) => z.val) he
  exact Subtype.ext (Subtype.ext hval)

private def naturalPoint (o : Ordinal) (ho : ω ≤ o) (n : ℕ) : Iio o :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans_le ho⟩

private def positiveNaturals (o : Ordinal) (ho : ω ≤ o) : Set (Iio o) :=
  range (fun n => naturalPoint o ho (n + 1))

private lemma positiveNaturals_infinite (o : Ordinal) (ho : ω ≤ o) :
    (positiveNaturals o ho).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h : ((a + 1 : ℕ) : Ordinal) = ((b + 1 : ℕ) : Ordinal) := congrArg Subtype.val hab
  exact Nat.succ.inj (by exact_mod_cast h)

private lemma naturalPoint_succ_isLimit (o : Ordinal) (ho : ω ≤ o) (n : ℕ) :
    IsLimit (naturalPoint o ho (n + 1)) {naturalPoint o ho n} := by
  intro m
  simp only [mem_singleton_iff, forall_eq]
  change (n : Ordinal) < m.val ↔ ((n + 1 : ℕ) : Ordinal) ≤ m.val
  rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.succ_le_iff]

private lemma positiveNaturals_icc (o : Ordinal) (ho : ω ≤ o) : ICC (positiveNaturals o ho) := by
  have hcount : (positiveNaturals o ho).Countable := Set.countable_range _
  have hinf := positiveNaturals_infinite o ho
  refine ⟨⟨naturalPoint o ho 1, ⟨0, rfl⟩, naturalPoint o ho 2, ⟨1, rfl⟩, ?_⟩, ?_, ?_⟩
  · intro h
    have he := congrArg Subtype.val h
    change ((1 : ℕ) : Ordinal) = ((2 : ℕ) : Ordinal) at he
    have hnat : (1 : ℕ) = 2 := by exact_mod_cast he
    omega
  · intro Y hY
    apply equicardinal_of_countable_infinite hcount (hcount.mono hY.1) hinf
    intro hfin
    obtain ⟨y₀, hy₀, _⟩ := hY.2 (naturalPoint o ho 1) ⟨0, rfl⟩
    obtain ⟨y, hy, hymax⟩ := Y.exists_max_image id hfin ⟨y₀, hy₀⟩
    obtain ⟨n, hn⟩ := hY.1 hy
    obtain ⟨w, hw, hwle⟩ := hY.2 (naturalPoint o ho (n + 2)) ⟨n + 1, rfl⟩
    have hle := hwle.trans (hymax w hw)
    rw [← hn] at hle
    change ((n + 2 : ℕ) : Ordinal) ≤ ((n + 1 : ℕ) : Ordinal) at hle
    exact (Nat.not_succ_le_self (n + 1)) (by exact_mod_cast hle)
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, singleton_regular _, naturalPoint_succ_isLimit o ho n⟩

private lemma positiveNaturals_omega_limit {o : Ordinal} (ho : ω < o) :
    IsLimit (⟨ω, ho⟩ : Iio o) (positiveNaturals o ho.le) := by
  intro m
  constructor
  · intro h
    change ω ≤ m.val
    by_contra! hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
    have ht := h (naturalPoint o ho.le (n + 1)) ⟨n, rfl⟩
    change ((n + 1 : ℕ) : Ordinal) < m.val at ht
    rw [hn] at ht
    have hnat : n + 1 < n := by exact_mod_cast ht
    omega
  · rintro h _ ⟨n, rfl⟩
    exact (Ordinal.natCast_lt_omega0 (n + 1)).trans_le h

private lemma omega_accessible : Accessibility (Iio (ω : Ordinal)) := by
  intro X
  have hall : (univ : Set (Iio (ω : Ordinal))).Countable := by
    rw [show (univ : Set (Iio (ω : Ordinal))) = range (naturalPoint ω le_rfl) by
      ext x
      simp only [mem_univ, true_iff, mem_range]
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp x.property
      exact ⟨n, Subtype.ext hn.symm⟩]
    exact Set.countable_range _
  have hcount := hall.mono (subset_univ X)
  by_cases hf : X.Finite
  · have hl : ∃ l : Iio (ω : Ordinal), IsLimit l X := by
      rcases X.eq_empty_or_nonempty with rfl | hne
      · refine ⟨naturalPoint ω le_rfl 0, fun m => ⟨fun _ => ?_, fun _ x hx => ?_⟩⟩
        · change (0 : Ordinal) ≤ m.val
          exact bot_le
        · change False at hx
          exact hx.elim
      · obtain ⟨x, hx, hmax⟩ := X.exists_max_image id hf hne
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp x.property
        have he : naturalPoint ω le_rfl n = x := Subtype.ext hn.symm
        refine ⟨naturalPoint ω le_rfl (n + 1), fun m => ?_⟩
        rw [← naturalPoint_succ_isLimit ω le_rfl n m, he]
        simp only [mem_singleton_iff, forall_eq]
        exact ⟨fun h => h x hx, fun h a ha => (hmax a ha).trans_lt h⟩
    have hn : ¬ ∃ Y, ICC Y ∧ Equicardinal X Y := by
      rintro ⟨Y, hy, ⟨e⟩⟩
      letI : Finite X := hf
      exact icc_infinite hy (Finite.of_injective e.symm e.symm.injective)
    exact iff_of_true hl hn
  · have hl : ¬ ∃ l : Iio (ω : Ordinal), IsLimit l X := by
      rintro ⟨l, h⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp l.property
      apply hf (finite_of_strict_bound (n := n) (fun x hx => ?_))
      rw [← hn]
      exact (h l).2 le_rfl x hx
    have hw : ∃ Y, ICC Y ∧ Equicardinal X Y :=
      ⟨_, positiveNaturals_icc ω le_rfl,
        equicardinal_of_countable_infinite hcount (Set.countable_range _)
          hf (positiveNaturals_infinite ω le_rfl)⟩
    exact iff_of_false hl (not_not_intro hw)

end OMA.P_mo_422901

open OMA.P_mo_422901

theorem OMA.solution : type_of% @OMA.S_mo_422901.main := by
  intro o
  constructor
  · intro h
    rcases lt_trichotomy o ω with hl | heq | hg
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hl
      letI := finite_nat_prefix n
      have hn : ¬ ∃ Y : Set (Iio (n : Ordinal)), ICC Y ∧ Equicardinal univ Y := by
        rintro ⟨Y, hY, _⟩
        exact icc_infinite hY (Set.toFinite Y)
      exact (no_limit_univ _ ((h univ).2 hn)).elim
    · exact heq
    · have hi := positiveNaturals_icc o hg.le
      have hlim : ∃ l : Iio o, IsLimit l (positiveNaturals o hg.le) :=
        ⟨⟨ω, hg⟩, positiveNaturals_omega_limit hg⟩
      exact ((h _).1 hlim ⟨_, hi, ⟨Equiv.refl _⟩⟩).elim
  · rintro rfl
    exact omega_accessible
