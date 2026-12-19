import OMAStatements.S_arxiv_2306_17377

-- Credit: @RiverMint78

/-!
# Local event criteria for the Stokes wave interlacing

Separates the global primary branch, finiteness and disjointness of its event
sets on bounded parameter intervals, and the next-event comparison of
steepness. The proof constructs the two sequences recursively and proves
that neither misses events. Finiteness rules out an infinite enumeration
that accumulates at a finite branch parameter.

Source: Dyachenko and Semenova, arXiv:2306.17377, Section 6.1, Eq. (50).
-/

namespace OMA.R_arxiv_2306_17377_R1

open Filter Set OMA.S_arxiv_2306_17377
open scoped Topology

private def speedPoints (branch : ℝ → Wave) : Set ℝ :=
  {t | 0 < t ∧ IsSpeedTurningPoint branch t}

private def doublingPoints (branch : ℝ → Wave) : Set ℝ :=
  {t | 0 < t ∧ IsPeriodDoubling (branch t)}

/-- A primary branch with its limiting and maximal steepness. -/
def H1 : Prop :=
  ∃ (branch : ℝ → Wave) (sLimit : ℝ), IsPrimary branch ∧
    IsLUB (steepness '' (branch '' Ici 0)) sLimit ∧
    Tendsto (fun t => steepness (branch t)) atTop (𝓝 sLimit)

/-- The two events do not coincide and have only finitely many parameters in
each initial bounded interval, including near the flat wave. -/
def H2 : Prop :=
  ∀ branch, IsPrimary branch →
    Disjoint (speedPoints branch) (doublingPoints branch) ∧
    ∀ R : ℝ, ((speedPoints branch ∪ doublingPoints branch) ∩ Iic R).Finite

/-- At the flat wave or a speed extremum the next event doubles the period.
At a period-doubling event the next one is a speed extremum. The two
comparisons of steepness are local to those consecutive events. -/
def H3 : Prop :=
  ∀ branch, IsPrimary branch →
    (∀ a, a = 0 ∨ a ∈ speedPoints branch →
      ∃ b ∈ doublingPoints branch, a < b ∧
        (∀ t ∈ speedPoints branch ∪ doublingPoints branch, t ∉ Ioo a b) ∧
        steepness (branch a) < steepness (branch b)) ∧
    (∀ a ∈ doublingPoints branch,
      ∃ b ∈ speedPoints branch, a < b ∧
        (∀ t ∈ speedPoints branch ∪ doublingPoints branch, t ∉ Ioo a b) ∧
        steepness (branch a) < steepness (branch b))

section

private theorem enumerate {S D : Set ℝ} (f : ℝ → ℝ)
    (positive : ∀ x ∈ S ∪ D, 0 < x) (disj : Disjoint S D)
    (finite : ∀ R : ℝ, ((S ∪ D) ∩ Iic R).Finite)
    (fromS : ∀ a, a = 0 ∨ a ∈ S → ∃ b ∈ D, a < b ∧
      (∀ t ∈ S ∪ D, t ∉ Ioo a b) ∧ f a < f b)
    (fromD : ∀ a ∈ D, ∃ b ∈ S, a < b ∧
      (∀ t ∈ S ∪ D, t ∉ Ioo a b) ∧ f a < f b) :
    ∃ (s d : ℕ → ℝ), s 0 = 0 ∧ d 0 = 0 ∧ StrictMono s ∧ StrictMono d ∧
      Tendsto s atTop atTop ∧ Tendsto d atTop atTop ∧
      (∀ t, t ∈ S ↔ ∃ k : ℕ, t = s (k + 1)) ∧
      (∀ t, t ∈ D ↔ ∃ k : ℕ, t = d (k + 1)) ∧
      (∀ k : ℕ, f (s k) < f (d (k + 1)) ∧ f (d (k + 1)) < f (s (k + 1))) := by
  classical
  let nextD (a : {r : ℝ // r = 0 ∨ r ∈ S}) : D :=
    ⟨(fromS a.1 a.2).choose, (fromS a.1 a.2).choose_spec.1⟩
  let nextS (a : D) : {r : ℝ // r = 0 ∨ r ∈ S} :=
    ⟨(fromD a.1 a.2).choose, Or.inr (fromD a.1 a.2).choose_spec.1⟩
  let seq : ℕ → {r : ℝ // r = 0 ∨ r ∈ S} :=
    Nat.rec ⟨0, Or.inl rfl⟩ (fun _ u => nextS (nextD u))
  let s : ℕ → ℝ := fun n => (seq n).1
  let mid : ℕ → ℝ := fun n => (nextD (seq n)).1
  let d : ℕ → ℝ
    | 0 => 0
    | n + 1 => mid n
  have hmid (n : ℕ) : mid n ∈ D := (nextD (seq n)).2
  have hspos (n : ℕ) : s (n + 1) ∈ S :=
    (fromD (nextD (seq n)).1 (nextD (seq n)).2).choose_spec.1
  have first (n : ℕ) : s n < mid n ∧
      (∀ t ∈ S ∪ D, t ∉ Ioo (s n) (mid n)) ∧ f (s n) < f (mid n) :=
    (fromS (seq n).1 (seq n).2).choose_spec.2
  have second (n : ℕ) : mid n < s (n + 1) ∧
      (∀ t ∈ S ∪ D, t ∉ Ioo (mid n) (s (n + 1))) ∧ f (mid n) < f (s (n + 1)) :=
    (fromD (nextD (seq n)).1 (nextD (seq n)).2).choose_spec.2
  have smono : StrictMono s :=
    strictMono_nat_of_lt_succ fun n => (first n).1.trans (second n).1
  have dmono : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact positive _ (Or.inr (hmid 0))
    | succ n => exact (second n).1.trans (first (n + 1)).1
  have atop : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro R
    have past : ∃ n, R ≤ s n := by
      by_contra! h
      have sub : Set.range (fun n => s (n + 1)) ⊆ (S ∪ D) ∩ Iic R := by
        rintro _ ⟨n, rfl⟩
        exact ⟨Or.inl (hspos n), (h (n + 1)).le⟩
      have hi : Function.Injective (fun n => s (n + 1)) :=
        smono.injective.comp (fun _ _ heq => Nat.succ.inj heq)
      exact (Set.infinite_range_of_injective hi) ((finite R).subset sub)
    obtain ⟨n, hn⟩ := past
    exact eventually_atTop.2 ⟨n, fun m hm => hn.trans (smono.monotone hm)⟩
  have btop : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 atop R)
    exact eventually_atTop.2 ⟨n + 1, fun m hm =>
      (hn _ le_rfl).trans (((first n).1.le : s n ≤ d (n + 1)).trans (dmono.monotone hm))⟩
  have cover (t : ℝ) (ht : t ∈ S ∪ D) :
      (∃ n, t = s (n + 1)) ∨ (∃ n, t = mid n) := by
    have cross : ∃ n, t ≤ s (n + 1) := by
      obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 atop t)
      exact ⟨n, hn _ (Nat.le_succ n)⟩
    let n := Nat.find cross
    have hr : t ≤ s (n + 1) := Nat.find_spec cross
    have hl : s n < t := by
      cases hn : n with
      | zero => exact positive t ht
      | succ k =>
        have hk : k < Nat.find cross := by
          change k < n
          omega
        exact lt_of_not_ge (Nat.find_min cross hk)
    rcases hr.lt_or_eq with hrt | hrt
    · rcases lt_trichotomy t (mid n) with h | h | h
      · exact False.elim ((first n).2.1 t ht ⟨hl, h⟩)
      · exact Or.inr ⟨n, h⟩
      · exact False.elim ((second n).2.1 t ht ⟨h, hrt⟩)
    · exact Or.inl ⟨n, hrt⟩
  refine ⟨s, d, rfl, rfl, smono, dmono, atop, btop, ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro ht
      rcases cover t (Or.inl ht) with h | ⟨n, rfl⟩
      · exact h
      · exact False.elim (Set.disjoint_left.mp disj ht (hmid n))
    · rintro ⟨n, rfl⟩
      exact hspos n
  · intro t
    constructor
    · intro ht
      rcases cover t (Or.inr ht) with ⟨n, rfl⟩ | h
      · exact False.elim (Set.disjoint_left.mp disj (hspos n) ht)
      · exact h
    · rintro ⟨n, rfl⟩
      exact hmid n
  · intro n
    exact ⟨(first n).2.2, (second n).2.2⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2306_17377.main := by
  rintro ⟨branch, limit, hp, hsup, hlim⟩ hfinite hnext
  obtain ⟨hdisj, hfin⟩ := hfinite branch hp
  obtain ⟨hstepS, hstepD⟩ := hnext branch hp
  have pos : ∀ t ∈ speedPoints branch ∪ doublingPoints branch, 0 < t := by
    rintro t (h | h)
    · exact h.1
    · exact h.1
  obtain ⟨s, d, hs0, hd0, hsm, hdm, hst, hdt, hs, hd, hcompare⟩ :=
    enumerate (fun t => steepness (branch t)) pos hdisj hfin hstepS hstepD
  refine ⟨branch, hp, limit, s, d, hsup, hlim, hs0, hd0, hsm, hdm, hst, hdt, ?_, ?_, hcompare⟩
  · intro t ht
    simpa only [speedPoints, mem_ofPred_eq, ht, true_and] using hs t
  · intro t ht
    simpa only [doublingPoints, mem_ofPred_eq, ht, true_and] using hd t

end OMA.R_arxiv_2306_17377_R1
