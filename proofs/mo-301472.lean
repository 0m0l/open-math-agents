import OMAStatements.S_mo_301472

/- Based on the proof in #78701 and Sam Hopkins's comment on MathOverflow.
See also Per Alexandersson's answer https://mathoverflow.net/a/301490.
For uniqueness, compare partners
at each closing endpoint in increasing order. -/
open Finset

namespace OMA.P301472

variable {N : ℕ}

/-- `m` restricted to the point set `s` is a noncrossing perfect matching of `s`. -/
def NCMOn (s : Finset (Fin N)) (m : Fin N → Fin N) : Prop :=
  (∀ x ∈ s, m x ∈ s ∧ m x ≠ x ∧ m (m x) = x) ∧
    (∀ a ∈ s, ∀ c ∈ s, a < c → c < m a → ¬ m a < m c)

/-- On `s`, the smaller endpoints of the arcs of `m` are exactly the points of `U`. -/
def OpensOn (s : Finset (Fin N)) (m : Fin N → Fin N) (U : Finset (Fin N)) : Prop :=
  ∀ x ∈ s, (x ∈ U ↔ x < m x)

/-- Ballot condition: every prefix has at least as many points of `U` as of `s \ U`, with
equality overall. -/
def Ballot (s U : Finset (Fin N)) : Prop :=
  U ⊆ s ∧ (∀ k : Fin N, ((s \ U).filter (· ≤ k)).card ≤ (U.filter (· ≤ k)).card) ∧
    U.card = (s \ U).card

section

open OMA.S_mo_301472

variable {b : ℕ} {T : SYT b} {m m' : Equiv.Perm (Fin (2 * b))}

/-- If the second matching takes a later opener v for c, then the first
matching must close v strictly before c. The two matchings already agree there. -/
lemma closer_le (h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T)
    (h' : IsPerfectMatching m' ∧ IsNoncrossing m' ∧ Corresponds m' T)
    {c : Fin (2 * b)} (hc : ∃ j, T.entry (1, j) = c)
    (ih : ∀ x, x < c → (∃ j, T.entry (1, j) = x) → m x = m' x) :
    m' c ≤ m c := by
  by_contra! hlt
  let v := m' c
  have hvc : v < c := (h'.2.2 c).2.mp hc
  have hv : m' v = c := (h'.1 c).2
  have ho : v < m v := (h.2.2 v).1.mp ((h'.2.2 v).1.mpr (hvc.trans_eq hv.symm))
  have ht : m v < c := by
    have hn := h.2.1 (m c) v hlt (by rw [(h.1 c).2]; exact hvc)
    rw [(h.1 c).2] at hn
    exact lt_of_le_of_ne (not_lt.mp hn) fun e =>
      hlt.ne ((congrArg m e.symm).trans (h.1 v).2)
  have he := ih (m v) ht ((h.2.2 (m v)).2.mpr (by rw [(h.1 v).2]; exact ho))
  exact ht.ne (m'.injective (he.symm.trans (h.1 v).2))

theorem uniq (h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T)
    (h' : IsPerfectMatching m' ∧ IsNoncrossing m' ∧ Corresponds m' T) : m = m' := by
  have close (c : Fin (2 * b)) : (∃ j, T.entry (1, j) = c) → m c = m' c := by
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      intro hc
      exact le_antisymm (closer_le h' h hc fun x hx hr => (ih x hx hr).symm)
        (closer_le h h' hc ih)
  apply Equiv.ext
  intro i
  rcases lt_or_gt_of_ne (h.1 i).1 with hi | hi
  · exact close i ((h.2.2 i).2.mpr hi)
  · have hc := close (m i) ((h.2.2 (m i)).2.mpr (by rw [(h.1 i).2]; exact hi))
    apply m'.injective
    rw [← hc, (h.1 i).2, (h'.1 i).2]

end

theorem exist : ∀ n, ∀ (s U : Finset (Fin N)), s.card = n → Ballot s U →
    ∃ m : Fin N → Fin N, NCMOn s m ∧ OpensOn s m U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s U hs hB
  obtain ⟨hUs, hpre, hcard⟩ := hB
  rcases (s \ U).eq_empty_or_nonempty with he | hcl
  · have hU0 : U = ∅ := by rw [he, card_empty] at hcard; exact card_eq_zero.1 hcard
    have hs0 : s = ∅ := by rw [hU0, sdiff_empty] at he; exact he
    subst hs0; subst hU0
    exact ⟨id, ⟨by simp, by simp⟩, by simp [OpensOn]⟩
  set c := (s \ U).min' hcl with hcdef
  have hcmem : c ∈ s ∧ c ∉ U := mem_sdiff.1 ((s \ U).min'_mem hcl)
  have hmin : ∀ x ∈ s, x ∉ U → c ≤ x := fun x hx hxU => min'_le _ _ (mem_sdiff.2 ⟨hx, hxU⟩)
  have hlow : (s.filter (· < c)).Nonempty := by
    have h1 := hpre c
    have h2 : 0 < ((s \ U).filter (· ≤ c)).card :=
      card_pos.2 ⟨c, mem_filter.2 ⟨mem_sdiff.2 hcmem, le_refl _⟩⟩
    obtain ⟨u, hu⟩ := card_pos.1 (lt_of_lt_of_le h2 h1)
    have hu' := mem_filter.1 hu
    refine ⟨u, mem_filter.2 ⟨hUs hu'.1, lt_of_le_of_ne hu'.2 ?_⟩⟩
    rintro rfl; exact hcmem.2 hu'.1
  set o := (s.filter (· < c)).max' hlow with hodef
  have homem : o ∈ s ∧ o < c := mem_filter.1 ((s.filter (· < c)).max'_mem hlow)
  have hmax : ∀ x ∈ s, x < c → x ≤ o := fun x hx hxc => le_max' _ _ (mem_filter.2 ⟨hx, hxc⟩)
  have hoU : o ∈ U := by
    by_contra h; exact absurd (hmin o homem.1 h) (not_le.2 homem.2)
  have hoc : o ≠ c := ne_of_lt homem.2
  have hsd : (s.erase o).erase c \ U.erase o = (s \ U).erase c := by
    ext x
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h3, fun h => h4 ⟨h2, h⟩⟩
    · rintro ⟨h1, h3, h4⟩
      exact ⟨⟨h1, fun h => h4 (h ▸ hoU), h3⟩, fun h => h4 h.2⟩
  have hB' : Ballot ((s.erase o).erase c) (U.erase o) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxo, hxU⟩ := mem_erase.1 hx
      exact mem_erase.2 ⟨fun h => hcmem.2 (h ▸ hxU), mem_erase.2 ⟨hxo, hUs hxU⟩⟩
    · intro k
      rw [hsd, filter_erase, filter_erase, card_erase_eq_ite, card_erase_eq_ite]
      have hk := hpre k
      split_ifs with h1 h2 h2
      · omega
      · exfalso
        have := (mem_filter.1 h1).2
        exact h2 (mem_filter.2 ⟨hoU, le_trans homem.2.le this⟩)
      · have h0 : ((s \ U).filter (· ≤ k)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx hxk
          have hx' := mem_sdiff.1 hx
          exact h1 (mem_filter.2 ⟨mem_sdiff.2 hcmem, le_trans (hmin x hx'.1 hx'.2) hxk⟩)
        omega
      · omega
    · rw [hsd, card_erase_of_mem hoU, card_erase_of_mem (mem_sdiff.2 hcmem), hcard]
  have hc1 : c ∈ s.erase o := mem_erase.2 ⟨hoc.symm, hcmem.1⟩
  have hs' : ((s.erase o).erase c).card < n := by
    rw [card_erase_of_mem hc1, card_erase_of_mem homem.1]
    have := card_pos.2 ⟨c, hcmem.1⟩
    omega
  obtain ⟨m', hm', hU'⟩ := ih _ hs' _ (U.erase o) rfl hB'
  have mem' : ∀ x, x ∈ (s.erase o).erase c ↔ x ≠ c ∧ x ≠ o ∧ x ∈ s := by
    intro x; simp only [mem_erase]
  let m : Fin N → Fin N := fun x => if x = o then c else if x = c then o else m' x
  have hmo : m o = c := by simp [m]
  have hmc : m c = o := by simp [m, hoc.symm]
  have hmx : ∀ x, x ≠ o → x ≠ c → m x = m' x := by
    intro x h1 h2; simp [m, h1, h2]
  have hm'x : ∀ x, x ≠ c → x ≠ o → x ∈ s → m' x ≠ c ∧ m' x ≠ o ∧ m' x ∈ s ∧ m' x ≠ x ∧
      m' (m' x) = x := by
    intro x h1 h2 h3
    have := hm'.1 x ((mem' x).2 ⟨h1, h2, h3⟩)
    exact ⟨((mem' _).1 this.1).1, ((mem' _).1 this.1).2.1, ((mem' _).1 this.1).2.2, this.2.1,
      this.2.2⟩
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [hmo, hmc]; exact ⟨hcmem.1, hoc.symm, rfl⟩
    by_cases hxc : x = c
    · subst hxc; rw [hmc, hmo]; exact ⟨homem.1, hoc, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hm'x x hxc hxo hx
    rw [hmx x hxo hxc, hmx _ a2 a1, a5]
    exact ⟨a3, a4, rfl⟩
  · intro a ha d hd had hdm hmm
    by_cases hao : a = o
    · subst hao; rw [hmo] at hdm
      exact absurd (hmax d hd hdm) (not_le.2 had)
    by_cases hac : a = c
    · subst hac; rw [hmc] at hdm
      exact absurd (lt_trans had hdm) (not_lt.2 homem.2.le)
    rw [hmx a hao hac] at hdm hmm
    obtain ⟨a1, a2, a3, _, _⟩ := hm'x a hac hao ha
    by_cases hdo : d = o
    · subst hdo; rw [hmo] at hmm
      exact absurd (hmax _ a3 hmm) (not_le.2 hdm)
    by_cases hdc : d = c
    · subst hdc; rw [hmc] at hmm
      exact absurd (lt_trans hdm hmm) (not_lt.2 homem.2.le)
    rw [hmx d hdo hdc] at hmm
    exact hm'.2 a ((mem' a).2 ⟨hac, hao, ha⟩) d ((mem' d).2 ⟨hdc, hdo, hd⟩) had hdm hmm
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [hmo]; exact ⟨fun _ => homem.2, fun _ => hoU⟩
    by_cases hxc : x = c
    · subst hxc; rw [hmc]
      exact ⟨fun h => absurd h hcmem.2, fun h => absurd h (not_lt.2 homem.2.le)⟩
    rw [hmx x hxo hxc, ← hU' x ((mem' x).2 ⟨hxc, hxo, hx⟩), mem_erase]
    exact ⟨fun h => ⟨hxo, h⟩, fun h => h.2⟩


open OMA.S_mo_301472 in
lemma rows {b : ℕ} (T : SYT b) (i : Fin (2 * b)) :
    (∃ j, T.entry (1, j) = i) ↔ ¬ ∃ j, T.entry (0, j) = i := by
  constructor
  · rintro ⟨j, hj⟩ ⟨j', hj'⟩
    have := T.entry.injective (hj.trans hj'.symm)
    simp at this
  · intro h
    obtain ⟨⟨r, j⟩, hp⟩ : ∃ p, T.entry.symm i = p := ⟨_, rfl⟩
    have hi : T.entry (r, j) = i := by rw [← hp]; simp
    fin_cases r
    · exact absurd ⟨j, hi⟩ h
    · exact ⟨j, hi⟩

/-- The smaller endpoints of a perfect matching satisfy the ballot condition. -/
lemma pm_ballot {b : ℕ} (m : Equiv.Perm (Fin (2 * b)))
    (hm : OMA.S_mo_301472.IsPerfectMatching m) :
    Ballot univ (univ.filter (fun i : Fin (2 * b) => i < m i)) := by
  have hcl : ∀ c, c ∉ univ.filter (fun i : Fin (2 * b) => i < m i) → m c < c := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, not_lt] at hc
    exact lt_of_le_of_ne hc (hm c).1
  have hop : ∀ c, m c < c → m c ∈ univ.filter (fun i : Fin (2 * b) => i < m i) := by
    intro c hc; simp only [mem_filter, mem_univ, true_and]; rw [(hm c).2]; exact hc
  refine ⟨subset_univ _, fun k => ?_, ?_⟩
  · apply card_le_card_of_injOn m
    · intro c hc
      have hc' := mem_filter.1 hc
      have h1 := hcl c (mem_sdiff.1 hc'.1).2
      exact mem_filter.2 ⟨hop c h1, le_trans h1.le hc'.2⟩
    · intro c _ c' _ h; exact m.injective h
  · apply le_antisymm
    · apply card_le_card_of_injOn m
      · intro c hc
        have hc' : c < m c := (mem_filter.1 hc).2
        refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_lt]
        rw [(hm c).2]; exact hc'.le
      · intro c _ c' _ h; exact m.injective h
    · apply card_le_card_of_injOn m
      · intro c hc
        exact hop c (hcl c (mem_sdiff.1 hc).2)
      · intro c _ c' _ h; exact m.injective h

open OMA.S_mo_301472 in
/-- Pair the two entries in each column. This perfect matching has
the first row as its openers, so the same ballot argument applies. -/
lemma syt_ballot {b : ℕ} (T : SYT b) :
    Ballot univ (univ.filter (fun i : Fin (2 * b) => ∃ j, T.entry (0, j) = i)) := by
  classical
  let m := (T.entry.symm.trans
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin b)))).trans T.entry
  have flip (r : Fin 2) (j : Fin b) :
      m (T.entry (r, j)) = T.entry (Equiv.swap 0 1 r, j) := by simp [m]
  have hm : IsPerfectMatching m := by
    intro i
    obtain ⟨⟨r, j⟩, rfl⟩ := T.entry.surjective i
    fin_cases r <;> simp [flip]
  have he : univ.filter (fun i => ∃ j, T.entry (0, j) = i) =
      univ.filter (fun i => i < m i) := by
    ext i
    obtain ⟨⟨r, j⟩, rfl⟩ := T.entry.surjective i
    fin_cases r <;> simp [flip, T.col_lt j, not_lt.mpr (T.col_lt j).le]
  rw [he]
  exact pm_ballot m hm

open OMA.S_mo_301472 in
/-- A ballot set is the first row of a tableau. -/
lemma ballot_syt {b : ℕ} (U : Finset (Fin (2 * b))) (hB : Ballot univ U) :
    ∃ T : SYT b, (∀ i, (∃ j, T.entry (0, j) = i) ↔ i ∈ U) ∧
      (∀ i, (∃ j, T.entry (1, j) = i) ↔ i ∉ U) := by
  classical
  obtain ⟨_, hpre, hcard⟩ := hB
  have h2 : (univ \ U).card = 2 * b - U.card := by rw [card_univ_sdiff, Fintype.card_fin]
  have h0 : U.card = b := by omega
  have h1 : (univ \ U).card = b := by omega
  set e0 := U.orderEmbOfFin h0
  set e1 := (univ \ U).orderEmbOfFin h1
  have r0 : ∀ i, (∃ j, e0 j = i) ↔ i ∈ U := by
    intro i
    change i ∈ Set.range (U.orderEmbOfFin h0) ↔ _
    simp [Finset.range_orderEmbOfFin]
  have r1 : ∀ i, (∃ j, e1 j = i) ↔ i ∉ U := by
    intro i
    change i ∈ Set.range ((univ \ U).orderEmbOfFin h1) ↔ _
    simp [Finset.range_orderEmbOfFin]
  let f : Fin 2 × Fin b → Fin (2 * b) := fun p => if p.1 = 0 then e0 p.2 else e1 p.2
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, by simp⟩
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨j, hj⟩ := (r0 i).2 hi
      exact ⟨(0, j), by simpa [f] using hj⟩
    · obtain ⟨j, hj⟩ := (r1 i).2 hi
      exact ⟨(1, j), by simpa [f] using hj⟩
  have hcol : ∀ j, e0 j < e1 j := by
    intro j
    by_contra hlt
    have hle : e1 j ≤ e0 j := not_lt.1 hlt
    have hk := hpre (e1 j)
    have hA : ((Iic j).map e1.toEmbedding) ⊆ (univ \ U).filter (· ≤ e1 j) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      refine mem_filter.2 ⟨(r1 _).1 ⟨i, rfl⟩ |> fun h => mem_sdiff.2 ⟨mem_univ _, h⟩, ?_⟩
      exact e1.monotone (mem_Iic.1 hi)
    have hB' : U.filter (· ≤ e1 j) ⊆ (Iio j).map e0.toEmbedding := by
      intro x hx
      obtain ⟨hxU, hxk⟩ := mem_filter.1 hx
      obtain ⟨i, rfl⟩ := (r0 x).2 hxU
      refine mem_map.2 ⟨i, mem_Iio.2 ?_, rfl⟩
      have h3 : e0 i < e0 j := by
        refine lt_of_le_of_ne (le_trans hxk hle) ?_
        intro h
        rw [h] at hxk
        have := le_antisymm hxk hle
        exact ((r1 _).1 ⟨j, this.symm⟩) ((r0 _).1 ⟨j, rfl⟩)
      exact e0.lt_iff_lt.1 h3
    have c1 := card_le_card hA
    have c2 := card_le_card hB'
    rw [card_map, Fin.card_Iic] at c1
    rw [card_map, Fin.card_Iio] at c2
    omega
  refine ⟨⟨Equiv.ofBijective f hbij, ?_, ?_⟩, ?_, ?_⟩
  · intro r j k hjk
    fin_cases r <;> simp [f, hjk]
  · intro j; simpa [f] using hcol j
  · intro i; simpa [f] using r0 i
  · intro i; simpa [f] using r1 i

open OMA.S_mo_301472 in
/-- A tableau is determined by the sets of entries of its rows. -/
lemma syt_ext {b : ℕ} (T T' : SYT b)
    (h0 : ∀ i, (∃ j, T.entry (0, j) = i) ↔ (∃ j, T'.entry (0, j) = i))
    (h1 : ∀ i, (∃ j, T.entry (1, j) = i) ↔ (∃ j, T'.entry (1, j) = i)) : T = T' := by
  have hrow : ∀ r : Fin 2, (fun j => T.entry (r, j)) = (fun j => T'.entry (r, j)) := by
    intro r
    have hm : StrictMono (fun j => T.entry (r, j)) := fun j k h => T.row_lt r j k h
    have hm' : StrictMono (fun j => T'.entry (r, j)) := fun j k h => T'.row_lt r j k h
    apply (hm.range_inj hm').1
    ext i
    simp only [Set.mem_range]
    fin_cases r
    · exact h0 i
    · exact h1 i
  have he : T.entry = T'.entry := by
    ext ⟨r, j⟩
    exact congrArg Fin.val (congrFun (hrow r) j)
  cases T; cases T'
  simp only at he
  subst he
  rfl

end OMA.P301472

open OMA.P301472 OMA.S_mo_301472

theorem OMA.solution : type_of% @OMA.S_mo_301472.main := by
  intro b
  classical
  constructor
  · intro m hpm hnc
    obtain ⟨T, hT0, hT1⟩ := ballot_syt _ (pm_ballot m hpm)
    have hc : Corresponds m T := by
      intro i
      refine ⟨by rw [hT0]; simp, ?_⟩
      rw [hT1]
      simp only [mem_filter, mem_univ, true_and, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hpm i).1, fun h => h.le⟩
    refine ⟨T, hc, fun T' hT' => syt_ext T' T (fun i => ?_) (fun i => ?_)⟩
    · rw [(hT' i).1, (hc i).1]
    · rw [(hT' i).2, (hc i).2]
  · intro T
    obtain ⟨m0, hm0, hU0⟩ := exist _ univ _ rfl (syt_ballot T)
    have hinv : ∀ x, m0 (m0 x) = x := fun x => (hm0.1 x (mem_univ x)).2.2
    let m : Equiv.Perm (Fin (2 * b)) := ⟨m0, m0, hinv, hinv⟩
    have hU : ∀ i, (∃ j, T.entry (0, j) = i) ↔ i < m i := by
      intro i
      have := hU0 i (mem_univ i)
      simp only [mem_filter, mem_univ, true_and] at this
      exact this
    have hpm : IsPerfectMatching m := fun i => ⟨(hm0.1 i (mem_univ i)).2.1, hinv i⟩
    have h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T := by
      refine ⟨hpm, fun a c h1 h2 => hm0.2 a (mem_univ _) c (mem_univ _) h1 h2, fun i => ⟨hU i, ?_⟩⟩
      rw [rows T i, hU i, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hpm i).1, fun h => h.le⟩
    exact ⟨m, h, fun _ h' => uniq h' h⟩
