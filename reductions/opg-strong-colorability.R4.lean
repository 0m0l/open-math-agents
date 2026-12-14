import OMAStatements.S_opg_strong_colorability

/-!
Minimize the external edge relation while keeping the partition fixed.
Every remaining edge can then be made the sole conflict. In any such
coloring, at either endpoint, a failed block matching forces a rectangle
of rows and forbidden colors. The deficiency is exactly one, since only
the conflicted row is currently wrong. If no rectangle has more than
D+1 rows, the entire nonisolated graph is regular and the rows in each
rectangle see identical rainbow neighborhoods.

There is a second constraint on these colorings. For each other color,
the external edges between that color and the conflict color connect
the two endpoint blocks after contracting blocks. We use the equivalent
cut formulation, proved by switching on one side of the cut.
-/

namespace OMA.R_opg_strong_colorability_R4

open Finset OMA.S_opg_strong_colorability

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

private noncomputable def nbr (R : V → V → Prop) (v : V) : Finset V := by
  classical
  exact univ.filter (R v)

omit [DecidableEq V] in
private lemma mem_nbr {v w : V} : w ∈ nbr R v ↔ R v w := by
  classical
  simp [nbr]

private def Base (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  (∀ z, (univ.filter fun v => p v = z).card ≤ 2 * D) ∧
  (∀ u v, R u v → R v u) ∧ (∀ u v, R u v → p u ≠ p v) ∧
  ∀ v, (nbr R v).card ≤ D

private def Blocks (p : V → V) (c : V → Fin (2 * D)) : Prop :=
  ∀ u v, p u = p v → c u = c v → u = v

private def Good (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  ∃ c : V → Fin (2 * D), Blocks p c ∧ ∀ u v, R u v → c u ≠ c v

private def Defect (p : V → V) (R : V → V → Prop) (x y : V) (c : V → Fin (2 * D)) : Prop :=
  Blocks p c ∧ c x = c y ∧
    ∀ u v, R u v → c u = c v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)

private def Linked (p : V → V) (R : V → V → Prop) (x y : V) (c : V → Fin (2 * D)) : Prop :=
  ∀ b, b ≠ c x → ∀ A : Set V, p x ∈ A → p y ∉ A →
    ∃ u v, p u ∈ A ∧ p v ∉ A ∧ R u v ∧
      ((c u = c x ∧ c v = b) ∨ (c u = b ∧ c v = c x))

private def Frame (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  Base D p R ∧ (∃ x y, R x y) ∧
  (∀ x y, R x y → ∃ c : V → Fin (2 * D), Defect p R x y c) ∧
  ∀ x y, R x y → ∀ c : V → Fin (2 * D), Defect p R x y c → Linked p R x y c

private def Rectangle (p : V → V) (R : V → V → Prop) (x : V) (c : V → Fin (2 * D))
    (S : Finset V) (T : Finset (Fin (2 * D))) : Prop :=
  x ∈ S ∧ c x ∈ T ∧ S.card + T.card = 2 * D + 1 ∧
  (∀ u ∈ S, p u = p x ∧ T ⊆ (nbr R u).image c) ∧
  (S.erase x).image c = Tᶜ

private lemma empty_good (h : ∀ z, (univ.filter fun v => p v = z).card ≤ 2 * D)
    (he : ∀ u v, ¬ R u v) : Good D p R := by
  let B := fun z => univ.filter fun v => p v = z
  have emb (z : V) : Nonempty (↥(B z) ↪ Fin (2 * D)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact h z)
  let f := fun z => Classical.choice (emb z)
  let a (v : V) : ↥(B (p v)) := ⟨v, by simp [B]⟩
  refine ⟨fun v => f (p v) (a v), ?_, fun u v huv => (he u v huv).elim⟩
  intro u v hp hc
  have aux (z : V) (hu : p u = z) (hv : p v = z)
      (eq : f z ⟨u, by simp [B, hu]⟩ = f z ⟨v, by simp [B, hv]⟩) : u = v :=
    congrArg Subtype.val ((f z).injective eq)
  apply aux (p v) hp rfl
  have eq (z : V) (hz : p u = z) : f z ⟨u, by simp [B, hz]⟩ = f (p u) (a u) := by
    subst z
    rfl
  exact (eq _ hp).trans hc

private lemma minimize (base : Base D p R) (bad : ¬ Good D p R) :
    ∃ Q, Base D p Q ∧ ¬ Good D p Q ∧ (∃ x y, Q x y) ∧
      ∀ x y, Q x y → ∃ c : V → Fin (2 * D), Defect p Q x y c := by
  classical
  let F := {Q : V → V → Prop | Base D p Q ∧ ¬ Good D p Q}
  obtain ⟨Q, ⟨bq, nq⟩, hmin⟩ := (Set.toFinite F).exists_minimal ⟨R, base, bad⟩
  have ne : ∃ x y, Q x y := by
    by_contra! hn
    exact nq (empty_good bq.1 hn)
  refine ⟨Q, bq, nq, ne, ?_⟩
  intro x y xy
  let L := fun u v => Q u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  have bl : Base D p L := by
    refine ⟨bq.1, ?_, fun u v h => bq.2.2.1 u v h.1, ?_⟩
    · intro u v h
      exact ⟨bq.2.1 u v h.1, fun e => h.2 (by tauto)⟩
    · intro v
      exact (card_le_card (show nbr L v ⊆ nbr Q v from
        fun w hw => mem_nbr.mpr (mem_nbr.mp hw).1)).trans (bq.2.2.2 v)
  have gl : Good D p L := by
    by_contra hn
    have le : Q ≤ L := hmin (show L ∈ F from ⟨bl, hn⟩) (fun _ _ h => h.1)
    exact (le x y xy).2 (.inl ⟨rfl, rfl⟩)
  obtain ⟨c, bc, lc⟩ := gl
  have only : ∀ u v, Q u v → c u = c v → (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u v huv eq
    exact of_not_not fun hn => lc u v ⟨huv, hn⟩ eq
  refine ⟨c, bc, ?_, only⟩
  by_contra hn
  apply nq
  refine ⟨c, bc, ?_⟩
  intro u v huv eq
  rcases only u v huv eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn eq
  · exact hn eq.symm

private lemma switch_cut (base : Base D p R) (bad : ¬ Good D p R)
    {c : V → Fin (2 * D)} (h : Defect p R x y c) : Linked p R x y c := by
  classical
  intro b _ A hx hy
  by_contra! none
  let σ := Equiv.swap (c x) b
  let f (v : V) := if p v ∈ A then σ (c v) else c v
  have cross (u v : V) (hu : p u ∈ A) (hv : p v ∉ A) (e : R u v)
      (eq : f u = f v) : False := by
    have he : σ (c u) = c v := by simpa [f, hu, hv] using eq
    by_cases ha : c u = c x
    · have h' : b = c v := by simpa [σ, ha] using he
      exact (none u v hu hv e).1 ha h'.symm
    by_cases hd : c u = b
    · have h' : c x = c v := by simpa [σ, hd] using he
      exact (none u v hu hv e).2 hd h'.symm
    have hc : c u = c v := (Equiv.swap_apply_of_ne_of_ne ha hd).symm.trans he
    rcases h.2.2 u v e hc with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ha rfl
    · exact ha hc
  apply bad
  refine ⟨f, ?_, ?_⟩
  · intro u v hp eq
    apply h.1 u v hp
    by_cases hv : p v ∈ A
    · apply σ.injective
      simpa [f, hp, hv] using eq
    · simpa [f, hp, hv] using eq
  intro u v e eq
  have same (hc : c u = c v) (he : p u ∈ A ↔ p v ∈ A) : False := by
    rcases h.2.2 u v e hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (he.mp hx)
    · exact hy (he.mpr hx)
  by_cases hu : p u ∈ A <;> by_cases hv : p v ∈ A
  · exact same (σ.injective (by simpa [f, hu, hv] using eq)) (iff_of_true hu hv)
  · exact cross u v hu hv e eq
  · exact cross v u hv hu (base.2.1 u v e) eq.symm
  · exact same (by simpa [f, hu, hv] using eq) (iff_of_false hu hv)

private lemma hall_block (base : Base D p R) (bad : ¬ Good D p R)
    {c : V → Fin (2 * D)} (h : Defect p R x y c) :
    ∃ S : Finset V, ∃ T : Finset (Fin (2 * D)), 2 * D < S.card + T.card ∧
      (∀ u ∈ S, p u = p x ∧ T ⊆ (nbr R u).image c) := by
  classical
  let B := univ.filter fun u => p u = p x
  let L := fun u : ↥B => ((nbr R u.val).image c)ᶜ
  have fail : ¬ ∀ s : Finset ↥B, s.card ≤ (s.biUnion L).card := by
    intro hall
    obtain ⟨f, fi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    let g (u : V) := if hu : u ∈ B then f ⟨u, hu⟩ else c u
    have cross (u v : V) (hu : u ∈ B) (hv : v ∉ B) (e : R u v)
        (eq : g u = g v) : False := by
      have he : f ⟨u, hu⟩ = c v := by simpa [g, hu, hv] using eq
      exact mem_compl.mp (hf ⟨u, hu⟩) (mem_image.mpr ⟨v, mem_nbr.mpr e, he.symm⟩)
    apply bad
    refine ⟨g, ?_, ?_⟩
    · intro u v hp eq
      have iffB : u ∈ B ↔ v ∈ B := by simp [B, hp]
      by_cases hu : u ∈ B
      · have hv := iffB.mp hu
        exact congrArg Subtype.val (fi (show f ⟨u, hu⟩ = f ⟨v, hv⟩ by simpa [g, hu, hv] using eq))
      · have hv := mt iffB.mpr hu
        exact h.1 u v hp (by simpa [g, hu, hv] using eq)
    intro u v e eq
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · exact base.2.2.1 u v e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    · exact cross u v hu hv e eq
    · exact cross v u hv hu (base.2.1 u v e) eq.symm
    · have hc : c u = c v := by simpa [g, hu, hv] using eq
      rcases h.2.2 u v e hc with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu (by simp [B])
      · exact hv (by simp [B])
  push Not at fail
  obtain ⟨s, hs⟩ := fail
  let i : ↥B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s.map i, (s.biUnion L)ᶜ, ?_, ?_⟩
  · rw [card_map, card_compl, Fintype.card_fin]
    omega
  intro u hu
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
  refine ⟨(mem_filter.mp z.2).2, ?_⟩
  intro a ha
  by_contra hn
  exact mem_compl.mp ha (mem_biUnion.mpr ⟨z, hz, mem_compl.mpr hn⟩)

private lemma forced (base : Base D p R) (bad : ¬ Good D p R)
    (xy : R x y) {c : V → Fin (2 * D)} (h : Defect p R x y c) :
    ∃ S T, Rectangle p R x c S T ∧ D + 1 ≤ S.card := by
  obtain ⟨S, T, large, row⟩ := hall_block base bad h
  have sub : (S.erase x).image c ⊆ Tᶜ := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨ne, us⟩ := mem_erase.mp hu
    apply mem_compl.mpr
    intro ht
    obtain ⟨v, hv, eq⟩ := mem_image.mp ((row u us).2 ht)
    rcases h.2.2 u v (mem_nbr.mp hv) eq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ne rfl
    · exact base.2.2.1 x u xy (row u us).1.symm
  have inj : Set.InjOn c (S : Set V) :=
    fun u hu v hv => h.1 u v ((row u hu).1.trans (row v hv).1.symm)
  have card : ((S.erase x).image c).card = (S.erase x).card :=
    card_image_iff.mpr (inj.mono (show (↑(S.erase x) : Set V) ⊆ ↑S from
      fun _ hu => (mem_erase.mp hu).2))
  have le := card_le_card sub
  rw [card, card_compl, Fintype.card_fin] at le
  have tbound := card_le_univ T
  rw [Fintype.card_fin] at tbound
  have xs : x ∈ S := by
    by_contra nx
    rw [erase_eq_of_notMem nx] at le
    omega
  rw [card_erase_of_mem xs] at le
  have exactSet : (S.erase x).image c = Tᶜ := by
    apply eq_of_subset_of_card_le sub
    rw [card, card_erase_of_mem xs, card_compl, Fintype.card_fin]
    omega
  have ax : c x ∈ T := by
    by_contra hn
    obtain ⟨u, hu, eq⟩ := mem_image.mp (exactSet.symm ▸
      (show c x ∈ Tᶜ from mem_compl.mpr hn) : c x ∈ (S.erase x).image c)
    exact (mem_erase.mp hu).1 (inj (mem_erase.mp hu).2 xs eq)
  have td : T.card ≤ D :=
    (card_le_card (row x xs).2).trans (card_image_le.trans (base.2.2.2 x))
  exact ⟨S, T, ⟨xs, ax, by omega, row, exactSet⟩, by omega⟩

/-- An edge with a wide obstruction on one side and a simultaneous
obstruction in the opposite block, in the same coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 1 ≤ D →
    ∀ (p : V → V) (R : V → V → Prop), Frame D p R →
    ∀ x y, R x y → ∀ c : V → Fin (2 * D), Defect p R x y c →
    ∀ S T U W, Rectangle p R x c S T → Rectangle p R y c U W →
      D + 2 ≤ S.card → D + 1 ≤ U.card → Good D p R

/-- Regular support with identical rainbow neighborhoods on a set of
D+1 rows at every possible endpoint of a sole conflict. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 1 ≤ D →
    ∀ (p : V → V) (R : V → V → Prop), Frame D p R →
    (∀ x y, R x y → (nbr R x).card = D) →
    (∀ x y, R x y → ∀ c : V → Fin (2 * D), Defect p R x y c →
      ∃ S T, Rectangle p R x c S T ∧ S.card = D + 1 ∧ T.card = D ∧
        ∀ u ∈ S, (nbr R u).image c = T ∧ Set.InjOn c (nbr R u)) →
    Good D p R

theorem finish (wide : H1) (regular : H2) (hd : 1 ≤ D)
    (base : Base D p R) : Good D p R := by
  classical
  by_contra hn
  obtain ⟨Q, b, bad, ne, crit⟩ := minimize base hn
  have frame : Frame D p Q :=
    ⟨b, ne, crit, fun _ _ _ _ h => switch_cut b bad h⟩
  have tight (u v : V) (uv : Q u v) (c : V → Fin (2 * D)) (h : Defect p Q u v c) :
      ∃ S T, Rectangle p Q u c S T ∧ S.card = D + 1 ∧ T.card = D ∧
        ∀ w ∈ S, (nbr Q w).image c = T ∧ Set.InjOn c (nbr Q w) := by
    obtain ⟨S, T, rect, lower⟩ := forced b bad uv h
    have upper : S.card < D + 2 := by
      by_contra! ge
      have rev : Defect p Q v u c :=
        ⟨h.1, h.2.1.symm, fun a d e eq => (h.2.2 a d e eq).symm⟩
      obtain ⟨U, W, opp, hU⟩ := forced b bad (b.2.1 u v uv) rev
      exact bad (wide V D hd p Q frame u v uv c h S T U W rect opp ge hU)
    have sum := rect.2.2.1
    have t : T.card = D := by omega
    refine ⟨S, T, rect, by omega, t, ?_⟩
    intro w hw
    have sub := (rect.2.2.2.1 w hw).2
    have deg := b.2.2.2 w
    have eq := eq_of_subset_of_card_le sub (card_image_le.trans (deg.trans t.ge))
    refine ⟨eq.symm, card_image_iff.mp ?_⟩
    exact le_antisymm card_image_le (by rw [← eq, t]; exact deg)
  apply bad
  apply regular V D hd p Q frame _ tight
  intro u v uv
  obtain ⟨c, h⟩ := crit u v uv
  obtain ⟨S, T, rect, _, t, rows⟩ := tight u v uv c h
  rw [← card_image_iff.mpr (rows u rect.1).2, (rows u rect.1).1, t]

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_colorability.main := by
  classical
  intro h1 h2 V _ _ G _ hd p hp
  let R := fun u v => G.Adj u v ∧ p u ≠ p v
  have base : Base G.maxDegree p R := by
    refine ⟨hp, fun _ _ h => ⟨h.1.symm, h.2.symm⟩, fun _ _ h => h.2, ?_⟩
    intro v
    have sub : nbr R v ⊆ G.neighborFinset v :=
      fun w hw => (G.mem_neighborFinset v w).mpr (mem_nbr.mp hw).1
    exact (card_le_card sub).trans (G.degree_le_maxDegree v)
  obtain ⟨c, block, ext⟩ := finish h1 h2 hd base
  refine ⟨c, ?_, fun u v e ne eq => ne (block u v e eq)⟩
  intro u v adj eq
  by_cases e : p u = p v
  · exact adj.ne (block u v e eq)
  · exact ext u v ⟨adj, e⟩ eq

end OMA.R_opg_strong_colorability_R4
