import OMAReductions.R_opg_adams_conjecture_R3

/-!
# Arc-Connectivity Split of Ádám's Conjecture (`λ ≥ 4`)

For every non-transitive tournament on `Fin n` of arc-connectivity at least `k`, we unconditionally
establish:
- every vertex has out-degree at least `k` and in-degree at least `k`, and
- the tournament has at least `2 * k + 1` vertices.

Applying this to `opg-adams-conjecture.R3.H2` (`k = 4`) splits the open regime into:
- `H1`: exact arc-connectivity `4` (with `9 ≤ n` and `δ⁺, δ⁻ ≥ 4`), and
- `H2`: arc-connectivity at least `5` (with `11 ≤ n` and `δ⁺, δ⁻ ≥ 5`).
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1

open Classical
open OMA.S_opg_adams_conjecture (cycles reverse)

private lemma two_le_of_not_transitive {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i)
    (hnt : ¬ ∀ x y z, adj x y → adj y z → adj x z) : 2 ≤ n := by
  by_contra hlt
  apply hnt
  intro x y _ hxy _
  have hEq : x = y := Fin.ext (by omega)
  exact absurd (hEq ▸ hxy) (hirr x)

private lemma out_deg_ge_of_cut {n k : ℕ} (adj : Fin n → Fin n → Prop) (hn2 : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      k ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard)
    (v : Fin n) : k ≤ (Finset.univ.filter (fun w => adj v w)).card := by
  have hne : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h1 := hcut {v} (Finset.singleton_nonempty v) hne
  let T : Finset (Fin n × Fin n) := (Finset.univ.filter (fun w => adj v w)).image (fun w => (v, w))
  have hsub : {p : Fin n × Fin n | p.1 ∈ ({v} : Finset (Fin n)) ∧ p.2 ∉ ({v} : Finset (Fin n)) ∧
      adj p.1 p.2} ⊆ (T : Set (Fin n × Fin n)) := by
    rintro ⟨a, b⟩ ⟨ha, _, hab⟩
    simp only [Finset.mem_singleton] at ha
    subst ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
  have hle : {p : Fin n × Fin n | p.1 ∈ ({v} : Finset (Fin n)) ∧ p.2 ∉ ({v} : Finset (Fin n)) ∧
      adj p.1 p.2}.ncard ≤ T.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub T.finite_toSet
  exact le_trans h1 (le_trans hle Finset.card_image_le)

private lemma in_deg_ge_of_cut {n k : ℕ} (adj : Fin n → Fin n → Prop) (hn2 : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      k ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard)
    (v : Fin n) : k ≤ (Finset.univ.filter (fun u => adj u v)).card := by
  have hne_s : (Finset.univ.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  have hne_u : Finset.univ.erase v ≠ Finset.univ := by
    intro heq
    have hv : v ∈ Finset.univ.erase v := by rw [heq]; exact Finset.mem_univ v
    exact (Finset.notMem_erase v Finset.univ) hv
  have h1 := hcut (Finset.univ.erase v) hne_s hne_u
  let T : Finset (Fin n × Fin n) := (Finset.univ.filter (fun u => adj u v)).image (fun u => (u, v))
  have hsub : {p : Fin n × Fin n | p.1 ∈ Finset.univ.erase v ∧ p.2 ∉ Finset.univ.erase v ∧
      adj p.1 p.2} ⊆ (T : Set (Fin n × Fin n)) := by
    rintro ⟨a, b⟩ ⟨_, hb, hab⟩
    have hbv : b = v := by
      by_contra hne
      exact hb (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
    subst hbv
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
  have hle : {p : Fin n × Fin n | p.1 ∈ Finset.univ.erase v ∧ p.2 ∉ Finset.univ.erase v ∧
      adj p.1 p.2}.ncard ≤ T.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub T.finite_toSet
  exact le_trans h1 (le_trans hle Finset.card_image_le)

private lemma card_ge_two_mul_add_one {n k : ℕ} (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htourn : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hn2 : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      k ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) :
    2 * k + 1 ≤ n := by
  let v : Fin n := ⟨0, by omega⟩
  let O : Finset (Fin n) := Finset.univ.filter (fun w => adj v w)
  let I : Finset (Fin n) := Finset.univ.filter (fun u => adj u v)
  have hO : k ≤ O.card := out_deg_ge_of_cut adj hn2 hcut v
  have hI : k ≤ I.card := in_deg_ge_of_cut adj hn2 hcut v
  have hdisj : Disjoint O I := by
    rw [Finset.disjoint_left]
    intro w hwO hwI
    have hvw : adj v w := (Finset.mem_filter.mp hwO).2
    have hwv : adj w v := (Finset.mem_filter.mp hwI).2
    have hne : v ≠ w := fun h => hirr v (h ▸ hvw)
    exact ((htourn v w hne).mp hvw) hwv
  have hv_not : v ∉ O ∪ I := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hirr v (Finset.mem_filter.mp h).2
    · exact hirr v (Finset.mem_filter.mp h).2
  have hle : (insert v (O ∪ I)).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Exact arc-connectivity `4` (with `9 ≤ n` and every vertex having in-degree and out-degree `≥ 4`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 4 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      4 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard = 4) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Arc-connectivity at least `5` (with `11 ≤ n` and every vertex having in-degree and out-degree `≥ 5`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 11 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 5 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      5 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      5 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3.H2 := by
  intro h1 h2 n adj hirr htourn hnt hcut4
  have hn2 : 2 ≤ n := two_le_of_not_transitive adj hirr hnt
  by_cases hex4 : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard = 4
  · have hn9 : 9 ≤ n := card_ge_two_mul_add_one adj hirr htourn hn2 hcut4
    have hdeg4 : ∀ v : Fin n, 4 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
        4 ≤ (Finset.univ.filter (fun u => adj u v)).card := fun v =>
      ⟨out_deg_ge_of_cut adj hn2 hcut4 v, in_deg_ge_of_cut adj hn2 hcut4 v⟩
    exact h1 n hn9 adj hirr htourn hnt hdeg4 hcut4 hex4
  · push Not at hex4
    have hcut5 : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        5 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard := by
      intro S hSne hSuniv
      have h4 := hcut4 S hSne hSuniv
      have hne4 := hex4 S hSne hSuniv
      omega
    have hn11 : 11 ≤ n := card_ge_two_mul_add_one adj hirr htourn hn2 hcut5
    have hdeg5 : ∀ v : Fin n, 5 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
        5 ≤ (Finset.univ.filter (fun u => adj u v)).card := fun v =>
      ⟨out_deg_ge_of_cut adj hn2 hcut5 v, in_deg_ge_of_cut adj hn2 hcut5 v⟩
    exact h2 n hn11 adj hirr htourn hnt hdeg5 hcut5

end OMA.R_opg_adams_conjecture_R3_H2_R1
