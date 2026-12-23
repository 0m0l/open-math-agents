import OMAStatements.S_oeis_a294224
import Mathlib

namespace OMA.A294224Proof

open OMA.S_oeis_a294224

theorem move_card {K L : Mesh} (h : Move K L) :
    K.edges.card + 3 * L.vertices.card = L.edges.card + 3 * K.vertices.card := by
  cases h with
  | split f z hf h3 hv hz fresh =>
    have hzf : z ∉ f := fun hm => hz (hv hm)
    have hsp : (spokes f z).card = 3 := by
      unfold spokes
      rw [Finset.card_image_of_injOn, h3]
      intro x hx y hy hxy
      have hx' : x ≠ z := fun e => hzf (e ▸ hx)
      have hm : x ∈ ({z, y} : Finset ℕ) := by
        have : x ∈ ({z, x} : Finset ℕ) := by simp
        simpa [hxy] using this
      simp at hm
      rcases hm with hm | hm
      · exact absurd hm hx'
      · exact hm
    have hE : (K.edges ∪ spokes f z).card = K.edges.card + 3 := by
      rw [Finset.card_union_of_disjoint fresh, hsp]
    have hV : (insert z K.vertices).card = K.vertices.card + 1 :=
      Finset.card_insert_of_notMem hz
    simp only [splitFace]
    rw [hE, hV]
    ring
  | flip d e hd he hs ht disj adjacent =>
    have hne : e ∉ K.edges.erase d := fun hm => he (Finset.mem_of_mem_erase hm)
    have hE : (insert e (K.edges.erase d)).card = K.edges.card := by
      rw [Finset.card_insert_of_notMem hne, Finset.card_erase_of_mem hd]
      have : 0 < K.edges.card := Finset.card_pos.mpr ⟨d, hd⟩
      omega
    simp only [flipEdge]
    rw [hE]

theorem sphere_card {K : Mesh} (h : Sphere K) : K.edges.card + 6 = 3 * K.vertices.card := by
  induction h with
  | tetra v hv =>
    simp only [tetrahedron]
    rw [Finset.card_powersetCard, hv]
    decide
  | forward h step ih =>
    have := move_card step
    omega
  | backward h step valid ih =>
    have := move_card step
    omega

theorem construct (m : ℕ) (hm : 4 ≤ m) :
    ∃ K : Mesh, Sphere K ∧ K.vertices = Finset.range m ∧
      K.edges ⊆ (Finset.range m).powersetCard 2 ∧ ({0, 1, m - 1} : Finset ℕ) ∈ K.faces := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨tetrahedron (Finset.range 4), Sphere.tetra _ (by simp), rfl, ?_, ?_⟩
    · simp [tetrahedron]
    · simp only [tetrahedron]
      decide
  | succ m hm ih =>
    obtain ⟨K, hK, hV, hE, hF⟩ := ih
    have h3 : ({0, 1, m - 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have hv : ({0, 1, m - 1} : Finset ℕ) ⊆ K.vertices := by
      rw [hV]
      intro x hx
      simp at hx
      simp
      omega
    have hz : m ∉ K.vertices := by simp [hV]
    have fresh : Disjoint K.edges (spokes {0, 1, m - 1} m) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have h1 := hE ha
      unfold spokes at hb
      rw [Finset.mem_image] at hb
      obtain ⟨x, _, rfl⟩ := hb
      rw [Finset.mem_powersetCard] at h1
      have : m ∈ Finset.range m := h1.1 (by simp)
      simp at this
    refine ⟨splitFace K {0, 1, m - 1} m, Sphere.forward hK (Move.split K _ m hF h3 hv hz fresh),
      ?_, ?_, ?_⟩
    · simp only [splitFace]
      rw [hV, Finset.range_add_one]
    · simp only [splitFace]
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · have h1 := hE ha
        rw [Finset.mem_powersetCard] at h1 ⊢
        refine ⟨fun x hx => ?_, h1.2⟩
        have := h1.1 hx
        simp at this ⊢
        omega
      · unfold spokes at ha
        rw [Finset.mem_image] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        simp at hx
        rw [Finset.mem_powersetCard]
        constructor
        · intro y hy
          simp at hy ⊢
          omega
        · rw [Finset.card_pair]
          omega
    · simp only [splitFace]
      apply Finset.mem_union_right
      unfold cone
      rw [Finset.mem_image]
      refine ⟨{0, 1}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp at hx ⊢
          omega
        · decide
      · ext x
        simp
        omega

theorem arith (j : ℕ) : (j + 4).choose 2 - (3 * (j + 4) - 6) = j * (j + 1) / 2 := by
  rw [Nat.choose_two_right]
  have h1 : (j + 4) * (j + 4 - 1) = j * (j + 1) + 2 * (3 * j + 6) := by
    have : j + 4 - 1 = j + 3 := by omega
    rw [this]
    ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  omega

theorem solution_main : ∀ n : ℕ, 3 < n →
    IsGreatest {len : ℕ | ∃ g ⊆ (Finset.range n).powersetCard 2,
      ∃ k, IsLeast (deletionCounts (Finset.range n) g) k ∧ len = k + 1}
      (1 + (n - 4) * ((n - 4) + 1) / 2) := by
  intro n hn
  obtain ⟨T, hT, hTV, hTE, -⟩ := construct n (by omega)
  have hTc : T.edges.card + 6 = 3 * n := by
    have := sphere_card hT
    rw [hTV, Finset.card_range] at this
    exact this
  set A := (Finset.range n).powersetCard 2 with hA
  have hAc : A.card = n.choose 2 := by
    rw [hA, Finset.card_powersetCard, Finset.card_range]
  have hplanar : ∀ e, planar (Finset.range n) e → e.card ≤ T.edges.card := by
    rintro e ⟨K, hK, hKV, heK⟩
    have h1 := sphere_card hK
    rw [hKV, Finset.card_range] at h1
    have := Finset.card_le_card heK
    omega
  have hD : A.card - T.edges.card = (n - 4) * ((n - 4) + 1) / 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    have : T.edges.card = 3 * (j + 4) - 6 := by omega
    rw [hAc, this, arith]
    simp
  have hTA : (A \ T.edges).card = A.card - T.edges.card := Finset.card_sdiff_of_subset hTE
  constructor
  · refine ⟨A, subset_rfl, (A \ T.edges).card, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨T.edges, hTE, ⟨T, hT, hTV, subset_rfl⟩, rfl⟩
    · rintro s ⟨e, heA, hep, rfl⟩
      rw [Finset.card_sdiff_of_subset heA, hTA]
      have := hplanar e hep
      omega
    · rw [hTA, hD]
      ring
  · rintro len ⟨g, hg, k, hk, rfl⟩
    have hmem : (g \ (g ∩ T.edges)).card ∈ deletionCounts (Finset.range n) g :=
      ⟨g ∩ T.edges, Finset.inter_subset_left,
        ⟨T, hT, hTV, Finset.inter_subset_right⟩, rfl⟩
    have h1 := hk.2 hmem
    have h2 : g \ (g ∩ T.edges) ⊆ A \ T.edges := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hx ⊢
      exact ⟨hg hx.1, fun h => hx.2 hx.1 h⟩
    have h3 := Finset.card_le_card h2
    rw [hTA, hD] at h3
    omega

end OMA.A294224Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294224.main := OMA.A294224Proof.solution_main
