import OMAStatements.S_mo_338378

open OMA.S_mo_338378

namespace PlaneWitness

private def ringAt (k : ℕ) : List ℕ :=
  if k < 4 then [[1, 44, 3, 43, 2, 42], [0, 42, 2, 45, 4, 46, 3, 44],
    [1, 42, 0, 43, 3, 47, 5, 48, 4, 45], [2, 43, 0, 44, 1, 46, 4, 49, 6, 50, 5, 47]].getD k []
  else if k < 38 then
    [2 * k + 38, k - 3, 2 * k + 37, k - 2, 2 * k + 40, k + 1, 2 * k + 43, k + 3, 2 * k + 44,
      k + 2, 2 * k + 41, k - 1]
  else if k < 45 then [[114, 35, 113, 36, 116, 39, 119, 41, 121, 40, 117, 37],
    [116, 36, 115, 37, 118, 40, 120, 41, 119, 38], [118, 37, 117, 38, 121, 41, 120, 39],
    [40, 121, 38, 119, 39, 120], [2, 1, 0], [3, 2, 0], [3, 0, 1]].getD (k - 38) []
  else if k < 120 then
    (if k % 2 = 1 then [(k - 45) / 2 + 4, (k - 45) / 2 + 1, (k - 45) / 2 + 2]
      else [(k - 45) / 2 + 3, (k - 45) / 2 + 1, (k - 45) / 2 + 4])
  else if k < 122 then [[41, 39, 40], [41, 40, 38]].getD (k - 120) [] else []

private def good := Finset.Icc 49 114
private def bad : Finset Edge := ([(0, 42), (0, 43), (0, 44), (1, 42), (1, 44), (1, 45), (1, 46), (2, 42), (2, 43), (2, 45), (2, 47), (2, 48), (39, 115), (39, 116), (39, 118), (39, 119), (39, 120), (40, 117), (40, 118), (40, 120), (40, 121), (41, 119), (41, 120), (41, 121)] : List Edge).toFinset
private def deficit (e : Edge) : ℕ := 14 - ((ringAt e.1).length + (ringAt e.2).length)
private def penalty (e : Edge) : ℕ := if e ∈ bad then deficit e else 0

end PlaneWitness

open PlaneWitness

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem local_stars : ∀ u ∈ Finset.range 122,
    (ringAt u).Nodup ∧ u ∉ ringAt u ∧ 3 ≤ (ringAt u).length ∧
    ∀ v ∈ ringAt u, v < 122 ∧ u ∈ ringAt v ∧
      turn ringAt v (turn ringAt u v) = u ∧ turn ringAt (turn ringAt u v) u = v := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem connected_ranks : ∀ u ∈ Finset.range 122, u ≠ 0 →
    ∃ v ∈ ringAt u, v < u := by decide +kernel

set_option maxRecDepth 12000 in
private theorem euler : (∑ u ∈ Finset.range 122, (ringAt u).length) + 12 = 6 * 122 := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem local_charges : ∀ u ∈ Finset.range 122, ∀ v ∈ ringAt u, u < v →
    u ∉ good ∧ 14 + (if v ∈ good then 1 else 0) ≤
      (ringAt u).length + (ringAt v).length + penalty (u,v) := by decide +kernel

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338378.main) := by
  intro h
  have hs : sphereTriangulation 122 ringAt :=
    ⟨by decide, local_stars, ⟨id, connected_ranks⟩, euler⟩
  have hp : planar 122 ringAt := ⟨122, le_rfl, ringAt, hs, fun _ _ _ hv => hv⟩
  obtain ⟨C, hCE, hcover, hcost⟩ := h 122 ringAt hp (by
    intro u hu
    obtain ⟨hn, _, hd, hnb⟩ := local_stars u hu
    exact ⟨hn, hd, fun v hv => ⟨(hnb v hv).1, (hnb v hv).2.1⟩⟩)
  have hh (e : Edge) (he : e ∈ C) := by
    obtain ⟨huv, hv, hadj⟩ := hCE e he
    exact local_charges e.1 (Finset.mem_range.mpr (huv.trans hv)) e.2 hadj huv
  have goodV : good ⊆ Finset.range 122 := by decide +kernel
  let selected := C.filter (fun e => e.2 ∈ good)
  have hgood : good ⊆ selected.image Prod.snd := by
    intro v hv
    obtain ⟨e, he, hi⟩ := hcover v (goodV hv)
    have h2 : e.2 = v := hi.resolve_left (fun h1 => (hh e he).1 (h1 ▸ hv))
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h2 ▸ hv⟩, h2⟩
  have card_bound := (Finset.card_le_card hgood).trans Finset.card_image_le
  have card_good : good.card = 66 := by decide +kernel
  have total_deficit : ∑ e ∈ bad, deficit e = 64 := by decide +kernel
  have penalty_bound : ∑ e ∈ C, penalty e ≤ 64 := by
    simp only [penalty, ← Finset.sum_filter]
    rw [← total_deficit]
    exact Finset.sum_le_sum_of_subset fun e he => (Finset.mem_filter.mp he).2
  have total := Finset.sum_le_sum (s := C) fun e he => (hh e he).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at total
  have count : (∑ e ∈ C, if e.2 ∈ good then 1 else 0) = selected.card := by
    simp [selected, Finset.sum_boole]
  rw [count] at total
  simp only [Finset.sum_const, smul_eq_mul] at total
  have penalty_pair : ∑ e ∈ C, penalty (e.1, e.2) ≤ 64 := penalty_bound
  omega
