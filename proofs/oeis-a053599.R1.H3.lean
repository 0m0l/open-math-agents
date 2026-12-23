import OMAReductions.R_oeis_a053599_R1
import Mathlib.Data.Finset.Prod

/-!
Use a common code for the two families. A code is a maximum v, a gap d < v,
and a subset of the distances 1 through floor(d/2).

The code produces a palindromic set by retaining v and v - d and adding pairs
of points at the selected distances from the endpoints. It produces a raised
set by using maximum v + 1 and choosing the minimum from the parity of d.
The admissible interior points of the raised set are exactly the same
distances below its maximum. The endpoints and the selected distances
recover the code in either family.
-/

open Finset
open OMA.S_oeis_a053599

namespace OMA.Kimberling

private def palBuild (u v : ℕ) (C : Finset ℕ) : Finset ℕ :=
  insert u (insert v ((C.image fun j => v - j) ∪ (C.image fun j => u + j)))

private theorem mem_palBuild {u v x : ℕ} {C : Finset ℕ} :
    x ∈ palBuild u v C ↔
      x = u ∨ x = v ∨ (∃ j ∈ C, v - j = x) ∨ ∃ j ∈ C, u + j = x := by
  simp [palBuild]

private def raisedBuild (m L : ℕ) (C : Finset ℕ) : Finset ℕ :=
  insert m (insert L (C.image fun j => L - j))

private theorem mem_raisedBuild {m L x : ℕ} {C : Finset ℕ} :
    x ∈ raisedBuild m L C ↔ x = m ∨ x = L ∨ ∃ j ∈ C, L - j = x := by
  simp [raisedBuild]

private def upper (S : Finset ℕ) (v r : ℕ) : Finset ℕ :=
  (Icc 1 r).filter (fun j => v - j ∈ S)

private theorem palBuild_bounds {u v : ℕ} {C : Finset ℕ} (huv : u ≤ v)
    (hC : C ⊆ Icc 1 ((v-u)/2)) :
    ∀ x ∈ palBuild u v C, u ≤ x ∧ x ≤ v ∧ u + v - x ∈ palBuild u v C := by
  intro x hx
  rcases mem_palBuild.mp hx with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨le_rfl, huv, mem_palBuild.mpr (Or.inr (Or.inl (by omega)))⟩
  · exact ⟨huv, le_rfl, mem_palBuild.mpr (Or.inl (by omega))⟩
  · have hb := mem_Icc.mp (hC hj)
    exact ⟨by omega, by omega, mem_palBuild.mpr (Or.inr (Or.inr (Or.inr ⟨j, hj, by omega⟩)))⟩
  · have hb := mem_Icc.mp (hC hj)
    exact ⟨by omega, by omega, mem_palBuild.mpr (Or.inr (Or.inr (Or.inl ⟨j, hj, by omega⟩)))⟩

private theorem upper_palBuild {u v : ℕ} {C : Finset ℕ}
    (hC : C ⊆ Icc 1 ((v-u)/2)) :
    upper (palBuild u v C) v ((v-u)/2) = C := by
  ext j
  rw [upper, mem_filter, mem_Icc, mem_palBuild]
  constructor
  · rintro ⟨hj, h⟩
    rcases h with hu | hv | ⟨k, hk, hEq⟩ | ⟨k, hk, hEq⟩
    · omega
    · omega
    · have hkb := mem_Icc.mp (hC hk)
      rwa [show j = k by omega]
    · have hkb := mem_Icc.mp (hC hk)
      rwa [show j = k by omega]
  · intro hj
    exact ⟨mem_Icc.mp (hC hj), Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩

private theorem palBuild_upper {S : Finset ℕ} {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (hs : ∀ x ∈ S, u ≤ x ∧ x ≤ v ∧ u + v - x ∈ S) :
    palBuild u v (upper S v ((v-u)/2)) = S := by
  ext x
  rw [mem_palBuild]
  constructor
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact hu
    · exact hv
    · exact (mem_filter.mp hj).2
    · have hj' := mem_Icc.mp (mem_filter.mp hj).1
      have h := (hs (v-j) (mem_filter.mp hj).2).2.2
      rwa [show u+v-(v-j) = u+j by omega] at h
  · intro hx
    by_cases hux : x = u
    · exact Or.inl hux
    by_cases hvx : x = v
    · exact Or.inr (Or.inl hvx)
    obtain ⟨hl, hh, hr⟩ := hs x hx
    by_cases hhalf : v-x ≤ (v-u)/2
    · refine Or.inr (Or.inr (Or.inl ⟨v-x, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hhalf⟩, ?_⟩, by omega⟩))
      rwa [show v-(v-x) = x by omega]
    · refine Or.inr (Or.inr (Or.inr ⟨x-u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩))
      rwa [show v-(x-u) = u+v-x by omega]

/-- Code the lower endpoint of the raised set from the gap of the palindromic set. -/
private def bottom (v d : ℕ) : ℕ :=
  if d % 2 = 0 then d/2 + 1 else v - d/2

/-- Recover the gap from the lower endpoint of the raised set. -/
private def gap (v m : ℕ) : ℕ :=
  if m-1 ≤ v-m then 2*(m-1) else 2*(v-m)+1

private theorem bottom_spec {v d : ℕ} (hd : d < v) :
    1 ≤ bottom v d ∧ bottom v d ≤ v ∧
      min (bottom v d-1) (v-bottom v d) = d/2 ∧ gap v (bottom v d) = d := by
  unfold bottom
  split_ifs with hp <;> simp only [gap, Nat.min_def] <;> split_ifs <;> omega

private theorem gap_spec {v m : ℕ} (hm : 1 ≤ m) (hmv : m ≤ v) :
    gap v m < v ∧ bottom v (gap v m) = m ∧
      (gap v m)/2 = min (m-1) (v-m) := by
  unfold gap
  split_ifs with hp <;> simp only [bottom, Nat.min_def] <;> split_ifs <;> omega

private theorem raisedBuild_bounds {m v : ℕ} {C : Finset ℕ} (hm : 1 ≤ m) (hmv : m ≤ v)
    (hC : C ⊆ Icc 1 (min (m-1) (v-m))) :
    ∀ x ∈ raisedBuild m (v+1) C, m ≤ x ∧ x ≤ v+1 ∧ (m ≠ x → v+1 < m+x) := by
  intro x hx
  rcases mem_raisedBuild.mp hx with rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨le_rfl, by omega, fun h => (h rfl).elim⟩
  · exact ⟨by omega, le_rfl, fun _ => by omega⟩
  · obtain ⟨hj1, hjr⟩ := mem_Icc.mp (hC hj)
    obtain ⟨hmj, hvj⟩ := le_min_iff.mp hjr
    exact ⟨by omega, by omega, fun _ => by omega⟩

private theorem upper_raisedBuild {m v : ℕ} {C : Finset ℕ}
    (hC : C ⊆ Icc 1 (min (m-1) (v-m))) :
    upper (raisedBuild m (v+1) C) (v+1) (min (m-1) (v-m)) = C := by
  ext j
  rw [upper, mem_filter, mem_Icc, mem_raisedBuild]
  constructor
  · rintro ⟨⟨hpos, hj⟩, h⟩
    obtain ⟨_, hjv⟩ := le_min_iff.mp hj
    rcases h with h | h | ⟨k, hk, he⟩
    · omega
    · omega
    · have hkv := (le_min_iff.mp (mem_Icc.mp (hC hk)).2).2
      rwa [show j = k by omega]
  · intro hj
    exact ⟨mem_Icc.mp (hC hj), Or.inr (Or.inr ⟨j, hj, rfl⟩)⟩

private theorem raisedBuild_upper {S : Finset ℕ} {m v : ℕ} (hm : m ∈ S) (hv : v+1 ∈ S)
    (hs : ∀ x ∈ S, m ≤ x ∧ x ≤ v+1 ∧ (m ≠ x → v+1 < m+x)) :
    raisedBuild m (v+1) (upper S (v+1) (min (m-1) (v-m))) = S := by
  ext x
  rw [mem_raisedBuild]
  constructor
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact hm
    · exact hv
    · exact (mem_filter.mp hj).2
  · intro hx
    by_cases hmx : x = m
    · exact Or.inl hmx
    by_cases hvx : x = v+1
    · exact Or.inr (Or.inl hvx)
    obtain ⟨hl, hh, hr⟩ := hs x hx
    have hr' := hr (fun h => hmx h.symm)
    have hj : v+1-x ≤ min (m-1) (v-m) := le_min (by omega) (by omega)
    refine Or.inr (Or.inr ⟨v+1-x, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hj⟩, ?_⟩, by omega⟩)
    rwa [show v+1-(v+1-x) = x by omega]

private def codes (N : ℕ) : Finset (ℕ × ℕ × Finset ℕ) :=
  ((Icc 1 N) ×ˢ ((range N) ×ˢ (Icc 1 N).powerset)).filter
    (fun q => q.2.1 < q.1 ∧ q.2.2 ⊆ Icc 1 (q.2.1/2))

private theorem mem_codes {N v d : ℕ} {C : Finset ℕ} :
    (v, d, C) ∈ codes N ↔ 1 ≤ v ∧ v ≤ N ∧ d < v ∧ C ⊆ Icc 1 (d/2) := by
  simp only [codes, mem_filter, mem_product, mem_Icc, mem_range, mem_powerset]
  constructor
  · exact fun ⟨⟨⟨hv, hvN⟩, _⟩, hd, hc⟩ => ⟨hv, hvN, hd, hc⟩
  · rintro ⟨hv, hvN, hd, hc⟩
    refine ⟨⟨⟨hv, hvN⟩, by omega, ?_⟩, hd, hc⟩
    intro x hx
    have := mem_Icc.mp (hc hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩

private theorem eq_of_endpoints {S : Finset ℕ} {u v u' v' : ℕ}
    (hu : u ∈ S) (hv : v ∈ S) (hu' : u' ∈ S) (hv' : v' ∈ S)
    (bounds : ∀ x ∈ S, u ≤ x ∧ x ≤ v)
    (bounds' : ∀ x ∈ S, u' ≤ x ∧ x ≤ v') : u = u' ∧ v = v' :=
  ⟨le_antisymm (bounds u' hu').1 (bounds' u hu).1,
   le_antisymm (bounds' v hv).2 (bounds v' hv').2⟩

private theorem codes_card_pal (N : ℕ) : (codes N).card = (aset N).card := by
  classical
  refine Finset.card_bij (fun q _ => palBuild (q.1-q.2.1) q.1 q.2.2) ?_ ?_ ?_
  · rintro ⟨v,d,C⟩ hq
    obtain ⟨hv, hvN, hd, hC⟩ := mem_codes.mp hq
    have hC' : C ⊆ Icc 1 ((v-(v-d))/2) := by rwa [show v-(v-d) = d by omega]
    have bounds := palBuild_bounds (Nat.sub_le v d) hC'
    change palBuild (v-d) v C ∈ aset N
    rw [aset, mem_filter, mem_powerset]
    refine ⟨?_, v-d, mem_palBuild.mpr (Or.inl rfl), v, mem_palBuild.mpr (Or.inr (Or.inl rfl)), bounds⟩
    intro x hx
    obtain ⟨hl, hh, _⟩ := bounds x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨v,d,C⟩ hq ⟨v',d',C'⟩ hq' he
    obtain ⟨_, _, hd, hC⟩ := mem_codes.mp hq
    obtain ⟨_, _, hd', hC'⟩ := mem_codes.mp hq'
    change palBuild (v-d) v C = palBuild (v'-d') v' C' at he
    have hc : C ⊆ Icc 1 ((v-(v-d))/2) := by rwa [show v-(v-d) = d by omega]
    have hc' : C' ⊆ Icc 1 ((v'-(v'-d'))/2) := by rwa [show v'-(v'-d') = d' by omega]
    have hb := palBuild_bounds (Nat.sub_le v d) hc
    have hb' := palBuild_bounds (Nat.sub_le v' d') hc'
    rw [← he] at hb'
    obtain ⟨hu, rfl⟩ := eq_of_endpoints
      (mem_palBuild.mpr (Or.inl rfl)) (mem_palBuild.mpr (Or.inr (Or.inl rfl)))
      (he ▸ mem_palBuild.mpr (Or.inl rfl)) (he ▸ mem_palBuild.mpr (Or.inr (Or.inl rfl)))
      (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩) (fun x hx => ⟨(hb' x hx).1, (hb' x hx).2.1⟩)
    have hdd : d = d' := by omega
    subst d'
    have hupper := upper_palBuild hc
    rw [he, upper_palBuild hc'] at hupper
    rw [hupper]
  · intro S hS
    rw [aset, mem_filter, mem_powerset] at hS
    obtain ⟨hsub,u,hu,v,hv,hpal⟩ := hS
    obtain ⟨hv1,hvN⟩ := mem_Icc.mp (hsub hv)
    have hu1 := (mem_Icc.mp (hsub hu)).1
    have huv := (hpal v hv).1
    let C := upper S v ((v-u)/2)
    have hc : C ⊆ Icc 1 ((v-u)/2) := fun _ h => (mem_filter.mp h).1
    refine ⟨(v,v-u,C), mem_codes.mpr ⟨hv1,hvN,by omega,hc⟩, ?_⟩
    change palBuild (v-(v-u)) v C = S
    rw [show v-(v-u) = u by omega]
    exact palBuild_upper hu hv hpal

private theorem codes_card_raised (N : ℕ) : (codes N).card = (bset (N+1)).card := by
  classical
  refine Finset.card_bij (fun q _ => raisedBuild (bottom q.1 q.2.1) (q.1+1) q.2.2) ?_ ?_ ?_
  · rintro ⟨v,d,C⟩ hq
    obtain ⟨_, hvN, hd, hC⟩ := mem_codes.mp hq
    obtain ⟨hm,hmv,hr,_⟩ := bottom_spec hd
    have bounds := raisedBuild_bounds hm hmv (hr ▸ hC)
    change raisedBuild (bottom v d) (v+1) C ∈ bset (N+1)
    rw [bset, mem_filter, mem_powerset]
    refine ⟨?_, bottom v d, mem_raisedBuild.mpr (Or.inl rfl),
      v+1, mem_raisedBuild.mpr (Or.inr (Or.inl rfl)), by omega, bounds⟩
    intro x hx
    obtain ⟨hl,hh,_⟩ := bounds x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨v,d,C⟩ hq ⟨v',d',C'⟩ hq' he
    obtain ⟨_, _, hd, hC⟩ := mem_codes.mp hq
    obtain ⟨_, _, hd', hC'⟩ := mem_codes.mp hq'
    obtain ⟨hm,hmv,hr,hg⟩ := bottom_spec hd
    obtain ⟨hm',hmv',hr',hg'⟩ := bottom_spec hd'
    change raisedBuild (bottom v d) (v+1) C = raisedBuild (bottom v' d') (v'+1) C' at he
    have hbc : C ⊆ Icc 1 (min (bottom v d-1) (v-bottom v d)) := hr ▸ hC
    have hbc' : C' ⊆ Icc 1 (min (bottom v' d'-1) (v'-bottom v' d')) := hr' ▸ hC'
    have hb := raisedBuild_bounds hm hmv hbc
    have hb' := raisedBuild_bounds hm' hmv' hbc'
    rw [← he] at hb'
    obtain ⟨hbott, htop⟩ := eq_of_endpoints
      (mem_raisedBuild.mpr (Or.inl rfl)) (mem_raisedBuild.mpr (Or.inr (Or.inl rfl)))
      (he ▸ mem_raisedBuild.mpr (Or.inl rfl)) (he ▸ mem_raisedBuild.mpr (Or.inr (Or.inl rfl)))
      (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩) (fun x hx => ⟨(hb' x hx).1, (hb' x hx).2.1⟩)
    have hvv : v = v' := by omega
    subst v'
    have hdd : d = d' := by rw [← hg, ← hg', hbott]
    subst d'
    have hupper := upper_raisedBuild hbc
    rw [he, upper_raisedBuild hbc'] at hupper
    rw [hupper]
  · intro S hS
    rw [bset, mem_filter, mem_powerset] at hS
    obtain ⟨hsub,m,hm,L,hL,hmL,hraised⟩ := hS
    obtain ⟨hm1,_⟩ := mem_Icc.mp (hsub hm)
    have hLN := (mem_Icc.mp (hsub hL)).2
    let v := L-1
    have htop : v+1 = L := by dsimp [v]; omega
    obtain ⟨hd,hb,hr⟩ := gap_spec (v := v) hm1 (by omega)
    let C := upper S (v+1) (min (m-1) (v-m))
    have hc : C ⊆ Icc 1 ((gap v m)/2) := by
      rw [hr]
      exact fun _ h => (mem_filter.mp h).1
    refine ⟨(v,gap v m,C), mem_codes.mpr ⟨by omega,by omega,hd,hc⟩, ?_⟩
    change raisedBuild (bottom v (gap v m)) (v+1) C = S
    rw [hb]
    apply raisedBuild_upper hm (htop ▸ hL)
    rw [htop]
    exact hraised

private theorem solve (N : ℕ) : (bset (N+1)).card = (aset N).card :=
  (codes_card_raised N).symm.trans (codes_card_pal N)

end OMA.Kimberling

theorem OMA.solution : OMA.R_oeis_a053599_R1.H3 := by
  intro n
  exact OMA.Kimberling.solve (n + 1)
