import OMAReductions.R_oeis_a352568_R1_H2_R1

/-!
# Forward direction for OEIS A352568 (Buratti-Horak-Rosa)

We prove that every realizable multiset of chord types on `n` vertices satisfies the divisor
condition. If a chord between vertices `u, v < n` has type divisible by a divisor `d` of `n`, then
`u` and `v` share the same residue modulo `d`. Walking along a Hamiltonian path of length `n`,
each step with type divisible by `d` preserves the current vertex residue modulo `d`, so the number
of `d`-divisible steps plus the number of distinct residues visited is at most the number of
vertices `n`. Since the path visits every vertex in `0, ..., n - 1` and `d ≤ n`, it visits all `d`
residues modulo `d`, leaving at most `n - d` steps divisible by `d`.
-/

namespace OMA.OeisA352568Forward

open OMA.S_oeis_a352568

private theorem dvd_edgeType_mod_eq {n d u v : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hu : u < n) (hv : v < n) (h : d ∣ edgeType n u v) : u % d = v % d := by
  have hdist_lt : Nat.dist u v < n := by
    rw [Nat.dist]
    omega
  have hd_dist : d ∣ Nat.dist u v := by
    rcases le_total (Nat.dist u v) (n - Nat.dist u v) with hle | hle
    · rwa [edgeType, min_eq_left hle] at h
    · rw [edgeType, min_eq_right hle] at h
      obtain ⟨a, ha⟩ := hdn
      obtain ⟨b, hb⟩ := h
      have hba : b ≤ a := by nlinarith
      refine ⟨a - b, ?_⟩
      have hmul : d * (a - b) + d * b = d * a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hba]
      omega
  rcases le_total u v with huv | hvu
  · have hsub : Nat.dist u v = v - u := by
      rw [Nat.dist]
      omega
    rw [hsub] at hd_dist
    obtain ⟨k, hk⟩ := hd_dist
    have hv_eq : v = u + d * k := by omega
    rw [hv_eq, Nat.add_mul_mod_self_left]
  · have hsub : Nat.dist u v = u - v := by
      rw [Nat.dist]
      omega
    rw [hsub] at hd_dist
    obtain ⟨k, hk⟩ := hd_dist
    have hu_eq : u = v + d * k := by omega
    rw [hu_eq, Nat.add_mul_mod_self_left]

private theorem steps_filter_add_res_le {n d : ℕ} (hd : 0 < d) (hdn : d ∣ n) :
    ∀ w : List ℕ, w ≠ [] → (∀ u ∈ w, u < n) →
      ((↑(steps n w) : Multiset ℕ).filter (fun s ↦ d ∣ s)).card +
        (w.map (· % d)).toFinset.card ≤ w.length
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => by simp [steps]
  | u :: v :: t, _, hlt => by
    have hu : u < n := hlt u (by simp)
    have hv : v < n := hlt v (by simp)
    have ih := steps_filter_add_res_le hd hdn (v :: t) (List.cons_ne_nil v t)
      (fun x hx ↦ hlt x (by simp [hx]))
    have hcons :
        (↑(edgeType n u v :: steps n (v :: t)) : Multiset ℕ) =
          edgeType n u v ::ₘ (↑(steps n (v :: t)) : Multiset ℕ) := by
      simp only [Multiset.cons_coe]
    have hlen : (u :: v :: t).length = (v :: t).length + 1 := rfl
    have hfin :
        ((u :: v :: t).map (· % d)).toFinset =
          insert (u % d) (((v :: t).map (· % d)).toFinset) := by
      simp
    rw [steps, hcons, Multiset.filter_cons, hfin, hlen]
    by_cases hdiv : d ∣ edgeType n u v
    · have hmod := dvd_edgeType_mod_eq hd hdn hu hv hdiv
      have hmem : u % d ∈ ((v :: t).map (· % d)).toFinset := by simp [hmod]
      simp only [if_pos hdiv, Multiset.card_add, Multiset.card_singleton,
        Finset.insert_eq_of_mem hmem]
      omega
    · have hle := Finset.card_insert_le (u % d) (((v :: t).map (· % d)).toFinset)
      simp only [if_neg hdiv, zero_add]
      omega

end OMA.OeisA352568Forward

open OMA.S_oeis_a352568 OMA.OeisA352568Forward

theorem OMA.solution : OMA.R_oeis_a352568_R1_H2_R1.H1 := by
  intro n hn L _ _ hreal d hd hdn
  obtain ⟨w, hperm, hL⟩ := hreal
  rw [← hL]
  have hlen : w.length = n := by rw [hperm.length_eq, List.length_range]
  have hne : w ≠ [] := by intro hw; rw [hw] at hlen; simp at hlen; omega
  have hlt : ∀ u ∈ w, u < n := fun u hu ↦ List.mem_range.mp (hperm.subset hu)
  have hbound := steps_filter_add_res_le hd hdn w hne hlt
  have hdn_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
  have hsub : Finset.range d ⊆ (w.map (· % d)).toFinset := by
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    have hrn : r < n := lt_of_lt_of_le hrd hdn_le
    have hrw : r ∈ w := hperm.symm.subset (List.mem_range.mpr hrn)
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨r, hrw, Nat.mod_eq_of_lt hrd⟩
  have hcard : d ≤ (w.map (· % d)).toFinset.card :=
    (Finset.card_range d).symm.trans_le (Finset.card_le_card hsub)
  omega
