import OMAStatements.S_arxiv_2511_02760

open OMA.S_arxiv_2511_02760

private lemma pathIn_hered_suffix {V E : Type*} {r s : E → V} {H : Set V}
    (hH : ∀ a, r a ∈ H → s a ∈ H) {n : Option ℕ} {w : ℕ → V} {f : ℕ → Option E}
    (hpath : PathIn r s Set.univ n w f) {i₀ : ℕ} (hi₀ : Within n i₀) (hw : w i₀ ∈ H) :
    ∀ t, Within n (i₀ + t) → w (i₀ + t) ∈ H := by
  intro t ht
  induction t with
  | zero => simpa using hw
  | succ t ih =>
    have ht' : Within n (i₀ + t) := fun m hm => Nat.le_trans (Nat.le_succ _) (ht m hm)
    have hprev := ih ht'
    obtain ⟨a, _, hra, hsa⟩ := hpath.2 (i₀ + t) ht
    rw [← Nat.add_assoc, ← hsa]
    exact hH a (hra.symm ▸ hprev)

private lemma pathIn_hered_prefix_compl {V E : Type*} {r s : E → V} {H : Set V}
    (hH : ∀ a, r a ∈ H → s a ∈ H) {m : ℕ} {w : ℕ → V} {f : ℕ → Option E}
    (hpath : PathIn r s Set.univ (some m) w f) (hwm : w m ∈ Hᶜ) :
    ∀ t, Within (some m) t → w t ∈ Hᶜ := by
  have key : ∀ d, d ≤ m → w (m - d) ∈ Hᶜ := by
    intro d hd
    induction d with
    | zero => simpa using hwm
    | succ d ih =>
      have hd' : d ≤ m := Nat.le_trans (Nat.le_succ _) hd
      have hsucc : w (m - d) ∈ Hᶜ := ih hd'
      have hw : Within (some m) (m - (d + 1) + 1) := by
        intro m' hm'
        cases hm'
        omega
      obtain ⟨a, _, hra, hsa⟩ := hpath.2 (m - (d + 1)) hw
      have heq : m - (d + 1) + 1 = m - d := by omega
      rw [heq] at hsa
      intro hmem
      exact hsucc (hsa ▸ hH a (hra.symm ▸ hmem))
  intro t ht
  have htm : t ≤ m := ht m rfl
  have hres := key (m - t) (Nat.sub_le m t)
  rwa [Nat.sub_sub_self htm] at hres

private lemma within_map_sub_iff {n : Option ℕ} {i₀ t : ℕ} (hi₀ : Within n i₀) :
    Within (n.map (· - i₀)) t ↔ Within n (i₀ + t) := by
  cases n with
  | none =>
    simp [Within]
  | some m =>
    have him : i₀ ≤ m := hi₀ m rfl
    constructor
    · intro h m' hm'
      cases hm'
      have ht : t ≤ m - i₀ := h (m - i₀) rfl
      omega
    · intro h m' hm'
      simp at hm'
      subst hm'
      have ht : i₀ + t ≤ m := h m rfl
      omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  classical
  intro V E r s H h_hered h_sat
  constructor
  · intro hU
    constructor
    · intro n v e hpath hinj hsrc
      have hsrcU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a ha _
        have hwm : Within n m := fun m' hm' => by rw [hm] at hm'; cases hm'; exact le_rfl
        have hvm : v m ∈ H := hpath.1 m hwm
        exact hsrc m hm a ha (h_hered a (ha.symm ▸ hvm))
      obtain ⟨m, w, f, hwU, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩ :=
        hU n v e ⟨fun _ _ => Set.mem_univ _, hpath.2⟩ hinj hsrcU
      refine ⟨m, w, f, ⟨?_, hwU.2⟩, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩
      intro t ht
      have hw0 : w 0 ∈ H := hwi ▸ hpath.1 i hi
      have hw_zero : Within (some m) 0 := fun m' hm' => by cases hm'; exact Nat.zero_le m
      simpa using pathIn_hered_suffix h_hered hwU hw_zero hw0 t (by simpa using ht)
    · intro n v e hpath hinj hsrc
      have hsrcU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a ha _
        have hwm : Within n m := fun m' hm' => by rw [hm] at hm'; cases hm'; exact le_rfl
        have hvm : v m ∉ H := hpath.1 m hwm
        apply hvm
        apply h_sat (v m) ⟨a, ha⟩
        intro b hb
        by_contra hbH
        exact hsrc m hm b hb hbH
      obtain ⟨m, w, f, hwU, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩ :=
        hU n v e ⟨fun _ _ => Set.mem_univ _, hpath.2⟩ hinj hsrcU
      refine ⟨m, w, f, ⟨?_, hwU.2⟩, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩
      exact pathIn_hered_prefix_compl h_hered hwU (hwj ▸ hpath.1 j hj)
  · rintro ⟨hH, hHc⟩ n v e hpath hinj hsrc
    by_cases hex : ∃ i, Within n i ∧ v i ∈ H
    · let i₀ := Nat.find hex
      have hi₀_spec : Within n i₀ ∧ v i₀ ∈ H := Nat.find_spec hex
      have hi₀ : Within n i₀ := hi₀_spec.1
      have hvi₀ : v i₀ ∈ H := hi₀_spec.2
      have hmin : ∀ l < i₀, ¬ (Within n l ∧ v l ∈ H) := fun l hl => Nat.find_min hex hl
      let n' := n.map (· - i₀)
      let v' : ℕ → V := fun t => v (i₀ + t)
      let e' : ℕ → Option E := fun t => e (i₀ + t)
      have hpath' : PathIn r s H n' v' e' := by
        constructor
        · intro t ht
          have ht' : Within n (i₀ + t) := (within_map_sub_iff hi₀).mp ht
          exact pathIn_hered_suffix h_hered hpath hi₀ hvi₀ t ht'
        · intro t ht
          have ht' : Within n ((i₀ + t) + 1) := by
            have := (within_map_sub_iff hi₀).mp ht
            simpa [Nat.add_assoc] using this
          exact hpath.2 (i₀ + t) ht'
      have hinj' : Set.InjOn v' {t | Within n' t} := by
        intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : Within n (i₀ + t₁) := (within_map_sub_iff hi₀).mp ht₁
        have ht₂' : Within n (i₀ + t₂) := (within_map_sub_iff hi₀).mp ht₂
        exact Nat.add_left_cancel (hinj ht₁' ht₂' heq)
      have hsrc' : ∀ m', n' = some m' → ∀ a, r a = v' m' → s a ∉ H := by
        intro m' hm' a ha
        cases hn : n with
        | none => simp [n', hn] at hm'
        | some m =>
          simp [n', hn] at hm'
          subst hm'
          have him : i₀ ≤ m := hi₀ m hn
          have hvm : v' (m - i₀) = v m := by
            dsimp [v']
            rw [Nat.add_sub_of_le him]
          rw [hvm] at ha
          exact absurd (Set.mem_univ (s a)) (hsrc m hn a ha)
      obtain ⟨m_w, w, f, hwH, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩ :=
        hH n' v' e' hpath' hinj' hsrc'
      refine ⟨m_w, w, f, ⟨fun _ _ => Set.mem_univ _, hwH.2⟩,
        ⟨i₀ + i, (within_map_sub_iff hi₀).mp hi, hwi⟩,
        ⟨i₀ + j, (within_map_sub_iff hi₀).mp hj, hwj⟩, k, hkm, ?_⟩
      intro l hl
      by_cases hle : i₀ ≤ l
      · have hl' : Within n' (l - i₀ + 1) := by
          rw [within_map_sub_iff hi₀]
          have : i₀ + (l - i₀ + 1) = l + 1 := by omega
          rwa [this]
        have hfk := hne (l - i₀) hl'
        simpa [e', Nat.add_sub_of_le hle] using hfk
      · have hlt : l < i₀ := Nat.lt_of_not_ge hle
        intro heq
        have hwk_w : Within (some m_w) (k + 1) := fun m' hm' => by cases hm'; exact hkm
        obtain ⟨a, hfa, hra, _⟩ := hwH.2 k hwk_w
        obtain ⟨b, heb, hrb, _⟩ := hpath.2 l hl
        rw [hfa, heb] at heq
        cases heq
        have hwk_mem : w k ∈ H := hwH.1 k (fun m' hm' => by cases hm'; exact le_of_lt hkm)
        have hvl_mem : v l ∈ H := by rwa [← hrb, hra]
        have hwl : Within n l := fun m hm => Nat.le_trans (Nat.le_succ l) (hl m hm)
        exact hmin l hlt ⟨hwl, hvl_mem⟩
    · have hpathHc : PathIn r s Hᶜ n v e := by
        constructor
        · intro i hi hmem
          exact hex ⟨i, hi, hmem⟩
        · exact hpath.2
      have hsrcHc : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Hᶜ := by
        intro m hm a ha _
        exact hsrc m hm a ha (Set.mem_univ _)
      obtain ⟨m, w, f, hwHc, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩ :=
        hHc n v e hpathHc hinj hsrcHc
      exact ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, hwHc.2⟩, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, k, hkm, hne⟩
