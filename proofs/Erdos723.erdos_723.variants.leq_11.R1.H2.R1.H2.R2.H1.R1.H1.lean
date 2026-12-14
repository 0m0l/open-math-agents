import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1

/-! Extract the eleven blocks of nine rows by taking partners in the original
matchings. The partner map at a second vertex also counts each block. -/

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro F sizes cover pairs
  have partner (t : Fin 99) (x : Fin 12) : ∃ y, y ≠ x ∧ ({x,y} : Finset _) ∈ F t := by
    obtain ⟨e, ⟨he,hx⟩, _⟩ := cover t x
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (sizes t e he)
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨b, hab.symm, he⟩
    · obtain rfl := mem_singleton.mp hx
      exact ⟨a, hab, by rwa [pair_comm]⟩
  choose mate diff edge using partner
  have partner_iff t x y : ({x,y} : Finset _) ∈ F t ↔ mate t x = y := by
    refine ⟨fun hy => ?_, fun h => h ▸ edge t x⟩
    have eq := (cover t x).unique ⟨edge t x, by simp⟩ ⟨hy, by simp⟩
    have hm : mate t x ∈ ({x,y} : Finset _) := eq ▸ (by simp)
    simpa [diff] using hm
  let R (t : Fin 99) := (F t).filter fun e => 0 ∉ e
  have memR t e : e ∈ R t ↔ e ∈ F t ∧ 0 ∉ e := mem_filter
  refine ⟨fun t => mate t 0, R, ⟨fun t => diff t 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t e he
    obtain ⟨he,h0⟩ := (memR t e).mp he
    refine ⟨sizes t e he, h0, fun hm => h0 ?_⟩
    rw [(cover t (mate t 0)).unique ⟨he,hm⟩ ⟨edge t 0, by simp⟩]
    simp
  · intro t i hi hm
    obtain ⟨e, ⟨he,hie⟩, only⟩ := cover t i
    have hz : 0 ∉ e := by
      intro hz
      rw [(cover t 0).unique ⟨he,hz⟩ ⟨edge t 0, by simp⟩] at hie
      simp [hi, hm] at hie
    exact ⟨e, ⟨(memR t e).mpr ⟨he,hz⟩, hie⟩,
      fun f hf => only f ⟨((memR t f).mp hf.1).1, hf.2⟩⟩
  · intro j hj e ec h0 hje
    have hd : Disjoint ({0,j} : Finset _) e := by simpa using And.intro h0 hje
    simpa only [memR, h0, not_false_eq_true, and_true, partner_iff] using
      pairs {0,j} e (card_pair hj.symm) ec hd
  · intro e f ec fc he hf hd
    simpa only [memR, he, hf, not_false_eq_true, and_true] using pairs e f ec fc hd
  · intro j hj
    obtain ⟨i, hi, hij⟩ : ∃ i : Fin 12, i ≠ 0 ∧ i ≠ j := by
      by_cases h : j = 1
      · exact ⟨2, by decide, h ▸ (by decide)⟩
      · exact ⟨1, by decide, Ne.symm h⟩
    let rows := univ.filter fun t => mate t 0 = j
    let options : Finset (Fin 12) := ((univ.erase 0).erase j).erase i
    have allowed k : k ∈ options ↔ k ≠ i ∧ k ≠ j ∧ k ≠ 0 := by simp [options]
    have fixed t (ht : t ∈ rows) : ({0,j} : Finset _) ∈ F t :=
      (partner_iff t 0 j).mpr (mem_filter.mp ht).2
    have separate t (ht : t ∈ rows) : Disjoint ({0,j} : Finset _) {i,mate t i} := by
      apply disjoint_left.mpr
      intro z hz hzi
      have same := (cover t z).unique ⟨fixed t ht,hz⟩ ⟨edge t i,hzi⟩
      have inside : i ∈ ({0,j} : Finset _) := same.symm ▸ (by simp)
      simp [hi,hij] at inside
    have joint k (hk : k ∈ options) : ∃! t, ({0,j} : Finset _) ∈ F t ∧ {i,k} ∈ F t := by
      obtain ⟨hki,hkj,hk0⟩ := (allowed k).mp hk
      apply pairs _ _ (card_pair hj.symm) (card_pair hki.symm)
      simp [hi,hij,hk0,hkj]
    have count : rows.card = options.card := by
      apply card_bij (fun t _ => mate t i)
      · intro t ht
        have outside : mate t i ∉ ({0,j} : Finset _) :=
          fun hz => disjoint_left.mp (separate t ht) hz (by simp)
        exact (allowed _).mpr ⟨diff t i, fun eq => outside (by simp [eq]),
          fun eq => outside (by simp [eq])⟩
      · intro t ht u hu eq
        exact (pairs _ _ (card_pair hj.symm) (card_pair (diff t i).symm)
          (separate t ht)).unique
          ⟨fixed t ht, edge t i⟩ ⟨fixed u hu, eq.symm ▸ edge u i⟩
      · intro k hk
        obtain ⟨t, ⟨ht, he⟩, _⟩ := joint k hk
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, (partner_iff t 0 j).mp ht⟩,
          (partner_iff t i k).mp he⟩
    exact count.trans (by simp [options, card_erase_of_mem, hi, hij, hj])
