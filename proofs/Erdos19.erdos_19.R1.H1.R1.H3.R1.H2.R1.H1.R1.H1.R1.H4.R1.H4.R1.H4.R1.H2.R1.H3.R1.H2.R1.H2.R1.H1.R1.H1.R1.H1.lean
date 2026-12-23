import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1` (`k_4 = 0`, Fano `K_7`)

Closes the `k_4 = 0` (`b₁ ∉ C ∧ b₂ ∉ C`) Fano `K_7` subcase via Stage 1 (`eqq_color_k4_0`)
and Stage 2 (`close_fano_stage2_k7`, `k = 7`).
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

private lemma weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- Lexicographically minimized weighted schedule: minimizes primary energy `∑ (a(c) + weight c)^2`,
and among primary minimizers minimizes secondary penalty `∑ i, ∑ c ∈ S i, pen i c`. -/
lemma exists_weighted_lex_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let E2 := fun S : Fin m → Finset (Fin k) =>
    ∑ i : Fin m, ∑ c ∈ S i, pen i c
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)


/-- Generic peeling lemma for proper list-edge-coloring of `Block13` edges in `Fin k`. -/
lemma peel_list_edge_color_k {k : ℕ} (hk : 0 < k)
    (E : Finset Block13) (L : Block13 → Finset (Fin k))
    (hpeel : ∀ R ⊆ E, R.Nonempty →
      ∃ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card < (L e).card) :
    ∃ col : Block13 → Fin k,
      (∀ e ∈ E, col e ∈ L e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  suffices h : ∀ n : ℕ, ∀ R : Finset Block13, R ⊆ E → R.card = n →
      ∃ col : Block13 → Fin k,
        (∀ e ∈ R, col e ∈ L e) ∧
        (∀ e₁ ∈ R, ∀ e₂ ∈ R, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) from
    h E.card E (Subset.refl E) rfl
  intro n
  induction n with
  | zero =>
    intro R _ hR0
    have hRe : R = ∅ := card_eq_zero.mp hR0
    exact ⟨fun _ => ⟨0, hk⟩, fun _ h => absurd (hRe ▸ h) (notMem_empty _),
      fun _ h => absurd (hRe ▸ h) (notMem_empty _)⟩
  | succ n ih =>
    intro R hRE hRn
    have hRne : R.Nonempty := card_pos.mp (by omega)
    obtain ⟨e0, he0R, hlt⟩ := hpeel R hRE hRne
    have hR'sub : R.erase e0 ⊆ E := (erase_subset _ _).trans hRE
    have hR'card : (R.erase e0).card = n := by rw [card_erase_of_mem he0R, hRn]; omega
    obtain ⟨col0, hcol0L, hcol0p⟩ := ih (R.erase e0) hR'sub hR'card
    let nbrs := (R.erase e0).filter fun e' => (e0 ∩ e').Nonempty
    let used : Finset (Fin k) := nbrs.image col0
    have hused_lt : used.card < (L e0).card := card_image_le.trans_lt hlt
    have hex_c : ∃ c ∈ L e0, c ∉ used := by
      by_contra hall; push Not at hall
      have := card_le_card (show L e0 ⊆ used from hall); omega
    obtain ⟨c0, hc0L, hc0u⟩ := hex_c
    refine ⟨fun e => if e = e0 then c0 else col0 e, fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only
      by_cases heq : e = e0
      · subst heq; rw [if_pos rfl]; exact hc0L
      · rw [if_neg heq]; exact hcol0L e (mem_erase.mpr ⟨heq, he⟩)
    · dsimp only
      by_cases h1e : e₁ = e0
      · subst h1e
        have h2e : e₂ ≠ e₁ := hne.symm
        rw [if_pos rfl, if_neg h2e]
        intro hc; exact hc0u (hc ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h2e, h2⟩, hint⟩))
      · by_cases h2e : e₂ = e0
        · subst h2e
          rw [if_neg h1e, if_pos rfl]
          intro hc
          have hint' : (e₂ ∩ e₁).Nonempty := by rwa [inter_comm]
          exact hc0u (hc.symm ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1e, h1⟩, hint'⟩))
        · rw [if_neg h1e, if_neg h2e]
          exact hcol0p e₁ (mem_erase.mpr ⟨h1e, h1⟩) e₂ (mem_erase.mpr ⟨h2e, h2⟩) hne hint

/-- Every pair inside the Fano plane `F` is covered by `C`, so no 2-block lies inside `F`. -/
lemma fano_pair_covered_by_C (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B) ∧
    (∀ e ∈ L, e.card = 2 → ¬ e ⊆ F) := by
  intro F
  have hCL_L : C ⊆ L := hCL.trans (filter_subset _ _)
  have hpair : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B := fun u hu v hv huv => by
    let Cu := C.filter fun B => u ∈ B
    have hu3 : Cu.card = 3 := (mem_filter.mp hu).2
    have hpw : (Cu : Set Block13).PairwiseDisjoint (fun B => (B ∩ F).erase u) := fun a ha b hb hne =>
      disjoint_left.mpr fun w hwa hwb => by
        have hsub : ({u, w} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hwa).2).1, (mem_inter.mp (mem_erase.mp hwb).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (hCL_L (mem_filter.mp ha).1) b (hCL_L (mem_filter.mp hb).1) hne)
        rw [card_pair (mem_erase.mp hwa).1.symm] at hle; omega
    have hsub : (Cu.biUnion fun B => (B ∩ F).erase u) ⊆ F.erase u := biUnion_subset.mpr fun B _ w hw =>
      mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_inter.mp (mem_erase.mp hw).2).2⟩
    have hcard : (Cu.biUnion fun B => (B ∩ F).erase u).card = 6 := by
      rw [card_biUnion hpw]
      calc ∑ B ∈ Cu, ((B ∩ F).erase u).card
          = ∑ _B ∈ Cu, 2 := sum_congr rfl fun B hB => by
              rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hB).2, hu⟩), hBF3 B (mem_filter.mp hB).1]
        _ = 6 := by rw [sum_const, smul_eq_mul, hu3]
    have heq : (Cu.biUnion fun B => (B ∩ F).erase u) = F.erase u :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu, hF7, hcard])
    have hvin : v ∈ Cu.biUnion fun B => (B ∩ F).erase u := heq.symm ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨B, hBCu, hvB⟩ := mem_biUnion.mp hvin
    exact ⟨B, (mem_filter.mp hBCu).1, (mem_filter.mp hBCu).2, (mem_inter.mp (mem_erase.mp hvB).2).1⟩
  refine ⟨hpair, fun e heL he2 hsub => ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
  obtain ⟨B, hBC, huB, hvB⟩ := hpair u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _))) huv
  have hBge3 := (mem_filter.mp (hCL hBC)).2
  have hne : ({u, v} : Block13) ≠ B := fun h => by rw [← h, card_pair huv] at hBge3; omega
  have hle := (card_le_card (show ({u, v} : Block13) ⊆ {u, v} ∩ B from
    insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, huB⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hvB⟩)))).trans
    (hlin _ heL B (hCL_L hBC) hne)
  rw [card_pair huv] at hle; omega

set_option maxHeartbeats 400000 in
/-- Exact `Q`-degree and `QF`-degree identities for every `u ∈ Q` in a Fano `K_7` linear space with `b.card ≤ 4`. -/
lemma fano_q_deg_identities (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (u : Fin 13)
    (huQ : u ∈ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let Ext := L3 \ C
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
    ((EQQ.filter fun e => u ∈ e).card +
      (Ext.filter fun b => u ∈ b).card +
      (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
      (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5) ∧
    ((EQF.filter fun e => u ∈ e).card +
      (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card +
      3 * (C.filter fun b => u ∈ b).card = 7) := by
  intro F Q L3 Ext EQQ EQF
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have huNotF : u ∉ F := (mem_sdiff.mp huQ).2
  let Bu := L.filter fun b => u ∈ b
  -- Split Bu into B2Q, B2F, BC, BExt
  let B2Q := EQQ.filter fun e => u ∈ e
  let B2F := EQF.filter fun e => u ∈ e
  let BC := C.filter fun b => u ∈ b
  let BExt := Ext.filter fun b => u ∈ b
  have hpart_b : ∀ b : Block13, (b ∩ Q).card + (b ∩ F).card = b.card := fun b => by
    have hdj : Disjoint (b ∩ Q) (b ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b ∩ Q) ∪ (b ∩ F) = b := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    rw [← card_union_of_disjoint hdj, hun]
  have hsubQ_iff : ∀ b : Block13, b ⊆ Q ↔ (b ∩ F).card = 0 := fun b => by
    rw [card_eq_zero]
    constructor
    · intro hsub; ext x; simp only [mem_inter, notMem_empty, iff_false]
      rintro ⟨hxb, hxF⟩; exact (mem_sdiff.mp (hsub hxb)).2 hxF
    · intro h0 x hxb; refine mem_sdiff.mpr ⟨mem_univ x, fun hxF => ?_⟩
      exact notMem_empty x (h0 ▸ mem_inter.mpr ⟨hxb, hxF⟩)
  -- Helper: partition Bu = B2Q ∪ B2F ∪ BC ∪ BExt
  have hdj_2Q_2F : Disjoint B2Q B2F := disjoint_left.mpr fun e h1 h2 =>
    (mem_filter.mp (mem_filter.mp h2).1).2.2.1 (mem_filter.mp (mem_filter.mp h1).1).2.2
  have hdj_C_Ext : Disjoint BC BExt := disjoint_left.mpr fun b h1 h2 =>
    (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  have hdj_2_3 : Disjoint (B2Q ∪ B2F) (BC ∪ BExt) := disjoint_left.mpr fun b h1 h2 => by
    have h2c : b.card = 2 := by
      rcases mem_union.mp h1 with ha | hb
      · exact (mem_filter.mp (mem_filter.mp ha).1).2.1
      · exact (mem_filter.mp (mem_filter.mp hb).1).2.1
    have h3c : 3 ≤ b.card := by
      rcases mem_union.mp h2 with ha | hb
      · exact (mem_filter.mp (hCL (mem_filter.mp ha).1)).2
      · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2
    omega
  have hBu_eq : Bu = (B2Q ∪ B2F) ∪ (BC ∪ BExt) := by
    ext b; simp only [Bu, B2Q, B2F, BC, BExt, EQQ, EQF, Ext, L3, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hbL, hub⟩
      have hge2 := hsize b hbL
      by_cases hc2 : b.card = 2
      · by_cases hsubQ : b ⊆ Q
        · exact Or.inl (Or.inl ⟨⟨hbL, hc2, hsubQ⟩, hub⟩)
        · exact Or.inl (Or.inr ⟨⟨hbL, hc2, hsubQ, fun hF => huNotF (hF hub)⟩, hub⟩)
      · have hge3 : 3 ≤ b.card := by omega
        by_cases hC : b ∈ C
        · exact Or.inr (Or.inl ⟨hC, hub⟩)
        · exact Or.inr (Or.inr ⟨⟨⟨hbL, hge3⟩, hC⟩, hub⟩)
    · rintro ((⟨⟨hbL, _, _⟩, hub⟩ | ⟨⟨hbL, _, _, _⟩, hub⟩) | (⟨hC, hub⟩ | ⟨⟨⟨hbL, _⟩, _⟩, hub⟩))
      · exact ⟨hbL, hub⟩
      · exact ⟨hbL, hub⟩
      · exact ⟨(mem_filter.mp (hCL hC)).1, hub⟩
      · exact ⟨hbL, hub⟩
  -- Identity 1: sum over Bu of |(b ∩ Q).erase u| = 5
  have hid1 : B2Q.card + BExt.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
      (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5 := by
    have hpw : (Bu : Set Block13).PairwiseDisjoint (fun b => (b ∩ Q).erase u) := fun a ha b hb hne =>
      disjoint_left.mpr fun x hxa hxb => by
        have hsub : ({u, x} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hxa).2).1, (mem_inter.mp (mem_erase.mp hxb).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hcovQ : Bu.biUnion (fun b => (b ∩ Q).erase u) = Q.erase u := by
      ext x; simp only [mem_biUnion, Bu, mem_filter, mem_erase, mem_inter]
      constructor
      · rintro ⟨_, _, hne, _, hxQ⟩; exact ⟨hne, hxQ⟩
      · rintro ⟨hne, hxQ⟩
        obtain ⟨e, heL, hue, hxe⟩ := hcov u x hne.symm
        exact ⟨e, ⟨heL, hue⟩, hne, hxe, hxQ⟩
    have h5 : ∑ b ∈ Bu, ((b ∩ Q).erase u).card = 5 := by
      have hc := congrArg Finset.card hcovQ
      rw [card_biUnion hpw, card_erase_of_mem huQ, hQ6] at hc; exact hc
    rw [hBu_eq, sum_union hdj_2_3, sum_union hdj_2Q_2F, sum_union hdj_C_Ext] at h5
    have hs1 : ∑ b ∈ B2Q, ((b ∩ Q).erase u).card = B2Q.card := by
      calc _ = ∑ _b ∈ B2Q, 1 := sum_congr rfl fun b hb => by
            rw [inter_eq_left.mpr (mem_filter.mp (mem_filter.mp hb).1).2.2,
              card_erase_of_mem (mem_filter.mp hb).2, (mem_filter.mp (mem_filter.mp hb).1).2.1]
        _ = B2Q.card := by simp
    have hs2 : ∑ b ∈ B2F, ((b ∩ Q).erase u).card = 0 := sum_eq_zero fun b hb => by
      have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
      have hnotQ := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
      have hub := (mem_filter.mp hb).2
      have hFpos : 1 ≤ (b ∩ F).card := Nat.pos_of_ne_zero (mt (hsubQ_iff b).mpr hnotQ)
      have hp := hpart_b b
      rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
      change (b ∩ Q).card - 1 = 0; omega
    have hs3 : ∑ b ∈ BC, ((b ∩ Q).erase u).card = 0 := sum_eq_zero fun b hb => by
      have hbC := (mem_filter.mp hb).1; have hub := (mem_filter.mp hb).2
      have hle4 := hb4 b (mem_filter.mp (hCL hbC)).1
      have h3 : (b ∩ F).card = 3 := hBF3 b hbC; have hp := hpart_b b
      rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
      change (b ∩ Q).card - 1 = 0; omega
    have hs4 : ∑ b ∈ BExt, ((b ∩ Q).erase u).card =
        BExt.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
        (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
      have hpt : ∀ b ∈ BExt, ((b ∩ Q).erase u).card =
          1 + (if b ⊆ Q then 1 else 0) + (if b.card = 4 then 1 else 0) := fun b hb => by
        have hbE := (mem_filter.mp hb).1; have hub := (mem_filter.mp hb).2
        have hbL3 := (mem_sdiff.mp hbE).1; have hbNotC := (mem_sdiff.mp hbE).2
        have hbL := (mem_filter.mp hbL3).1; have hge3 := (mem_filter.mp hbL3).2
        have hle4 := hb4 b hbL; have hF1 : (b ∩ F).card ≤ 1 := hDF1 b hbL3 hbNotC; have hp := hpart_b b
        rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
        change (b ∩ Q).card - 1 = 1 + (if b ⊆ Q then 1 else 0) + (if b.card = 4 then 1 else 0)
        by_cases hsq : b ⊆ Q
        · have h0 := (hsubQ_iff b).mp hsq
          by_cases hc4 : b.card = 4 <;> simp [hsq, hc4] <;> omega
        · have hne0 : (b ∩ F).card ≠ 0 := mt (hsubQ_iff b).mpr hsq
          by_cases hc4 : b.card = 4 <;> simp [hsq, hc4] <;> omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have hA : ∑ b ∈ BExt, (if b ⊆ Q then 1 else 0) = (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := by
        rw [← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
      have hB : ∑ b ∈ BExt, (if b.card = 4 then 1 else 0) = (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
        rw [← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
      rw [hA, hB]
    rw [hs1, hs2, hs3, hs4] at h5; omega
  -- Identity 2: sum over Bu of |(b ∩ F)| = 7
  have hid2 : B2F.card + (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card + 3 * BC.card = 7 := by
    have hpw : (Bu : Set Block13).PairwiseDisjoint (fun b => b ∩ F) := fun a ha b hb hne =>
      disjoint_left.mpr fun x hxa hxb => by
        have hxu : x ≠ u := fun h => huNotF (h ▸ (mem_inter.mp hxa).2)
        have hsub : ({u, x} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hxa).1, (mem_inter.mp hxb).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair hxu.symm] at hle; omega
    have hcovF : Bu.biUnion (fun b => b ∩ F) = F := by
      ext x; simp only [mem_biUnion, Bu, mem_filter, mem_inter]
      constructor
      · rintro ⟨_, _, _, hxF⟩; exact hxF
      · intro hxF
        have hux : u ≠ x := fun h => huNotF (h ▸ hxF)
        obtain ⟨e, heL, hue, hxe⟩ := hcov u x hux
        exact ⟨e, ⟨heL, hue⟩, hxe, hxF⟩
    have h7 : ∑ b ∈ Bu, (b ∩ F).card = 7 := by
      have hc := congrArg Finset.card hcovF
      rw [card_biUnion hpw, hF7] at hc; exact hc
    rw [hBu_eq, sum_union hdj_2_3, sum_union hdj_2Q_2F, sum_union hdj_C_Ext] at h7
    have hs1 : ∑ b ∈ B2Q, (b ∩ F).card = 0 := sum_eq_zero fun b hb =>
      (hsubQ_iff b).mp (mem_filter.mp (mem_filter.mp hb).1).2.2
    have hs2 : ∑ b ∈ B2F, (b ∩ F).card = B2F.card := by
      calc _ = ∑ _b ∈ B2F, 1 := sum_congr rfl fun b hb => by
            have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
            have hnotQ := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
            have hub := (mem_filter.mp hb).2
            have hFpos : 1 ≤ (b ∩ F).card := Nat.pos_of_ne_zero (mt (hsubQ_iff b).mpr hnotQ)
            have hQpos : 1 ≤ (b ∩ Q).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨hub, huQ⟩⟩
            have hp := hpart_b b; omega
        _ = B2F.card := by simp
    have hs3 : ∑ b ∈ BC, (b ∩ F).card = 3 * BC.card := by
      calc _ = ∑ _b ∈ BC, 3 := sum_congr rfl fun b hb => hBF3 b (mem_filter.mp hb).1
        _ = 3 * BC.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ b ∈ BExt, (b ∩ F).card = (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card := by
      have hpt : ∀ b ∈ BExt, (b ∩ F).card = if ¬ b ⊆ Q then 1 else 0 := fun b hb => by
        have hbE := (mem_filter.mp hb).1
        have hF1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_sdiff.mp hbE).1 (mem_sdiff.mp hbE).2
        by_cases hsq : b ⊆ Q
        · rw [if_neg (not_not.mpr hsq)]; exact (hsubQ_iff b).mp hsq
        · rw [if_pos hsq]; have hne0 : (b ∩ F).card ≠ 0 := mt (hsubQ_iff b).mpr hsq; omega
      rw [sum_congr rfl hpt, ← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
    rw [hs1, hs2, hs3, hs4] at h7; omega
  exact ⟨hid1, hid2⟩

/-- Helper: edge-neighborhood degree in `R ⊆ EQQ` splits cleanly into endpoint degrees. -/
lemma edge_nbr_card_split (EQQ : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2)
    (R : Finset Block13) (hR : R ⊆ EQQ)
    (e : Block13) (_he : e ∈ R) (u v : Fin 13) (heuv : e = {u, v}) (huv : u ≠ v) :
    ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card =
      ((R.erase e).filter fun e' => u ∈ e').card + ((R.erase e).filter fun e' => v ∈ e').card := by
  have hdj : Disjoint ((R.erase e).filter fun e' => u ∈ e') ((R.erase e).filter fun e' => v ∈ e') :=
    disjoint_filter.mpr fun e' he' hu' hv' => by
      have hne := (mem_erase.mp he').1
      have he'2 := hEQQ2 e' (hR (mem_of_mem_erase he'))
      have heq : e' = {u, v} := (eq_of_subset_of_card_le
        (insert_subset hu' (singleton_subset_iff.mpr hv')) (by rw [card_pair huv, he'2])).symm
      exact hne (heq.trans heuv.symm)
  rw [← card_union_of_disjoint hdj]
  congr 1; ext e'; simp only [mem_filter, mem_union, heuv]
  constructor
  · rintro ⟨he', w, hw⟩
    have hw1 : w = u ∨ w = v := by simpa using (mem_inter.mp hw).1
    rcases hw1 with rfl | rfl
    · exact Or.inl ⟨he', (mem_inter.mp hw).2⟩
    · exact Or.inr ⟨he', (mem_inter.mp hw).2⟩
  · rintro (⟨he', hu'⟩ | ⟨he', hv'⟩)
    · exact ⟨he', u, mem_inter.mpr ⟨mem_insert_self _ _, hu'⟩⟩
    · exact ⟨he', v, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hv'⟩⟩

set_option maxHeartbeats 800000 in
/-- Stage 1 for `k_4 = 0` (both 4-blocks in `Ext`): `EQQ` is pure-peelable in `Fin 7`. -/
lemma eqq_color_k4_0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1nC : b₁ ∉ C) (hb2nC : b₂ ∉ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let S (c : Fin 7) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro F Q L3 EQQ S
  let Ext := L3 \ C
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by
    rw [card_sdiff_of_subset hCL, hC7]; omega
  have hb1E : b₁ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, hb1nC⟩
  have hb2E : b₂ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, hb2nC⟩
  -- Every B ∈ C has B.card = 3, so B ⊆ F and B ∩ Q = ∅!
  have hC_sub_F : ∀ B ∈ C, B ⊆ F := fun B hBC => by
    have hBL := (mem_filter.mp (hCL hBC)).1
    have hBne1 : B ≠ b₁ := fun h => hb1nC (h ▸ hBC)
    have hBne2 : B ≠ b₂ := fun h => hb2nC (h ▸ hBC)
    have hB3 : B.card = 3 := by
      have := hb3 B hBL hBne1 hBne2; have := (mem_filter.mp (hCL hBC)).2; omega
    have hBF := hBF3 B hBC
    have heq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBF, hB3])
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  -- For any u ∈ Q, |{c | u ∈ S c}| ≤ (Ext.filter (u ∈ ·)).card
  let Forb (u : Fin 13) : Finset (Fin 7) := Finset.univ.filter fun c => u ∈ S c
  have hForb_le : ∀ u ∈ Q, (Forb u).card ≤ (Ext.filter fun b => u ∈ b).card := fun u huQ => by
    have huNotF : u ∉ F := (mem_sdiff.mp huQ).2
    let img := (Ext.filter fun b => u ∈ b).attach.image fun b => c3 ⟨b.1, (mem_sdiff.mp (mem_filter.mp b.2).1).1⟩
    have hsub : Forb u ⊆ img := fun c hc => by
      obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      obtain ⟨hbL3, hbL3', hcb⟩ := mem_filter.mp hbF
      have hbnC : b ∉ C := fun hBC => huNotF (hC_sub_F b hBC hub)
      exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbnC⟩, hub⟩⟩, mem_attach _ _, hcb⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
  -- List7 e = Finset.univ.filter fun c => Disjoint e (S c)
  let List7 (e : Block13) : Finset (Fin 7) := Finset.univ.filter fun c => Disjoint e (S c)
  have hList7_ge : ∀ u ∈ Q, ∀ v ∈ Q,
      7 - ((Ext.filter fun b => u ∈ b).card + (Ext.filter fun b => v ∈ b).card) ≤ (List7 {u, v}).card := fun u huQ v hvQ => by
    have hsub : Finset.univ \ (Forb u ∪ Forb v) ⊆ List7 {u, v} := fun c hc => by
      have hnot := (mem_sdiff.mp hc).2
      refine mem_filter.mpr ⟨mem_univ c, disjoint_left.mpr fun x hx hxS => ?_⟩
      rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
      · exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := (card_union_le (Forb u) (Forb v)).trans (Nat.add_le_add (hForb_le u huQ) (hForb_le v hvQ))
    omega
  -- Helper: |(b₁ ∪ b₂) ∩ Q| ≥ 5, so |Q \ (b₁ ∪ b₂)| ≤ 1!
  have hb_cap_Q_ge3 : ∀ b ∈ ({b₁, b₂} : Finset Block13), 3 ≤ (b ∩ Q).card := fun b hb => by
    have hdj : Disjoint (b ∩ Q) (b ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b ∩ Q) ∪ (b ∩ F) = b := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (b ∩ Q).card + (b ∩ F).card = b.card := by rw [← card_union_of_disjoint hdj, hun]
    rcases (by simpa using hb : b = b₁ ∨ b = b₂) with h | h
    · subst h; have h1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_filter.mpr ⟨hb1L, by omega⟩) hb1nC; omega
    · subst h; have h1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_filter.mpr ⟨hb2L, by omega⟩) hb2nC; omega
  have hQ_sdiff_le1 : (Q \ (b₁ ∪ b₂)).card ≤ 1 := by
    have h1 := hb_cap_Q_ge3 b₁ (mem_insert_self _ _)
    have h2 := hb_cap_Q_ge3 b₂ (mem_insert_of_mem (mem_singleton_self _))
    have hint : ((b₁ ∩ Q) ∩ (b₂ ∩ Q)).card ≤ 1 :=
      (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
        (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans (hlin b₁ hb1L b₂ hb2L hb12)
    have hun_ge5 : 5 ≤ ((b₁ ∩ Q) ∪ (b₂ ∩ Q)).card := by
      have := card_union_add_card_inter (b₁ ∩ Q) (b₂ ∩ Q); omega
    have hsub : (b₁ ∩ Q) ∪ (b₂ ∩ Q) ⊆ Q ∩ (b₁ ∪ b₂) := fun x hx => by
      rcases mem_union.mp hx with h | h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).2, mem_union_left _ (mem_inter.mp h).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h).2, mem_union_right _ (mem_inter.mp h).1⟩
    have hsd := card_sdiff_add_card_inter Q (b₁ ∪ b₂)
    have := card_le_card hsub; omega
  -- Apply peel_list_edge_color_k!
  obtain ⟨col, hcolL, hcolP⟩ := peel_list_edge_color_k (by omega) EQQ List7 (by
    intro R hRE hRne
    by_contra hstuck; push Not at hstuck
    -- Every edge e = {u, v} ∈ R must have d4(u) + d4(v) ≤ 1!
    have hR_hit_out : ∀ e ∈ R, (e ∩ (Q \ (b₁ ∪ b₂))).Nonempty := fun e heR => by
      obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
      have heQ := (mem_filter.mp (hRE heR)).2.2
      have huQ : u ∈ Q := heQ (heuv ▸ mem_insert_self _ _)
      have hvQ : v ∈ Q := heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
      have hge := hstuck e heR
      have hsp := edge_nbr_card_split EQQ (fun x hx => (mem_filter.mp hx).2.1) R hRE e heR u v heuv huv
      rw [hsp, heuv] at hge
      have hL := hList7_ge u huQ v hvQ
      have hqu := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).1
      have hqv := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 v hvQ).1
      have hdu : ((R.erase e).filter fun e' => u ∈ e').card + 1 ≤ (EQQ.filter fun e' => u ∈ e').card := by
        have hsub : (R.erase e).filter (fun e' => u ∈ e') ⊆ (EQQ.filter fun e' => u ∈ e').erase e := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1,
            mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, heuv ▸ mem_insert_self _ _⟩)] at this
        have hpos : 1 ≤ (EQQ.filter fun e' => u ∈ e').card := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, heuv ▸ mem_insert_self _ _⟩⟩
        omega
      have hdv : ((R.erase e).filter fun e' => v ∈ e').card + 1 ≤ (EQQ.filter fun e' => v ∈ e').card := by
        have hsub : (R.erase e).filter (fun e' => v ∈ e') ⊆ (EQQ.filter fun e' => v ∈ e').erase e := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1,
            mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, heuv ▸ mem_insert_of_mem (mem_singleton_self _)⟩)] at this
        have hpos : 1 ≤ (EQQ.filter fun e' => v ∈ e').card := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, heuv ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
        omega
      by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
      have hu12 : u ∈ b₁ ∪ b₂ := by
        by_contra h; exact notMem_empty u (hno ▸ mem_inter.mpr ⟨heuv ▸ mem_insert_self _ _, mem_sdiff.mpr ⟨huQ, h⟩⟩)
      have hv12 : v ∈ b₁ ∪ b₂ := by
        by_contra h; exact notMem_empty v (hno ▸ mem_inter.mpr ⟨heuv ▸ mem_insert_of_mem (mem_singleton_self _), mem_sdiff.mpr ⟨hvQ, h⟩⟩)
      have hd4u : 1 ≤ (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
        rcases mem_union.mp hu12 with h | h
        · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1E, h, hb1c⟩⟩
        · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2c⟩⟩
      have hd4v : 1 ≤ (Ext.filter fun b => v ∈ b ∧ b.card = 4).card := by
        rcases mem_union.mp hv12 with h | h
        · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1E, h, hb1c⟩⟩
        · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2c⟩⟩
      rw [heuv] at hdu hdv
      dsimp only [EQQ, Ext, L3, Q, F] at hL hqu hqv hdu hdv hd4u hd4v
      omega
    -- Pick the unique vertex z ∈ Q \ (b₁ ∪ b₂)!
    obtain ⟨e_init, he_init⟩ := hRne
    obtain ⟨z, hz_in⟩ := hR_hit_out e_init he_init
    have hz_sdiff : z ∈ Q \ (b₁ ∪ b₂) := (mem_inter.mp hz_in).2
    have hzQ : z ∈ Q := (mem_sdiff.mp hz_sdiff).1
    have huniq_z : ∀ x ∈ Q \ (b₁ ∪ b₂), x = z := fun x hx => by
      by_contra hne
      have h2 : 2 ≤ (Q \ (b₁ ∪ b₂)).card := by
        rw [← card_pair hne]; exact card_le_card (insert_subset hx (singleton_subset_iff.mpr hz_sdiff))
      omega
    have hz_all : ∀ e ∈ R, z ∈ e := fun e heR => by
      obtain ⟨x, hx⟩ := hR_hit_out e heR
      exact huniq_z x (mem_inter.mp hx).2 ▸ (mem_inter.mp hx).1
    -- S = leaves of star R centered at z!
    let S_leaves := (Q.erase z).filter fun v => ({z, v} : Block13) ∈ R
    have hS_bij : S_leaves.card = R.card := by
      refine card_bij (fun v _ => ({z, v} : Block13))
        (fun v hv => (mem_filter.mp hv).2)
        (fun v₁ h1 v₂ h2 heq => by
          have hv1ne : v₁ ≠ z := (mem_erase.mp (mem_filter.mp h1).1).1
          have hv2ne : v₂ ≠ z := (mem_erase.mp (mem_filter.mp h2).1).1
          have hmem : v₁ ∈ ({z, v₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using hmem : v₁ = z ∨ v₁ = v₂) with h | h
          · exact absurd h hv1ne
          · exact h)
        (fun e heR => by
          obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
          have heQ := (mem_filter.mp (hRE heR)).2.2
          have hze := hz_all e heR
          rcases (by simpa [heuv] using hze : z = u ∨ z = v) with rfl | rfl
          · exact ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨huv.symm, heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))⟩, heuv ▸ heR⟩, heuv.symm⟩
          · exact ⟨u, mem_filter.mpr ⟨mem_erase.mpr ⟨huv, heQ (heuv ▸ mem_insert_self _ _)⟩, (heuv.trans (pair_comm u z)) ▸ heR⟩, (heuv.trans (pair_comm u z)).symm⟩)
    let k := S_leaves.card
    have hk_pos : 1 ≤ k := by dsimp only [k]; rw [hS_bij]; exact card_pos.mpr ⟨e_init, he_init⟩
    have hk_le5 : k ≤ 5 := by
      calc k ≤ (Q.erase z).card := card_le_card (filter_subset _ _)
        _ = 5 := by rw [card_erase_of_mem hzQ, hQ6]
    -- Every v ∈ S_leaves has deg_R(v) = 1, d_Ext(v) = 3, d_in(v) = 0, AND d_Ext(z) = 5 - k!
    have hleaf_props : ∀ v ∈ S_leaves,
        (Ext.filter fun b => v ∈ b).card = 3 ∧
        (Ext.filter fun b => v ∈ b ∧ b ⊆ Q).card = 0 ∧
        (Ext.filter fun b => z ∈ b).card = 5 - k ∧
        (∀ b ∈ Ext, ¬ (z ∈ b ∧ v ∈ b)) := fun v hv => by
      have hvQ : v ∈ Q := mem_of_mem_erase (mem_filter.mp hv).1
      have hvne : v ≠ z := (mem_erase.mp (mem_filter.mp hv).1).1
      have heR : ({z, v} : Block13) ∈ R := (mem_filter.mp hv).2
      have hge := hstuck {z, v} heR
      have hsp := edge_nbr_card_split EQQ (fun x hx => (mem_filter.mp hx).2.1) R hRE {z, v} heR z v rfl hvne.symm
      rw [hsp] at hge
      have hL := hList7_ge z hzQ v hvQ
      have hqz := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 z hzQ).1
      have hqv := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 v hvQ).1
      -- Every edge of R \ {{z, v}} avoids v (since every edge of R has card 2 and contains z!)
      have hdv0 : ((R.erase {z, v}).filter fun e' => v ∈ e').card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e' he' hve' => by
          have he'R := mem_of_mem_erase he'
          have hze' := hz_all e' he'R
          have he'2 := (mem_filter.mp (hRE he'R)).2.1
          have heq : e' = {z, v} := (eq_of_subset_of_card_le
            (insert_subset hze' (singleton_subset_iff.mpr hve')) (by rw [card_pair hvne.symm, he'2])).symm
          exact (mem_erase.mp he').1 heq)
      have hdz : ((R.erase {z, v}).filter fun e' => z ∈ e').card = k - 1 := by
        have heq : (R.erase {z, v}).filter (fun e' => z ∈ e') = R.erase {z, v} :=
          filter_true_of_mem fun e' he' => hz_all e' (mem_of_mem_erase he')
        rw [heq, card_erase_of_mem heR, ← hS_bij]
      have hdz_le : k ≤ (EQQ.filter fun e' => z ∈ e').card := by
        have hsub : R ⊆ EQQ.filter fun e' => z ∈ e' := fun e' he' => mem_filter.mpr ⟨hRE he', hz_all e' he'⟩
        have := card_le_card hsub; rw [← hS_bij] at this; exact this
      have hdv_ge1 : 1 ≤ (EQQ.filter fun e' => v ∈ e').card :=
        card_pos.mpr ⟨{z, v}, mem_filter.mpr ⟨hRE heR, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have hv12 : v ∈ b₁ ∪ b₂ := by
        by_contra h; exact hvne (huniq_z v (mem_sdiff.mpr ⟨hvQ, h⟩))
      have hd4v : 1 ≤ (Ext.filter fun b => v ∈ b ∧ b.card = 4).card := by
        rcases mem_union.mp hv12 with h | h
        · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1E, h, hb1c⟩⟩
        · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2c⟩⟩
      have hno_zv : ∀ b ∈ Ext, ¬ (z ∈ b ∧ v ∈ b) := fun b hbE ⟨hzb, hvb⟩ => by
        have hbL := (mem_filter.mp (mem_sdiff.mp hbE).1).1
        have hb3ge := (mem_filter.mp (mem_sdiff.mp hbE).1).2
        have heL := (mem_filter.mp (hRE heR)).1
        have hne : ({z, v} : Block13) ≠ b := fun h => by rw [← h, card_pair hvne.symm] at hb3ge; omega
        have hsub : ({z, v} : Block13) ⊆ {z, v} ∩ b :=
          insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hzb⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hvb⟩))
        have hle := (card_le_card hsub).trans (hlin _ heL b hbL hne)
        rw [card_pair hvne.symm] at hle; omega
      dsimp only [EQQ, Ext, L3, Q, F] at hL hqz hqv hdz_le hdv_ge1 hd4v
      rw [hdv0, hdz] at hge
      refine ⟨?_, ?_, ?_, hno_zv⟩
      · dsimp only [Ext, L3, Q, F]; omega
      · dsimp only [Ext, L3, Q, F]; omega
      · dsimp only [Ext, L3, Q, F]; omega
    obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < S_leaves.card from hk_pos)
    have hdz_eq : (Ext.filter fun b => z ∈ b).card = 5 - k := (hleaf_props v0 hv0).2.2.1
    let Ext' := Ext.filter fun b => z ∉ b
    have hExt'_le : Ext'.card ≤ k + 1 := by
      have hsp := card_filter_add_card_filter_not (s := Ext) (p := fun b => z ∈ b)
      dsimp only [Ext']; omega
    -- Double-count 3 * k = ∑_{b ∈ Ext'} (b ∩ S_leaves).card!
    have hsum_3k : ∑ b ∈ Ext', (b ∩ S_leaves).card = 3 * k := by
      have h1 : ∑ b ∈ Ext', (b ∩ S_leaves).card = ∑ v ∈ S_leaves, (Ext'.filter fun b => v ∈ b).card := by
        calc ∑ b ∈ Ext', (b ∩ S_leaves).card
            = ∑ b ∈ Ext', (S_leaves.filter fun v => v ∈ b).card := sum_congr rfl fun b _ => by
                congr 1; ext v; simp only [mem_inter, mem_filter]; tauto
          _ = ∑ v ∈ S_leaves, (Ext'.filter fun b => v ∈ b).card := by simp_rw [card_filter]; exact sum_comm
      rw [h1]
      have h2 : ∀ v ∈ S_leaves, (Ext'.filter fun b => v ∈ b).card = 3 := fun v hv => by
        have heq : Ext'.filter (fun b => v ∈ b) = Ext.filter fun b => v ∈ b := by
          ext b; simp only [Ext', mem_filter]
          exact ⟨fun ⟨⟨hb, _⟩, hvb⟩ => ⟨hb, hvb⟩,
            fun ⟨hb, hvb⟩ => ⟨⟨hb, fun hzb => (hleaf_props v hv).2.2.2 b hb ⟨hzb, hvb⟩⟩, hvb⟩⟩
        rw [heq]; exact (hleaf_props v hv).1
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    -- For every b ∈ Ext', (b ∩ S_leaves).card ≤ b.card - 1 (and ≤ k)!
    have hbS_le : ∀ b ∈ Ext', (b ∩ S_leaves).card ≤ b.card - 1 := fun b hb => by
      by_cases hemp : (b ∩ S_leaves).Nonempty
      · obtain ⟨v, hv⟩ := hemp
        have hvS : v ∈ S_leaves := (mem_inter.mp hv).2
        have hvb : v ∈ b := (mem_inter.mp hv).1
        have hdin0 := (hleaf_props v hvS).2.1
        have hnotQ : ¬ b ⊆ Q := fun hsq => by
          have hpos : 1 ≤ (Ext.filter fun b' => v ∈ b' ∧ b' ⊆ Q).card :=
            card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, hvb, hsq⟩⟩
          omega
        obtain ⟨f, hfb, hfnotQ⟩ := Finset.not_subset.mp hnotQ
        have hfnS : f ∉ S_leaves := fun hfS => hfnotQ (mem_of_mem_erase (mem_filter.mp hfS).1)
        have hsub : b ∩ S_leaves ⊆ b.erase f := fun x hx =>
          mem_erase.mpr ⟨fun h => hfnS (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hfb])
      · rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, card_empty]; omega
    -- Contradiction for every k ∈ {1, 2, 3, 4, 5}!
    by_cases hk1 : k = 1
    · have hle : ∑ b ∈ Ext', (b ∩ S_leaves).card ≤ Ext'.card := by
        calc _ ≤ ∑ _b ∈ Ext', 1 := sum_le_sum fun b _ => (card_le_card inter_subset_right).trans (by omega)
          _ = Ext'.card := by simp
      omega
    · by_cases hk2 : k = 2
      · have h2_le1 : (Ext'.filter fun b => 2 ≤ (b ∩ S_leaves).card).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb; by_contra hne
          have h2a := (mem_filter.mp ha).2; have h2b := (mem_filter.mp hb).2
          have haS : a ∩ S_leaves = S_leaves := eq_of_subset_of_card_le inter_subset_right (by omega)
          have hbS : b ∩ S_leaves = S_leaves := eq_of_subset_of_card_le inter_subset_right (by omega)
          have hsub : S_leaves ⊆ a ∩ b := fun x hx =>
            mem_inter.mpr ⟨(mem_inter.mp (haS.symm ▸ hx)).1, (mem_inter.mp (hbS.symm ▸ hx)).1⟩
          have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1
            b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).1 hne)
          omega
        have hle : ∑ b ∈ Ext', (b ∩ S_leaves).card ≤ Ext'.card + (Ext'.filter fun b => 2 ≤ (b ∩ S_leaves).card).card := by
          calc ∑ b ∈ Ext', (b ∩ S_leaves).card
              ≤ ∑ b ∈ Ext', (1 + if 2 ≤ (b ∩ S_leaves).card then 1 else 0) := sum_le_sum fun b _ => by
                have h2 : (b ∩ S_leaves).card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
                split_ifs <;> omega
            _ = Ext'.card + ∑ b ∈ Ext', (if 2 ≤ (b ∩ S_leaves).card then 1 else 0) := by
                rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
            _ = Ext'.card + (Ext'.filter fun b => 2 ≤ (b ∩ S_leaves).card).card := by rw [← card_filter]
        omega
      · by_cases hk3 : k = 3
        · by_cases hex3 : ∃ b0 ∈ Ext', 3 ≤ (b0 ∩ S_leaves).card
          · obtain ⟨b0, hb0, h30⟩ := hex3
            have hb0S : b0 ∩ S_leaves = S_leaves := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hrest : ∀ b ∈ Ext'.erase b0, (b ∩ S_leaves).card ≤ 1 := fun b hb => by
              have hsub : b ∩ S_leaves ⊆ b ∩ b0 := fun x hx =>
                mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (hb0S.symm ▸ (mem_inter.mp hx).2)).1⟩
              exact (card_le_card hsub).trans (hlin b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase hb)).1).1).1
                b0 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb0).1).1).1 (mem_erase.mp hb).1)
            have hsp := add_sum_erase Ext' (fun b => (b ∩ S_leaves).card) hb0
            have hsum_r : ∑ b ∈ Ext'.erase b0, (b ∩ S_leaves).card ≤ (Ext'.erase b0).card := by
              calc _ ≤ ∑ _b ∈ Ext'.erase b0, 1 := sum_le_sum hrest
                _ = (Ext'.erase b0).card := by simp
            have h30_le : (b0 ∩ S_leaves).card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
            rw [card_erase_of_mem hb0] at hsum_r; omega
          · push Not at hex3
            have hle : ∑ b ∈ Ext', (b ∩ S_leaves).card ≤ 2 * Ext'.card := by
              calc _ ≤ ∑ _b ∈ Ext', 2 := sum_le_sum fun b hb => by have := hex3 b hb; omega
                _ = 2 * Ext'.card := by rw [sum_const, smul_eq_mul, mul_comm]
            omega
        · by_cases hk4 : k = 4
          · have h3_le1 : (Ext'.filter fun b => 3 ≤ (b ∩ S_leaves).card).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb; by_contra hne
              have h3a := (mem_filter.mp ha).2; have h3b := (mem_filter.mp hb).2
              have hun : ((a ∩ S_leaves) ∪ (b ∩ S_leaves)).card ≤ 4 :=
                (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by omega)
              have hint : ((a ∩ S_leaves) ∩ (b ∩ S_leaves)).card ≤ 1 :=
                (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
                  (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
                  (hlin a (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1
                    b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).1 hne)
              have := card_union_add_card_inter (a ∩ S_leaves) (b ∩ S_leaves); omega
            have hle : ∑ b ∈ Ext', (b ∩ S_leaves).card ≤ 2 * Ext'.card + (Ext'.filter fun b => 3 ≤ (b ∩ S_leaves).card).card := by
              calc ∑ b ∈ Ext', (b ∩ S_leaves).card
                  ≤ ∑ b ∈ Ext', (2 + if 3 ≤ (b ∩ S_leaves).card then 1 else 0) := sum_le_sum fun b hb => by
                    have h3 : (b ∩ S_leaves).card ≤ 3 := (hbS_le b hb).trans
                      (by have := hb4 b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).1; omega)
                    split_ifs <;> omega
                _ = 2 * Ext'.card + (Ext'.filter fun b => 3 ≤ (b ∩ S_leaves).card).card := by
                    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
            omega
          · have hk5 : k = 5 := by omega
            have h4_le2 : (Ext'.filter fun b => b.card = 4).card ≤ 2 := by
              have hsub : Ext'.filter (fun b => b.card = 4) ⊆ {b₁, b₂} := fun b hb => by
                have hbL := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).1
                have hc4 := (mem_filter.mp hb).2
                by_contra hnot
                have hne1 : b ≠ b₁ := fun h => hnot (h ▸ mem_insert_self _ _)
                have hne2 : b ≠ b₂ := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
                have := hb3 b hbL hne1 hne2; omega
              exact (card_le_card hsub).trans (by rw [card_pair hb12])
            have hle : ∑ b ∈ Ext', (b ∩ S_leaves).card ≤ 2 * Ext'.card + (Ext'.filter fun b => b.card = 4).card := by
              calc ∑ b ∈ Ext', (b ∩ S_leaves).card
                  ≤ ∑ b ∈ Ext', (2 + if b.card = 4 then 1 else 0) := sum_le_sum fun b hb => by
                    have hle1 := hbS_le b hb
                    have hle4 := hb4 b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).1
                    split_ifs <;> omega
                _ = 2 * Ext'.card + (Ext'.filter fun b => b.card = 4).card := by
                    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
            omega)
  exact ⟨col, fun e he => (mem_filter.mp (hcolL e he)).2, hcolP⟩

/-- Greedy injective assignment from `A` into `β` when every `u ∈ A` has at least `A.card` allowed targets. -/
lemma greedy_inj_of_card_ge {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (A : Finset α) (avail : α → Finset β)
    (hge : ∀ u ∈ A, A.card ≤ (avail u).card) :
    ∃ f : α → β, (∀ u ∈ A, f u ∈ avail u) ∧ Set.InjOn f (A : Set α) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset α, S.card = n → (∀ u ∈ S, S.card ≤ (avail u).card) →
      ∃ f : α → β, (∀ u ∈ S, f u ∈ avail u) ∧ Set.InjOn f (S : Set α) from
    h A.card A rfl hge
  intro n
  induction n with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := card_eq_zero.mp hS
    exact ⟨fun _ => default, fun _ h => absurd (hSe ▸ h) (notMem_empty _),
      fun _ h => absurd (hSe ▸ mem_coe.mp h) (notMem_empty _)⟩
  | succ n ih =>
    intro S hSn hSge
    obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < S.card)
    have hcard' : (S.erase u0).card = n := by rw [card_erase_of_mem hu0, hSn]; omega
    obtain ⟨f0, hf0m, hf0i⟩ := ih (S.erase u0) hcard' (fun u hu =>
      (by rw [hcard']; omega : (S.erase u0).card ≤ S.card).trans (hSge u (mem_of_mem_erase hu)))
    let used : Finset β := (S.erase u0).image f0
    have hused_lt : used.card < (avail u0).card := by
      have h1 : used.card ≤ (S.erase u0).card := card_image_le
      have h2 := hSge u0 hu0
      omega
    have hex : ∃ y ∈ avail u0, y ∉ used := by
      by_contra hall; push Not at hall
      have := card_le_card (show avail u0 ⊆ used from hall); omega
    obtain ⟨y0, hy0m, hy0u⟩ := hex
    refine ⟨fun u => if u = u0 then y0 else f0 u, fun u hu => ?_, fun u1 h1 u2 h2 heq => ?_⟩
    · dsimp only; by_cases h : u = u0
      · subst h; rw [if_pos rfl]; exact hy0m
      · rw [if_neg h]; exact hf0m u (mem_erase.mpr ⟨h, hu⟩)
    · dsimp only at heq
      by_cases h10 : u1 = u0 <;> by_cases h20 : u2 = u0
      · exact h10.trans h20.symm
      · subst h10; rw [if_pos rfl, if_neg h20] at heq
        exact absurd (heq ▸ mem_image_of_mem f0 (mem_erase.mpr ⟨h20, mem_coe.mp h2⟩)) hy0u
      · subst h20; rw [if_neg h10, if_pos rfl] at heq
        exact absurd (heq.symm ▸ mem_image_of_mem f0 (mem_erase.mpr ⟨h10, mem_coe.mp h1⟩)) hy0u
      · rw [if_neg h10, if_neg h20] at heq
        exact hf0i (mem_coe.mpr (mem_erase.mpr ⟨h10, mem_coe.mp h1⟩))
          (mem_coe.mpr (mem_erase.mpr ⟨h20, mem_coe.mp h2⟩)) heq

set_option maxHeartbeats 1600000 in
/-- Stage 2 + full closer for `k_4 = 0` (`b₁, b₂ ∈ Ext`, `k = 7`, Hall-pass `∀ c, |Ext_c| ≤ 1`). -/
lemma close_fano_stage2_k7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1nC : b₁ ∉ C) (hb2nC : b₂ ∉ C)
    (eC : ↑C ≃ Fin 7) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_C : ∀ B (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = eC ⟨B, hB⟩)
    (hExt_le1 : ∀ c : Fin 7, ((L.filter fun b => 3 ≤ b.card) \ C |>.filter fun D =>
      ∃ hD : D ∈ L.filter fun b => 3 ≤ b.card, c3 ⟨D, hD⟩ = c).card ≤ 1) :
    False := by
  let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  let Q := Finset.univ \ F
  let L3 := L.filter fun b => 3 ≤ b.card
  let Ext := L3 \ C
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
  let S (c : Fin 7) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by
    rw [card_sdiff_of_subset hCL, hC7]; omega
  have hb1E : b₁ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, hb1nC⟩
  have hb2E : b₂ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, hb2nC⟩
  have hC_sub_F : ∀ B ∈ C, B ⊆ F := fun B hBC => by
    have hBL := (mem_filter.mp (hCL hBC)).1
    have hB3 : B.card = 3 := by
      have := hb3 B hBL (fun h => hb1nC (h ▸ hBC)) (fun h => hb2nC (h ▸ hBC))
      have := (mem_filter.mp (hCL hBC)).2; omega
    have heq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBF3 B hBC, hB3])
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  have hno_in_F := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).2
  -- Step 1: Stage 1 coloring of EQQ in Fin 7!
  obtain ⟨col, hcol_disj, hcol_prop⟩ := eqq_color_k4_0 L hsize hlin hcov hb4 hL3_le13
    b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1nC hb2nC c3
  -- Step 2: Pick s ∈ Q (outside b₁ ∪ b₂ if possible) so every u ∈ Q \ {s} lies in b₁ ∪ b₂!
  have hQ_sdiff_le1 : (Q \ (b₁ ∪ b₂)).card ≤ 1 := by
    have hbQ : ∀ b ∈ ({b₁, b₂} : Finset Block13), 3 ≤ (b ∩ Q).card := fun b hb => by
      have hdj : Disjoint (b ∩ Q) (b ∩ F) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : (b ∩ Q) ∪ (b ∩ F) = b := by
        ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases hx : x ∈ F <;> simp [hx]
      have hpart : (b ∩ Q).card + (b ∩ F).card = b.card := by rw [← card_union_of_disjoint hdj, hun]
      rcases (by simpa using hb : b = b₁ ∨ b = b₂) with h | h
      · subst h; have h1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_filter.mpr ⟨hb1L, by omega⟩) hb1nC; omega
      · subst h; have h1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_filter.mpr ⟨hb2L, by omega⟩) hb2nC; omega
    have h1 := hbQ b₁ (mem_insert_self _ _)
    have h2 := hbQ b₂ (mem_insert_of_mem (mem_singleton_self _))
    have hint : ((b₁ ∩ Q) ∩ (b₂ ∩ Q)).card ≤ 1 :=
      (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
        (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans (hlin b₁ hb1L b₂ hb2L hb12)
    have hun_ge5 : 5 ≤ ((b₁ ∩ Q) ∪ (b₂ ∩ Q)).card := by
      have := card_union_add_card_inter (b₁ ∩ Q) (b₂ ∩ Q); omega
    have hsub : (b₁ ∩ Q) ∪ (b₂ ∩ Q) ⊆ Q ∩ (b₁ ∪ b₂) := fun x hx => by
      rcases mem_union.mp hx with h | h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).2, mem_union_left _ (mem_inter.mp h).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h).2, mem_union_right _ (mem_inter.mp h).1⟩
    have hsd := card_sdiff_add_card_inter Q (b₁ ∪ b₂)
    have := card_le_card hsub; omega
  have hQne : Q.Nonempty := card_pos.mp (by omega)
  have hex_s : ∃ s ∈ Q, ∀ u ∈ Q, u ≠ s → u ∈ b₁ ∪ b₂ := by
    by_cases hne : (Q \ (b₁ ∪ b₂)).Nonempty
    · obtain ⟨s, hs⟩ := hne
      refine ⟨s, (mem_sdiff.mp hs).1, fun u huQ hus => ?_⟩
      by_contra hun
      have hu_sdiff : u ∈ Q \ (b₁ ∪ b₂) := mem_sdiff.mpr ⟨huQ, hun⟩
      have h2 : 2 ≤ (Q \ (b₁ ∪ b₂)).card := by
        rw [← card_pair hus]; exact card_le_card (insert_subset hu_sdiff (singleton_subset_iff.mpr hs))
      omega
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨s, hs⟩ := hQne
      refine ⟨s, hs, fun u huQ _ => ?_⟩
      by_contra hun; exact notMem_empty u (hne ▸ mem_sdiff.mpr ⟨huQ, hun⟩)
  obtain ⟨s, hsQ, hu_in_b12⟩ := hex_s
  -- Step 3: Q-degrees, Ext_F, forbid_Q, need, weight!
  let ExtF := Ext.filter fun b => ¬ b ⊆ Q
  have hExtF_le6 : ExtF.card ≤ 6 := (card_le_card (filter_subset _ _)).trans hExt_le6
  have hExtF_Q_ge2 : ∀ D ∈ ExtF, 2 ≤ (D ∩ Q).card := fun D hD => by
    have hDE := (mem_filter.mp hD).1
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hDge3 := (mem_filter.mp hDL3).2
    have hF1 : (D ∩ F).card ≤ 1 := hDF1 D hDL3 hDnC
    have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (D ∩ Q) ∪ (D ∩ F) = D := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (D ∩ Q).card + (D ∩ F).card = D.card := by rw [← card_union_of_disjoint hdj, hun]
    omega
  have hExtF_F_eq1 : ∀ D ∈ ExtF, (D ∩ F).card = 1 := fun D hD => by
    have hDE := (mem_filter.mp hD).1; have hnotQ := (mem_filter.mp hD).2
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hF1 : (D ∩ F).card ≤ 1 := hDF1 D hDL3 hDnC
    obtain ⟨f, hfD, hfnQ⟩ := Finset.not_subset.mp hnotQ
    have hfF : f ∈ F := by by_contra h; exact hfnQ (mem_sdiff.mpr ⟨mem_univ f, h⟩)
    have hpos : 1 ≤ (D ∩ F).card := card_pos.mpr ⟨f, mem_inter.mpr ⟨hfD, hfF⟩⟩
    omega
  let dExtF (u : Fin 13) : ℕ := (ExtF.filter fun b => u ∈ b).card
  have hdQF_eq : ∀ u ∈ Q, (EQF.filter fun e => u ∈ e).card + dExtF u = 7 := fun u huQ => by
    have h2 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).2
    have hC0 : (C.filter fun b => u ∈ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro B hB; exact (mem_sdiff.mp huQ).2 (hC_sub_F B (mem_filter.mp hB).1 (mem_filter.mp hB).2)
    have hd_eq : (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q) = ExtF.filter fun b => u ∈ b := by
      ext b; simp only [ExtF, mem_filter]; tauto
    dsimp only [EQF, dExtF]
    rw [← hd_eq]
    dsimp only [Ext, L3, Q, F] at h2 ⊢
    omega
  let forbidQ (u : Fin 13) : Finset (Fin 7) :=
    Finset.univ.filter fun c => u ∈ S c ∨ ∃ e ∈ EQQ, u ∈ e ∧ col e = c
  have hforbidQ_le : ∀ u ∈ Q, (forbidQ u).card ≤ 5 - (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card -
      (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := fun u huQ => by
    let f1 : Finset (Fin 7) := (Ext.filter fun b => u ∈ b).attach.image fun b =>
      c3 ⟨b.1, (mem_sdiff.mp (mem_filter.mp b.2).1).1⟩
    let f2 : Finset (Fin 7) := (EQQ.filter fun e => u ∈ e).image col
    have hsub : forbidQ u ⊆ f1 ∪ f2 := fun c hc => by
      rcases (mem_filter.mp hc).2 with hS | ⟨e, he, hue, hce⟩
      · obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp hS
        obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
        have hbnC : b ∉ C := fun hBC => (mem_sdiff.mp huQ).2 (hC_sub_F b hBC hub)
        exact mem_union_left _ (mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbnC⟩, hub⟩⟩, mem_attach _ _, hcb⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hue⟩, hce⟩)
    have hc1 : f1.card ≤ (Ext.filter fun b => u ∈ b).card := card_image_le.trans (by rw [card_attach])
    have hc2 : f2.card ≤ (EQQ.filter fun e => u ∈ e).card := card_image_le
    have hle := (card_le_card hsub).trans ((card_union_le f1 f2).trans (Nat.add_le_add hc1 hc2))
    have h1 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).1
    dsimp only [EQQ, Ext, L3, Q, F] at h1 hle ⊢
    omega
  let needQ (u : Fin 13) : ℕ := if u = s then (if dExtF u = 0 then 1 else 0) else 2 - min 2 (dExtF u)
  -- Key property for u ∈ Q \ {s}: d4(u) ≥ 1, and if dExtF(u) = 0 then d_in(u) ≥ 1 too!
  have hd4_ge1 : ∀ u ∈ Q, u ≠ s → 1 ≤ (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := fun u huQ hus => by
    rcases mem_union.mp (hu_in_b12 u huQ hus) with h | h
    · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1E, h, hb1c⟩⟩
    · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2c⟩⟩
  have hdin_ge1_of_d0 : ∀ u ∈ Q, u ≠ s → dExtF u = 0 →
      1 ≤ (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := fun u huQ hus hd0 => by
    rcases mem_union.mp (hu_in_b12 u huQ hus) with h | h
    · have hb1Q : b₁ ⊆ Q := by
        by_contra hnot
        have : 1 ≤ dExtF u := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1E, hnot⟩, h⟩⟩
        omega
      exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1E, h, hb1Q⟩⟩
    · have hb2Q : b₂ ⊆ Q := by
        by_contra hnot
        have : 1 ≤ dExtF u := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2E, hnot⟩, h⟩⟩
        omega
      exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2Q⟩⟩
  -- Weight w(c) = (S c ∩ F).card ∈ {3, 4}!
  let w (c : Fin 7) : ℕ := (S c ∩ F).card
  have hw_eq : ∀ c : Fin 7, w c = 3 + (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card := fun c => by
    let Bc := (eC.symm c).1
    have hBcC : Bc ∈ C := (eC.symm c).2
    have hBc_col : c3 ⟨Bc, hCL hBcC⟩ = c := by simpa [Bc] using hc3_C Bc hBcC
    let Ec := ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c
    have hEc_le1 : Ec.card ≤ 1 :=
      (card_le_card (fun D hD => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hD).1).1, (mem_filter.mp hD).2⟩)).trans (hExt_le1 c)
    have hScF_eq : S c ∩ F = (Bc ∩ F) ∪ (Ec.biUnion fun D => D ∩ F) := by
      ext v; simp only [S, Ec, mem_inter, mem_biUnion, mem_filter, mem_union, id]
      constructor
      · rintro ⟨⟨b, ⟨hbL3, _, hcb⟩, hvb⟩, hvF⟩
        by_cases hbC : b ∈ C
        · left
          have hbeq : b = Bc := by
            have h1 := hc3_C b hbC
            have h2 : eC ⟨b, hbC⟩ = c := h1.symm.trans hcb
            have h3 := congrArg (fun x => (eC.symm x).1) h2
            simpa [Bc] using h3
          exact ⟨hbeq ▸ hvb, hvF⟩
        · right
          have hbE : b ∈ Ext := mem_sdiff.mpr ⟨hbL3, hbC⟩
          have hbnotQ : ¬ b ⊆ Q := fun hsq => (mem_sdiff.mp (hsq hvb)).2 hvF
          exact ⟨b, ⟨mem_filter.mpr ⟨hbE, hbnotQ⟩, hbL3, hcb⟩, hvb, hvF⟩
      · rintro (⟨hvB, hvF⟩ | ⟨D, ⟨hDF, hDL3, hcD⟩, hvD, hvF⟩)
        · exact ⟨⟨Bc, ⟨hCL hBcC, hCL hBcC, hBc_col⟩, hvB⟩, hvF⟩
        · exact ⟨⟨D, ⟨hDL3, hDL3, hcD⟩, hvD⟩, hvF⟩
    have hdj : Disjoint (Bc ∩ F) (Ec.biUnion fun D => D ∩ F) := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨D, hDEc, hvDF⟩ := mem_biUnion.mp h2
      have hDL3 := (mem_filter.mp hDEc).2.choose
      have hcD := (mem_filter.mp hDEc).2.choose_spec
      have hDnC := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hDEc).1).1).2
      have hne : (⟨Bc, hCL hBcC⟩ : ↑L3) ≠ ⟨D, hDL3⟩ := fun h => hDnC (Subtype.mk.inj h ▸ hBcC)
      exact hc3_prop _ _ hne ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp hvDF).1⟩⟩ (hBc_col.trans hcD.symm)
    have hpw : (Ec : Set Block13).PairwiseDisjoint (fun D => D ∩ F) := fun D1 h1 D2 h2 hne => by
      have h12 : D1 = D2 := Finset.card_le_one.mp hEc_le1 D1 h1 D2 h2
      exact absurd h12 hne
    have hEc_card : (Ec.biUnion fun D => D ∩ F).card = Ec.card := by
      rw [card_biUnion hpw]
      calc ∑ D ∈ Ec, (D ∩ F).card = ∑ _D ∈ Ec, 1 := sum_congr rfl fun D hD => hExtF_F_eq1 D (mem_filter.mp hD).1
        _ = Ec.card := by simp
    dsimp only [w]
    rw [hScF_eq, card_union_of_disjoint hdj, hEc_card]
    have h3 : (Bc ∩ F).card = 3 := hBF3 Bc hBcC
    rw [h3]
  have hw_le4 : ∀ c : Fin 7, w c ≤ 4 := fun c => by
    have h1 := hw_eq c
    have h2 : (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1 :=
      (card_le_card (fun D hD => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hD).1).1, (mem_filter.mp hD).2⟩)).trans (hExt_le1 c)
    omega
  have hw_sum : ∑ c : Fin 7, w c = 21 + ExtF.card := by
    have h1 : ∑ c : Fin 7, w c = ∑ c : Fin 7, (3 + (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card) :=
      sum_congr rfl fun c _ => hw_eq c
    rw [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    have hbi : ExtF.card = ∑ c : Fin 7, (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card := by
      rw [← card_biUnion]
      · congr 1; ext D; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hD => ⟨c3 ⟨D, (mem_sdiff.mp (mem_filter.mp hD).1).1⟩, hD, (mem_sdiff.mp (mem_filter.mp hD).1).1, rfl⟩,
          fun ⟨_, hD, _⟩ => hD⟩
      · intro c1 _ c2 _ hne
        exact disjoint_left.mpr fun D h1 h2 => by
          obtain ⟨_, hL1, hc1⟩ := mem_filter.mp h1
          obtain ⟨_, hL2, hc2⟩ := mem_filter.mp h2
          exact hne (hc1.symm.trans hc2)
    omega
  -- Key arithmetic bound: if ∑ u ∈ Q, needQ u ≥ 9 then ExtF.card ≤ 1!
  have hneed_ExtF : 9 ≤ ∑ u ∈ Q, needQ u → ExtF.card ≤ 1 := fun hge9 => by
    let Qpos := Q.filter fun u => 1 ≤ dExtF u
    have hQpos_le2 : Qpos.card ≤ 2 := by
      let Q0 := Q.filter fun u => dExtF u = 0
      have hsp := card_filter_add_card_filter_not (s := Q) (p := fun u => dExtF u = 0)
      have hpos_eq : Q.filter (fun u => ¬ dExtF u = 0) = Qpos := by
        ext u; simp only [Qpos, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [hpos_eq, hQ6] at hsp
      change Q0.card + Qpos.card = 6 at hsp
      have hsum_le : ∑ u ∈ Q, needQ u + 1 ≤ 2 * Q0.card + Qpos.card := by
        have hdj : Disjoint Q0 Qpos := disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hun : Q0 ∪ Qpos = Q := by
          ext u; simp only [Q0, Qpos, mem_union, mem_filter]
          exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
            fun hu => by by_cases h : dExtF u = 0; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, by omega⟩⟩
        rw [← hun, sum_union hdj]
        have hs0 : ∑ u ∈ Q0, needQ u + (if s ∈ Q0 then 1 else 0) ≤ 2 * Q0.card := by
          by_cases hs0m : s ∈ Q0
          · rw [if_pos hs0m, ← add_sum_erase Q0 needQ hs0m]
            have hns : needQ s = 1 := by
              have hds : dExtF s = 0 := (mem_filter.mp hs0m).2
              simp [needQ, hds]
            have hrest : ∑ u ∈ Q0.erase s, needQ u ≤ 2 * (Q0.erase s).card := by
              calc _ ≤ ∑ _u ∈ Q0.erase s, 2 := sum_le_sum fun u _ => by dsimp only [needQ]; split_ifs <;> omega
                _ = 2 * (Q0.erase s).card := by rw [sum_const, smul_eq_mul, mul_comm]
            have hce := card_erase_of_mem hs0m
            have hpos : 1 ≤ Q0.card := card_pos.mpr ⟨s, hs0m⟩
            omega
          · rw [if_neg hs0m, add_zero]
            calc _ ≤ ∑ _u ∈ Q0, 2 := sum_le_sum fun u _ => by dsimp only [needQ]; split_ifs <;> omega
              _ = 2 * Q0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hsp' : ∑ u ∈ Qpos, needQ u + (if s ∈ Qpos then 1 else 0) ≤ Qpos.card := by
          by_cases hspm : s ∈ Qpos
          · rw [if_pos hspm, ← add_sum_erase Qpos needQ hspm]
            have hns : needQ s = 0 := by
              have hds : 1 ≤ dExtF s := (mem_filter.mp hspm).2
              simp [needQ]; omega
            have hrest : ∑ u ∈ Qpos.erase s, needQ u ≤ (Qpos.erase s).card := by
              calc _ ≤ ∑ _u ∈ Qpos.erase s, 1 := sum_le_sum fun u hu => by
                    have hdu : 1 ≤ dExtF u := (mem_filter.mp (mem_of_mem_erase hu)).2
                    dsimp only [needQ]; split_ifs <;> omega
                _ = (Qpos.erase s).card := by simp
            have hpos : 1 ≤ Qpos.card := card_pos.mpr ⟨s, hspm⟩
            rw [card_erase_of_mem hspm] at hrest; omega
          · rw [if_neg hspm, add_zero]
            calc _ ≤ ∑ _u ∈ Qpos, 1 := sum_le_sum fun u hu => by
                  have hdu : 1 ≤ dExtF u := (mem_filter.mp hu).2
                  dsimp only [needQ]; split_ifs <;> omega
              _ = Qpos.card := by simp
        by_cases hds0 : dExtF s = 0
        · have hs0m : s ∈ Q0 := mem_filter.mpr ⟨hsQ, hds0⟩
          have hsn : s ∉ Qpos := fun h => by have := (mem_filter.mp h).2; omega
          rw [if_pos hs0m] at hs0; rw [if_neg hsn] at hsp'; omega
        · have hs0n : s ∉ Q0 := fun h => hds0 (mem_filter.mp h).2
          have hspm : s ∈ Qpos := mem_filter.mpr ⟨hsQ, by omega⟩
          rw [if_neg hs0n] at hs0; rw [if_pos hspm] at hsp'; omega
      omega
    -- Every D ∈ ExtF has D ∩ Q ⊆ Qpos and (D ∩ Q).card ≥ 2 -> if ExtF.card ≥ 2 then two distinct D₁, D₂ share Qpos (card 2), contradicting hlin!
    rw [Finset.card_le_one]
    intro D1 hD1 D2 hD2; by_contra hne
    have hsub1 : D1 ∩ Q ⊆ Qpos := fun u hu =>
      mem_filter.mpr ⟨(mem_inter.mp hu).2, card_pos.mpr ⟨D1, mem_filter.mpr ⟨hD1, (mem_inter.mp hu).1⟩⟩⟩
    have hsub2 : D2 ∩ Q ⊆ Qpos := fun u hu =>
      mem_filter.mpr ⟨(mem_inter.mp hu).2, card_pos.mpr ⟨D2, mem_filter.mpr ⟨hD2, (mem_inter.mp hu).1⟩⟩⟩
    have hge1 := hExtF_Q_ge2 D1 hD1; have hge2 := hExtF_Q_ge2 D2 hD2
    have hQpos_ge2 : 2 ≤ Qpos.card := hge1.trans (card_le_card hsub1)
    have heq1 : D1 ∩ Q = Qpos := eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : D2 ∩ Q = Qpos := eq_of_subset_of_card_le hsub2 (by omega)
    have hsub12 : Qpos ⊆ D1 ∩ D2 := fun u hu =>
      mem_inter.mpr ⟨(mem_inter.mp (heq1.symm ▸ hu)).1, (mem_inter.mp (heq2.symm ▸ hu)).1⟩
    have hL1 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD1).1).1).1
    have hL2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD2).1).1).1
    have hle := (card_le_card hsub12).trans (hlin D1 hL1 D2 hL2 hne)
    omega
  -- Step 4: Weighted lex schedule on Q (indexed by Fin 6) into Fin 7!
  let eQ : Fin 6 ≃ ↑Q := (Q.equivFin.trans (finCongr hQ6)).symm
  let forbid6 : Fin 6 → Finset (Fin 7) := fun i => forbidQ (eQ i).1
  let need6 : Fin 6 → ℕ := fun i => needQ (eQ i).1
  have hfeas6 : ∀ i : Fin 6, need6 i + (forbid6 i).card ≤ 7 := fun i => by
    have hiQ := (eQ i).2
    have hf := hforbidQ_le (eQ i).1 hiQ
    dsimp only [need6, forbid6, needQ]
    split_ifs <;> omega
  obtain ⟨sched, hsched_c, hsched_d, hcut, _⟩ :=
    exists_weighted_lex_schedule forbid6 need6 w (fun _ _ => 0) hfeas6
  let load (c : Fin 7) : ℕ := (Finset.univ.filter fun i : Fin 6 => c ∈ sched i).card + w c
  have hsum_need6 : ∑ i : Fin 6, need6 i = ∑ u ∈ Q, needQ u := by
    calc ∑ i : Fin 6, needQ (eQ i).1 = ∑ u : ↑Q, needQ u.1 := Equiv.sum_comp eQ (fun u : ↑Q => needQ u.1)
      _ = ∑ u ∈ Q, needQ u := Finset.sum_coe_sort Q needQ
  have hsum_need_le11 : ∑ u ∈ Q, needQ u ≤ 11 := by
    rw [← add_sum_erase Q needQ hsQ]
    have hns : needQ s ≤ 1 := by dsimp only [needQ]; split_ifs <;> omega
    have hrest : ∑ u ∈ Q.erase s, needQ u ≤ 2 * (Q.erase s).card := by
      calc _ ≤ ∑ _u ∈ Q.erase s, 2 := sum_le_sum fun u _ => by dsimp only [needQ]; split_ifs <;> omega
        _ = 2 * (Q.erase s).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_erase_of_mem hsQ, hQ6] at hrest; omega
  have hsum_load : ∑ c : Fin 7, load c = ∑ u ∈ Q, needQ u + (21 + ExtF.card) := by
    have h1 : ∑ c : Fin 7, load c = (∑ c : Fin 7, (Finset.univ.filter fun i : Fin 6 => c ∈ sched i).card) + ∑ c : Fin 7, w c :=
      sum_add_distrib
    have h2 : ∑ c : Fin 7, (Finset.univ.filter fun i : Fin 6 => c ∈ sched i).card = ∑ i : Fin 6, (sched i).card := by
      simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, h2, sum_congr rfl (fun i _ => hsched_c i), hsum_need6, hw_sum]
  -- Prove ∀ c : Fin 7, load c ≤ 6!
  have hload_le6 : ∀ c : Fin 7, load c ≤ 6 := by
    by_contra hgt; push Not at hgt
    obtain ⟨c_hi, hc_hi⟩ := hgt
    have hex_lo : ∃ c_lo : Fin 7, load c_lo ≤ 5 := by
      by_contra hall; push Not at hall
      have hge43 : 43 ≤ ∑ c : Fin 7, load c := by
        rw [← add_sum_erase Finset.univ load (mem_univ c_hi)]
        have hrest : 6 * (Finset.univ.erase c_hi).card ≤ ∑ c ∈ Finset.univ.erase c_hi, load c := by
          calc 6 * (Finset.univ.erase c_hi).card = ∑ _c ∈ Finset.univ.erase c_hi, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun c _ => hall c
        rw [card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin] at hrest
        omega
      omega
    obtain ⟨c_lo, hc_lo⟩ := hex_lo
    obtain ⟨R, hhiR, hlonR, hRge6, hRcut⟩ := hcut c_hi c_lo (by dsimp only [load] at hc_hi hc_lo ⊢; omega)
    have hcut_bd : ∀ i : Fin 6, (sched i ∩ R).Nonempty →
        (sched i ∩ R).card + (7 - (forbid6 i).card - need6 i) ≤ R.card := fun i hne => by
      obtain ⟨c0, hc0⟩ := hne
      have hsub1 : (Finset.univ \ forbid6 i) \ sched i ⊆ R := fun c hc => by
        by_contra hcnR
        rcases hRcut c0 (mem_inter.mp hc0).2 i (mem_inter.mp hc0).1 c hcnR with hS | hF
        · exact (mem_sdiff.mp hc).2 hS
        · exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2 hF
      have hdj : Disjoint (sched i ∩ R) ((Finset.univ \ forbid6 i) \ sched i) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
      have hsub : (sched i ∩ R) ∪ ((Finset.univ \ forbid6 i) \ sched i) ⊆ R :=
        union_subset inter_subset_right hsub1
      have hcard_u : ((Finset.univ \ forbid6 i) \ sched i).card = 7 - (forbid6 i).card - need6 i := by
        have hSsub : sched i ⊆ Finset.univ \ forbid6 i := fun c hc =>
          mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp (hsched_d i) hc⟩
        rw [card_sdiff_of_subset hSsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hsched_c i]
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdj, hcard_u] at hle
      exact hle
    have hsumR_ge : 6 * R.card + 1 ≤ ∑ c ∈ R, load c := by
      rw [← add_sum_erase R load hhiR]
      have hrest : 6 * (R.erase c_hi).card ≤ ∑ c ∈ R.erase c_hi, load c := by
        calc 6 * (R.erase c_hi).card = ∑ _c ∈ R.erase c_hi, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => by
              have h1 := hRge6 c (mem_of_mem_erase hc)
              dsimp only [load] at hc_hi ⊢; omega
      have hpos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hhiR⟩
      rw [card_erase_of_mem hhiR] at hrest
      omega
    have hsumR_eq : ∑ c ∈ R, load c = (∑ i : Fin 6, (sched i ∩ R).card) + ∑ c ∈ R, w c := by
      have h1 : ∑ c ∈ R, load c = (∑ c ∈ R, (Finset.univ.filter fun i : Fin 6 => c ∈ sched i).card) + ∑ c ∈ R, w c :=
        sum_add_distrib
      have h2 : ∑ c ∈ R, (Finset.univ.filter fun i : Fin 6 => c ∈ sched i).card = ∑ i : Fin 6, (sched i ∩ R).card := by
        simp_rw [card_filter]; rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]
      rw [h1, h2]
    have hR_le6 : R.card ≤ 6 := by
      have hsub : R ⊆ Finset.univ.erase c_lo := fun c hc => mem_erase.mpr ⟨fun h => hlonR (h ▸ hc), mem_univ c⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hwR_le : ∑ c ∈ R, w c ≤ 4 * R.card := by
      calc _ ≤ ∑ _c ∈ R, 4 := sum_le_sum fun c _ => hw_le4 c
        _ = 4 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hwR_le_ext : ∑ c ∈ R, w c ≤ 3 * R.card + ExtF.card := by
      have h1 : ∑ c ∈ R, w c = ∑ c ∈ R, (3 + (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card) :=
        sum_congr rfl fun c _ => hw_eq c
      rw [h1, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ c ∈ R, (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤
          ∑ c : Fin 7, (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h3 : ∑ c : Fin 7, (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card = ExtF.card := by
        have := hw_sum
        have h4 : ∑ c : Fin 7, w c = 21 + ∑ c : Fin 7, (ExtF.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card := by
          rw [sum_congr rfl (fun c _ => hw_eq c), sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      omega
    have hA_le_need : ∑ i : Fin 6, (sched i ∩ R).card ≤ ∑ u ∈ Q, needQ u := by
      rw [← hsum_need6]
      exact sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (le_of_eq (hsched_c i))
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hhiR⟩
    by_cases hR1 : R.card = 1
    · have hA0 : ∑ i : Fin 6, (sched i ∩ R).card = 0 := sum_eq_zero fun i _ => by
        by_contra hne
        have hpos : (sched i ∩ R).Nonempty := card_pos.mp (by omega)
        have hbd := hcut_bd i hpos
        have hfi := hforbidQ_le (eQ i).1 (eQ i).2
        have hni_le : need6 i ≤ (if (eQ i).1 = s then 1 else 2) := by dsimp only [need6, needQ]; split_ifs <;> omega
        by_cases his : (eQ i).1 = s
        · rw [if_pos his] at hni_le; dsimp only [forbid6] at hbd; omega
        · rw [if_neg his] at hni_le
          have hd4 := hd4_ge1 (eQ i).1 (eQ i).2 his
          by_cases hd0 : dExtF (eQ i).1 = 0
          · have hdin := hdin_ge1_of_d0 (eQ i).1 (eQ i).2 his hd0
            dsimp only [forbid6] at hbd; omega
          · have hni1 : need6 i ≤ 1 := by dsimp only [need6, needQ]; rw [if_neg his]; omega
            dsimp only [forbid6] at hbd; omega
      omega
    · by_cases hR2 : R.card = 2
      · have hA1 : ∑ i : Fin 6, (sched i ∩ R).card ≤ 1 := by
          let is0 : Fin 6 := eQ.symm ⟨s, hsQ⟩
          have his0 : (eQ is0).1 = s := by simp [is0]
          rw [← add_sum_erase Finset.univ (fun i : Fin 6 => (sched i ∩ R).card) (mem_univ is0)]
          have hs_le1 : (sched is0 ∩ R).card ≤ 1 := by
            have hle : (sched is0 ∩ R).card ≤ need6 is0 :=
              (card_le_card inter_subset_left).trans (le_of_eq (hsched_c is0))
            dsimp only [need6, needQ] at hle; rw [his0] at hle; split_ifs at hle <;> omega
          have hrest0 : ∑ i ∈ Finset.univ.erase is0, (sched i ∩ R).card = 0 := sum_eq_zero fun i hi => by
            have hne_s : (eQ i).1 ≠ s := fun h => (mem_erase.mp hi).1 (by
              have : eQ i = ⟨s, hsQ⟩ := Subtype.ext h
              exact (eQ.symm_apply_apply i).symm.trans (congrArg eQ.symm this))
            by_contra hne
            have hpos : (sched i ∩ R).Nonempty := card_pos.mp (by omega)
            have hbd := hcut_bd i hpos
            have hfi := hforbidQ_le (eQ i).1 (eQ i).2
            have hd4 := hd4_ge1 (eQ i).1 (eQ i).2 hne_s
            by_cases hd0 : dExtF (eQ i).1 = 0
            · have hdin := hdin_ge1_of_d0 (eQ i).1 (eQ i).2 hne_s hd0
              have hni2 : need6 i ≤ 2 := by dsimp only [need6, needQ]; rw [if_neg hne_s]; omega
              dsimp only [forbid6] at hbd; omega
            · have hni1 : need6 i ≤ 1 := by dsimp only [need6, needQ]; rw [if_neg hne_s]; omega
              dsimp only [forbid6] at hbd; omega
          omega
        omega
      · by_cases hR3 : R.card = 3
        · have hA6 : ∑ i : Fin 6, (sched i ∩ R).card ≤ 6 := by
            calc _ ≤ ∑ _i : Fin 6, 1 := sum_le_sum fun i _ => by
                  by_cases hne : (sched i ∩ R).Nonempty
                  · have hbd := hcut_bd i hne
                    have hfi := hforbidQ_le (eQ i).1 (eQ i).2
                    by_cases his : (eQ i).1 = s
                    · have hni1 : need6 i ≤ 1 := by dsimp only [need6, needQ]; rw [if_pos his]; split_ifs <;> omega
                      exact (card_le_card inter_subset_left).trans ((le_of_eq (hsched_c i)).trans hni1)
                    · have hd4 := hd4_ge1 (eQ i).1 (eQ i).2 his
                      by_cases hd0 : dExtF (eQ i).1 = 0
                      · have hdin := hdin_ge1_of_d0 (eQ i).1 (eQ i).2 his hd0
                        have hni2 : need6 i ≤ 2 := by dsimp only [need6, needQ]; rw [if_neg his]; omega
                        dsimp only [forbid6] at hbd; omega
                      · have hni1 : need6 i ≤ 1 := by dsimp only [need6, needQ]; rw [if_neg his]; omega
                        exact (card_le_card inter_subset_left).trans ((le_of_eq (hsched_c i)).trans hni1)
                  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, card_empty]; omega
              _ = 6 := by simp
          omega
        · by_cases hneed9 : 9 ≤ ∑ u ∈ Q, needQ u
          · have hExt1 := hneed_ExtF hneed9
            omega
          · omega
  -- Step 5: Match A_c into F \ S_c sequentially for c = 0..6!
  -- Each u ∈ Q has N_QF(u) = {f ∈ F | {u, f} ∈ EQF} of card 7 - dExtF u!
  let NQF (u : Fin 13) : Finset (Fin 13) := F.filter fun f => ({u, f} : Block13) ∈ EQF
  have hNQF_card : ∀ u ∈ Q, (NQF u).card = 7 - dExtF u := fun u huQ => by
    have h1 := hdQF_eq u huQ
    have hbij : (NQF u).card = (EQF.filter fun e => u ∈ e).card := by
      have hmap : (NQF u).image (fun f => ({u, f} : Block13)) = EQF.filter fun e => u ∈ e := by
        ext e; simp only [mem_image, NQF, mem_filter]
        constructor
        · rintro ⟨f, ⟨_, he⟩, rfl⟩; exact ⟨he, mem_insert_self _ _⟩
        · rintro ⟨he, hue⟩
          obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (mem_filter.mp he).2.1
          have hnotQ := (mem_filter.mp he).2.2.1
          have hmemF : ∀ x ∈ e, x ≠ u → x ∈ F := fun x hxe hxu => by
            by_contra hxnF
            apply hnotQ; intro z hz
            have hz' : z = a ∨ z = b := by simpa [heab] using hz
            have hu' : u = a ∨ u = b := by simpa [heab] using hue
            have hx' : x = a ∨ x = b := by simpa [heab] using hxe
            rcases hz' with hz1 | hz1 <;> rcases hu' with hu1 | hu1
            · rw [hz1, ← hu1]; exact huQ
            · have hzx : z = x := by
                rcases hx' with hx1 | hx1
                · exact hz1.trans hx1.symm
                · exact absurd (hx1.trans hu1.symm) hxu
              exact mem_sdiff.mpr ⟨mem_univ _, hzx ▸ hxnF⟩
            · have hzx : z = x := by
                rcases hx' with hx1 | hx1
                · exact absurd (hx1.trans hu1.symm) hxu
                · exact hz1.trans hx1.symm
              exact mem_sdiff.mpr ⟨mem_univ _, hzx ▸ hxnF⟩
            · rw [hz1, ← hu1]; exact huQ
          rcases (by simpa [heab] using hue : u = a ∨ u = b) with rfl | rfl
          · exact ⟨b, ⟨hmemF b (heab ▸ mem_insert_of_mem (mem_singleton_self _)) hab.symm, heab ▸ he⟩, heab.symm⟩
          · exact ⟨a, ⟨hmemF a (heab ▸ mem_insert_self _ _) hab, (heab.trans (pair_comm a u)) ▸ he⟩, (heab.trans (pair_comm a u)).symm⟩
      have hinj : Set.InjOn (fun f => ({u, f} : Block13)) (↑(NQF u) : Set (Fin 13)) := fun a ha b hb heq => by
        dsimp only at heq
        have haF := (mem_filter.mp (mem_coe.mp ha)).1
        have hau : a ≠ u := fun h => (mem_sdiff.mp huQ).2 (h ▸ haF)
        have hmem : a ∈ ({u, b} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using hmem : a = u ∨ a = b) with h | h
        · exact absurd h hau
        · exact h
      rw [← card_image_of_injOn hinj, hmap]
    omega
  -- Build matchings M_QF : Fin 7 → Finset Block13 by induction on step t ≤ 7!
  have hbuild : ∀ t : ℕ, (ht : t ≤ 7) →
      ∃ M : Fin t → Finset Block13,
        (∀ j : Fin t, M j ⊆ EQF) ∧
        (∀ j : Fin t, ∀ e₁ ∈ M j, ∀ e₂ ∈ M j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ j : Fin t, ∀ e ∈ M j, Disjoint e (S ⟨j.1, lt_of_lt_of_le j.2 ht⟩)) ∧
        (∀ j : Fin t, ∀ e ∈ M j, ∀ e' ∈ EQQ, col e' = ⟨j.1, lt_of_lt_of_le j.2 ht⟩ → Disjoint e e') ∧
        (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → Disjoint (M j₁) (M j₂)) ∧
        (∀ i : Fin 6, ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ Finset.univ.biUnion M).card =
          (sched i ∩ (Finset.univ.filter fun c : Fin 7 => c.1 < t)).card) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => by simp⟩
    | succ t ih =>
      intro ht7
      obtain ⟨M, hMsub, hMmatch, hMdisjS, hMdisjE, hMpdisj, hMcnt⟩ := ih (by omega)
      let ct : Fin 7 := ⟨t, by omega⟩
      let Act : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => ct ∈ sched i
      let usedPrev : Finset Block13 := Finset.univ.biUnion M
      let pastF (i : Fin 6) : Finset (Fin 13) := F.filter fun f => ({(eQ i).1, f} : Block13) ∈ usedPrev
      have hpast_le : ∀ i ∈ Act, (pastF i).card ≤ need6 i - 1 := fun i hi => by
        have hct_mem : ct ∈ sched i := (mem_filter.mp hi).2
        have hlt_sub : sched i ∩ (Finset.univ.filter fun c : Fin 7 => c.1 < t) ⊆ (sched i).erase ct := fun c hc =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp (mem_inter.mp hc).2).2; subst h; simp [ct] at this,
            (mem_inter.mp hc).1⟩
        have h1 : ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ usedPrev).card ≤ need6 i - 1 := by
          rw [hMcnt i]
          exact (card_le_card hlt_sub).trans (by rw [card_erase_of_mem hct_mem, hsched_c i])
        have hmap : (pastF i).image (fun f => ({(eQ i).1, f} : Block13)) ⊆
            (EQF.filter fun e => (eQ i).1 ∈ e) ∩ usedPrev := image_subset_iff.mpr fun f hf => by
          have hfU := (mem_filter.mp hf).2
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp hfU
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hMsub j hj, mem_insert_self _ _⟩, hfU⟩
        have hinj : Set.InjOn (fun f => ({(eQ i).1, f} : Block13)) (↑(pastF i) : Set (Fin 13)) := fun a ha b hb heq => by
          dsimp only at heq
          have haF := (mem_filter.mp (mem_coe.mp ha)).1
          have hau : a ≠ (eQ i).1 := fun h => (mem_sdiff.mp (eQ i).2).2 (h ▸ haF)
          have hmem : a ∈ ({(eQ i).1, b} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using hmem : a = (eQ i).1 ∨ a = b) with h | h
          · exact absurd h hau
          · exact h
        have hpast_le_map : (pastF i).card ≤ ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ usedPrev).card := by
          rw [← card_image_of_injOn hinj]; exact card_le_card hmap
        exact hpast_le_map.trans h1
      let avail (i : Fin 6) : Finset (Fin 13) := (NQF (eQ i).1 \ S ct) \ pastF i
      have havail_ge : ∀ i ∈ Act, Act.card ≤ (avail i).card := fun i hi => by
        have hload := hload_le6 ct
        have hAct_eq : Act.card + w ct = load ct := rfl
        have hN := hNQF_card (eQ i).1 (eQ i).2
        have hp := hpast_le i hi
        have hF_sdiff : (F \ S ct).card = 7 - w ct := by
          have hsd := card_sdiff_add_card_inter F (S ct)
          rw [inter_comm, hF7] at hsd; dsimp only [w]; omega
        -- avail i = (F \ S ct) \ ((F \ NQF u) ∪ pastF i)!
        have hsub_av : (F \ S ct) \ ((F \ NQF (eQ i).1) ∪ pastF i) ⊆ avail i := fun f hf => by
          have hfFS := (mem_sdiff.mp hf).1; have hfnot := (mem_sdiff.mp hf).2
          have hfF := (mem_sdiff.mp hfFS).1; have hfnS := (mem_sdiff.mp hfFS).2
          have hfN : f ∈ NQF (eQ i).1 := by
            by_contra h; exact hfnot (mem_union_left _ (mem_sdiff.mpr ⟨hfF, h⟩))
          have hfP : f ∉ pastF i := fun h => hfnot (mem_union_right _ h)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hfN, hfnS⟩, hfP⟩
        have hFN_card : (F \ NQF (eQ i).1).card = dExtF (eQ i).1 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hF7, hN]
          have hle7 : dExtF (eQ i).1 ≤ 7 := by have := hdQF_eq (eQ i).1 (eQ i).2; omega
          omega
        have hneed_pos : 1 ≤ need6 i := by
          rw [← hsched_c i]; exact card_pos.mpr ⟨ct, (mem_filter.mp hi).2⟩
        have hsum_le1 : dExtF (eQ i).1 + (need6 i - 1) ≤ 1 := by
          dsimp only [need6, needQ] at hneed_pos ⊢
          split_ifs at hneed_pos ⊢ <;> omega
        have hle_rem : (F \ S ct).card - ((F \ NQF (eQ i).1) ∪ pastF i).card ≤ ((F \ S ct) \ ((F \ NQF (eQ i).1) ∪ pastF i)).card := by
          have := card_sdiff_add_card_inter (F \ S ct) ((F \ NQF (eQ i).1) ∪ pastF i)
          have := card_le_card (inter_subset_right (s₁ := F \ S ct) (s₂ := (F \ NQF (eQ i).1) ∪ pastF i))
          omega
        have hun_le := card_union_le (F \ NQF (eQ i).1) (pastF i)
        have hle_av := card_le_card hsub_av
        omega
      obtain ⟨f_match, hfm_av, hfm_inj⟩ := greedy_inj_of_card_ge Act avail havail_ge
      let Mnew : Finset Block13 := Act.image fun i => ({(eQ i).1, f_match i} : Block13)
      have hMnew_sub : Mnew ⊆ EQF := image_subset_iff.mpr fun i hi =>
        (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i hi)).1).1).2
      have hMnew_match : ∀ e₁ ∈ Mnew, ∀ e₂ ∈ Mnew, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
        obtain ⟨i1, hi1, rfl⟩ := mem_image.mp h1
        obtain ⟨i2, hi2, rfl⟩ := mem_image.mp h2
        have hi12 : i1 ≠ i2 := fun h => hne (by rw [h])
        have hq12 : (eQ i1).1 ≠ (eQ i2).1 := fun h => hi12 (eQ.injective (Subtype.ext h))
        have hf12 : f_match i1 ≠ f_match i2 := fun h => hi12 (hfm_inj (mem_coe.mpr hi1) (mem_coe.mpr hi2) h)
        have hf1F : f_match i1 ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i1 hi1)).1).1).1
        have hf2F : f_match i2 ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i2 hi2)).1).1).1
        exact disjoint_left.mpr fun x hx1 hx2 => by
          have h1' : x = (eQ i1).1 ∨ x = f_match i1 := by simpa using hx1
          have h2' : x = (eQ i2).1 ∨ x = f_match i2 := by simpa using hx2
          rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
          · exact hq12 (h1'.symm.trans h2')
          · exact (mem_sdiff.mp (eQ i1).2).2 ((h1'.symm.trans h2') ▸ hf2F)
          · exact (mem_sdiff.mp (eQ i2).2).2 ((h2'.symm.trans h1') ▸ hf1F)
          · exact hf12 (h1'.symm.trans h2')
      have hMnew_disjS : ∀ e ∈ Mnew, Disjoint e (S ct) := fun e he => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp he
        have hfnS : f_match i ∉ S ct := (mem_sdiff.mp (mem_sdiff.mp (hfm_av i hi)).1).2
        have hqnS : (eQ i).1 ∉ S ct := fun hS =>
          disjoint_left.mp (hsched_d i) (mem_filter.mp hi).2 (mem_filter.mpr ⟨mem_univ ct, Or.inl hS⟩)
        exact disjoint_left.mpr fun x hx hxS => by
          rcases (by simpa using hx : x = (eQ i).1 ∨ x = f_match i) with rfl | rfl
          · exact hqnS hxS
          · exact hfnS hxS
      have hMnew_disjE : ∀ e ∈ Mnew, ∀ e' ∈ EQQ, col e' = ct → Disjoint e e' := fun e he e' he' hce' => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp he
        have hfF : f_match i ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i hi)).1).1).1
        have he'Q : e' ⊆ Q := (mem_filter.mp he').2.2
        exact disjoint_left.mpr fun x hx hxe' => by
          rcases (by simpa using hx : x = (eQ i).1 ∨ x = f_match i) with rfl | rfl
          · exact disjoint_left.mp (hsched_d i) (mem_filter.mp hi).2
              (mem_filter.mpr ⟨mem_univ ct, Or.inr ⟨e', he', hxe', hce'⟩⟩)
          · exact (mem_sdiff.mp (he'Q hxe')).2 hfF
      have hMnew_disj_prev : Disjoint Mnew usedPrev := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        have hfF : f_match i ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i hi)).1).1).1
        exact (mem_sdiff.mp (hfm_av i hi)).2 (mem_filter.mpr ⟨hfF, h2⟩)
      let M' : Fin (t + 1) → Finset Block13 := fun j => if h : j.1 < t then M ⟨j.1, h⟩ else Mnew
      have hM'bi : Finset.univ.biUnion M' = usedPrev ∪ Mnew := by
        ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedPrev]
        constructor
        · rintro ⟨j, hj⟩; dsimp only [M'] at hj; split_ifs at hj with h
          · exact Or.inl ⟨⟨j.1, h⟩, hj⟩
          · exact Or.inr hj
        · rintro (⟨j, hj⟩ | hj)
          · exact ⟨⟨j.1, by omega⟩, by simp [M', j.2, hj]⟩
          · exact ⟨⟨t, by omega⟩, by simp [M', hj]⟩
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M']; split_ifs with h
        · exact hMsub ⟨j.1, h⟩
        · exact hMnew_sub
      · intro j; dsimp only [M']; split_ifs with h
        · exact hMmatch ⟨j.1, h⟩
        · exact hMnew_match
      · intro j e he; dsimp only [M'] at he; split_ifs at he with h
        · exact hMdisjS ⟨j.1, h⟩ e he
        · have hj_eq : (⟨j.1, by omega⟩ : Fin 7) = ct := Fin.ext (by have := j.2; change j.1 = t; omega)
          rw [hj_eq]; exact hMnew_disjS e he
      · intro j e he e' he' hce'; dsimp only [M'] at he; split_ifs at he with h
        · exact hMdisjE ⟨j.1, h⟩ e he e' he' hce'
        · have hj_eq : (⟨j.1, by omega⟩ : Fin 7) = ct := Fin.ext (by have := j.2; change j.1 = t; omega)
          rw [hj_eq] at hce'; exact hMnew_disjE e he e' he' hce'
      · intro j1 j2 hj12; dsimp only [M']; split_ifs with h1 h2 h2
        · exact hMpdisj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun h => hj12 (Fin.ext (Fin.mk.inj h)))
        · exact disjoint_left.mpr fun e he1 he2 => disjoint_right.mp hMnew_disj_prev (mem_biUnion.mpr ⟨⟨j1.1, h1⟩, mem_univ _, he1⟩) he2
        · exact disjoint_left.mpr fun e he1 he2 => disjoint_right.mp hMnew_disj_prev (mem_biUnion.mpr ⟨⟨j2.1, h2⟩, mem_univ _, he2⟩) he1
        · exact absurd (Fin.ext (by have := j1.2; have := j2.2; omega)) hj12
      · intro i
        rw [hM'bi, inter_union_distrib_left]
        have hdj_i : Disjoint ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ usedPrev)
            ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ Mnew) :=
          hMnew_disj_prev.symm.mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hdj_i, hMcnt i]
        have hnew_cnt : ((EQF.filter fun e => (eQ i).1 ∈ e) ∩ Mnew).card = if ct ∈ sched i then 1 else 0 := by
          by_cases hctm : ct ∈ sched i
          · rw [if_pos hctm]
            have hiAct : i ∈ Act := mem_filter.mpr ⟨mem_univ i, hctm⟩
            have heq : (EQF.filter fun e => (eQ i).1 ∈ e) ∩ Mnew = {{(eQ i).1, f_match i}} := by
              refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hMnew_sub (mem_image_of_mem _ hiAct),
                mem_insert_self _ _⟩, mem_image_of_mem _ hiAct⟩, fun e he => ?_⟩
              obtain ⟨heF, heM⟩ := mem_inter.mp he
              obtain ⟨i', hi', rfl⟩ := mem_image.mp heM
              have hu_in := (mem_filter.mp heF).2
              rcases (by simpa using hu_in : (eQ i).1 = (eQ i').1 ∨ (eQ i).1 = f_match i') with h | h
              · have : i = i' := eQ.injective (Subtype.ext h)
                rw [this]
              · exfalso
                have hf'F : f_match i' ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i' hi')).1).1).1
                exact (mem_sdiff.mp (eQ i).2).2 (h ▸ hf'F)
            rw [heq, card_singleton]
          · rw [if_neg hctm, card_eq_zero, eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨heF, heM⟩ := mem_inter.mp he
            obtain ⟨i', hi', rfl⟩ := mem_image.mp heM
            have hu_in := (mem_filter.mp heF).2
            rcases (by simpa using hu_in : (eQ i).1 = (eQ i').1 ∨ (eQ i).1 = f_match i') with h | h
            · have : i = i' := eQ.injective (Subtype.ext h)
              exact hctm (this ▸ (mem_filter.mp hi').2)
            · have hf'F : f_match i' ∈ F := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hfm_av i' hi')).1).1).1
              exact (mem_sdiff.mp (eQ i).2).2 (h ▸ hf'F)
        rw [hnew_cnt]
        have hlt_eq : sched i ∩ (Finset.univ.filter fun c : Fin 7 => c.1 < t + 1) =
            (sched i ∩ (Finset.univ.filter fun c : Fin 7 => c.1 < t)) ∪ (if ct ∈ sched i then {ct} else ∅) := by
          ext c; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_union]
          by_cases hctm : ct ∈ sched i
          · rw [if_pos hctm, mem_singleton]
            constructor
            · rintro ⟨hcS, hclt⟩
              by_cases hlt : c.1 < t
              · exact Or.inl ⟨hcS, hlt⟩
              · exact Or.inr (Fin.ext (by change c.1 = t; omega))
            · rintro (⟨hcS, hlt⟩ | rfl)
              · exact ⟨hcS, by omega⟩
              · exact ⟨hctm, by simp [ct]⟩
          · rw [if_neg hctm]; simp only [notMem_empty, or_false]
            constructor
            · rintro ⟨hcS, hclt⟩
              have hne : c.1 ≠ t := fun h => hctm ((Fin.ext h : c = ct) ▸ hcS)
              exact ⟨hcS, by omega⟩
            · rintro ⟨hcS, hlt⟩; exact ⟨hcS, by omega⟩
        rw [hlt_eq]
        by_cases hctm : ct ∈ sched i
        · rw [if_pos hctm, if_pos hctm]
          have hdj_c : Disjoint (sched i ∩ (Finset.univ.filter fun c : Fin 7 => c.1 < t)) {ct} :=
            disjoint_singleton_right.mpr fun h => by have := (mem_filter.mp (mem_inter.mp h).2).2; simp [ct] at this
          rw [card_union_of_disjoint hdj_c, card_singleton]
        · rw [if_neg hctm, if_neg hctm, union_empty, add_zero]
  obtain ⟨MQF, hMQF_sub, hMQF_match, hMQF_disjS, hMQF_disjE, _, hMQF_cnt⟩ := hbuild 7 le_rfl
  -- Step 6: Combine EQQ + MQF into N : Fin 7 → Finset Block13 and close hMcore via star_acyclic on F ∪ {s}!
  let N : Fin 7 → Finset Block13 := fun c => (EQQ.filter fun e => col e = c) ∪ MQF c
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  apply hnoMAF
  refine ⟨7, c3, N, hc3_prop, ?_, ?_, ?_, ?_⟩
  · -- Matching in each color c
    intro c e₁ h1 e₂ h2 hne
    rcases mem_union.mp h1 with h1Q | h1F <;> rcases mem_union.mp h2 with h2Q | h2F
    · by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact hcol_prop e₁ (mem_filter.mp h1Q).1 e₂ (mem_filter.mp h2Q).1 hne ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        ((mem_filter.mp h1Q).2.trans (mem_filter.mp h2Q).2.symm)
    · exact (hMQF_disjE c e₂ h2F e₁ (mem_filter.mp h1Q).1 (mem_filter.mp h1Q).2).symm
    · exact hMQF_disjE c e₁ h1F e₂ (mem_filter.mp h2Q).1 (mem_filter.mp h2Q).2
    · exact hMQF_match c e₁ h1F e₂ h2F hne
  · -- Disjoint from L3 blocks of the same color
    intro A e he
    have hAS : A.1 ⊆ S (c3 A) := fun x hx =>
      mem_biUnion.mpr ⟨A.1, mem_filter.mpr ⟨A.2, A.2, rfl⟩, hx⟩
    rcases mem_union.mp he with hQ | hF
    · exact (hcol_disj e (mem_filter.mp hQ).1).symm.mono_left ((mem_filter.mp hQ).2.symm ▸ hAS)
    · exact (hMQF_disjS (c3 A) e hF).symm.mono_left hAS
  · -- For every v : Fin 13, 7 + rem(v) ≤ 13 (i.e. rem(v) ≤ 6)
    intro v
    have hM_le : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    by_cases hvF : v ∈ F
    · -- v ∈ F: d2(v) ≤ 6 directly (every pair in F is covered by C)!
      have hd2_le6 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := by
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ Q.image fun u => ({v, u} : Block13) := fun e he => by
          obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp he2
          have hnotF := hno_in_F e heL he2
          rcases (by simpa [heab] using hve : v = a ∨ v = b) with rfl | rfl
          · have hbQ : b ∈ Q := mem_sdiff.mpr ⟨mem_univ b, fun hbF => hnotF (fun z hz => by
              rcases (by simpa [heab] using hz : z = v ∨ z = b) with rfl | rfl <;> assumption)⟩
            exact mem_image.mpr ⟨b, hbQ, heab.symm⟩
          · have haQ : a ∈ Q := mem_sdiff.mpr ⟨mem_univ a, fun haF => hnotF (fun z hz => by
              rcases (by simpa [heab] using hz : z = a ∨ z = v) with rfl | rfl <;> assumption)⟩
            exact mem_image.mpr ⟨a, haQ, (heab.trans (pair_comm a v)).symm⟩
        exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hQ6))
      have hsd := card_le_card (sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
      omega
    · -- v ∈ Q: ALL EQQ edges at v are in univ.biUnion N, and needQ v edges of EQF at v are in univ.biUnion N!
      have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvF⟩
      let iv : Fin 6 := eQ.symm ⟨v, hvQ⟩
      have hiv : (eQ iv).1 = v := by simp [iv]
      have hsub_rem : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF := fun e he => by
        obtain ⟨he2v, hnotN⟩ := mem_sdiff.mp he
        obtain ⟨heL, he2, hve⟩ := mem_filter.mp he2v
        have hnotQ : ¬ e ⊆ Q := fun hsq => hnotN (mem_biUnion.mpr ⟨col e, mem_univ _,
          mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hsq⟩, rfl⟩)⟩)
        have hnotF : ¬ e ⊆ F := fun hsf => hvF (hsf hve)
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hnotQ, hnotF⟩, hve⟩, fun hMQ => ?_⟩
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp hMQ
        exact hnotN (mem_biUnion.mpr ⟨c, mem_univ _, mem_union_right _ hc⟩)
      have hrem_card : ((EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF).card = 7 - dExtF v - needQ v := by
        have hsd := card_sdiff_add_card_inter (EQF.filter fun e => v ∈ e) (Finset.univ.biUnion MQF)
        have h1 := hdQF_eq v hvQ
        have h2 := hMQF_cnt iv
        rw [hiv] at h2
        have hfilt : (Finset.univ.filter fun c : Fin 7 => c.1 < 7) = Finset.univ := by
          ext c; simp
        rw [hfilt, inter_univ, hsched_c iv] at h2
        dsimp only [need6] at h2; rw [hiv] at h2
        omega
      have hle_rem := card_le_card hsub_rem
      rw [hrem_card] at hle_rem
      have hle6 : 7 - dExtF v - needQ v ≤ 6 := by
        dsimp only [needQ]; split_ifs <;> omega
      omega
  · -- Acyclicity: tight vertices (7 + rem = 13) are ⊆ F ∪ {s}, and every 2-edge inside F ∪ {s} hits s!
    have hT_sub : (Finset.univ.filter fun v : Fin 13 =>
        7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) ⊆ insert s F := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      by_cases hvF : v ∈ F
      · exact mem_insert_of_mem hvF
      · by_cases hvs : v = s
        · exact hvs ▸ mem_insert_self s F
        · exfalso
          have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvF⟩
          let iv : Fin 6 := eQ.symm ⟨v, hvQ⟩
          have hiv : (eQ iv).1 = v := by simp [iv]
          have hM_le : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card :=
            card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
          have hsub_rem : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
              (EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF := fun e he => by
            obtain ⟨he2v, hnotN⟩ := mem_sdiff.mp he
            obtain ⟨heL, he2, hve⟩ := mem_filter.mp he2v
            have hnotQ : ¬ e ⊆ Q := fun hsq => hnotN (mem_biUnion.mpr ⟨col e, mem_univ _,
              mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hsq⟩, rfl⟩)⟩)
            have hnotF : ¬ e ⊆ F := fun hsf => hvF (hsf hve)
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hnotQ, hnotF⟩, hve⟩, fun hMQ => ?_⟩
            obtain ⟨c, _, hc⟩ := mem_biUnion.mp hMQ
            exact hnotN (mem_biUnion.mpr ⟨c, mem_univ _, mem_union_right _ hc⟩)
          have hrem_card : ((EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF).card = 7 - dExtF v - needQ v := by
            have hsd := card_sdiff_add_card_inter (EQF.filter fun e => v ∈ e) (Finset.univ.biUnion MQF)
            have h1 := hdQF_eq v hvQ
            have h2 := hMQF_cnt iv
            rw [hiv] at h2
            have hfilt : (Finset.univ.filter fun c : Fin 7 => c.1 < 7) = Finset.univ := by
              ext c; simp
            rw [hfilt, inter_univ, hsched_c iv] at h2
            dsimp only [need6] at h2; rw [hiv] at h2
            omega
          have hle_rem := card_le_card hsub_rem
          rw [hrem_card] at hle_rem
          have hle5 : 7 - dExtF v - needQ v ≤ 5 := by
            dsimp only [needQ]; rw [if_neg hvs]; omega
          omega
    intro B hBT hBne
    exact star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (insert s F) s
      (fun e he hesub => by
        by_contra hns
        have heM := (mem_filter.mp (mem_sdiff.mp he).1).1
        have he2 := (mem_filter.mp (mem_sdiff.mp he).1).2
        exact hno_in_F e (hML heM) he2 fun x hx =>
          (mem_insert.mp (hesub hx)).resolve_left (fun h => hns (h ▸ hx)))
      B (hBT.trans hT_sub) hBne

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hb4 hL3_le13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 F hF7 hBF3 hDF1 hb1nC hb2nC eC c3 hc3_prop hc3_C hExt_le1
  exact close_fano_stage2_k7 L hsize hlin hcov hb4 hL3_le13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1nC hb2nC eC c3 hc3_prop hc3_C hExt_le1

end
