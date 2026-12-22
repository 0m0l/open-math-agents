import OMAStatements.S_mo_64349
import Mathlib


namespace OMA.W202b
open OMA.S_mo_64349

theorem mass_nil {X : Type} [DecidableEq X] (x : X) : mass ([] : Particles X) x = 0 := by
  simp [mass]

theorem mass_cons {X : Type} [DecidableEq X] (a : X × ℝ) (L : Particles X) (x : X) :
    mass (a :: L) x = (if a.1 = x then a.2 else 0) + mass L x := by
  simp [mass]

theorem mass_append {X : Type} [DecidableEq X] (L M : Particles X) (x : X) :
    mass (L ++ M) x = mass L x + mass M x := by
  simp [mass, List.sum_append]

theorem mass_inner {X : Type} [DecidableEq X] (p : X × ℝ) (Q : Particles X) (x : X) :
    mass ((Q.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) x
      = (if p.1 = x then p.2 else 0) * mass Q x := by
  induction Q with
  | nil => simp [mass]
  | cons q Q ih =>
    by_cases hq : q.1 = p.1
    · rw [List.filter_cons_of_pos (by simpa using hq), List.map_cons, mass_cons, ih, mass_cons]
      simp only [hq]
      split_ifs <;> ring
    · rw [List.filter_cons_of_neg (by simpa using hq), ih, mass_cons]
      by_cases h1 : p.1 = x
      · have h2 : ¬ q.1 = x := fun h => hq (h.trans h1.symm)
        simp [h1, h2]
      · simp [h1]

theorem mass_match {X : Type} [DecidableEq X] (P Q : Particles X) (x : X) :
    mass (matchParticles P Q) x = mass P x * mass Q x := by
  induction P with
  | nil => simp [matchParticles, mass]
  | cons p P ih =>
    have : matchParticles (p :: P) Q =
        ((Q.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) ++
          matchParticles P Q := by
      simp [matchParticles]
    rw [this, mass_append, mass_inner, ih, mass_cons]
    ring

theorem le_mass {X : Type} [DecidableEq X] (L : Particles X) (hL : ∀ p ∈ L, 0 ≤ p.2)
    (p : X × ℝ) (hp : p ∈ L) : p.2 ≤ mass L p.1 := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rw [mass_cons]
    have hmL : 0 ≤ mass L p.1 := by
      unfold mass
      apply List.sum_nonneg
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      split_ifs
      · exact hL b (List.mem_cons_of_mem _ hb)
      · exact le_refl 0
    rcases List.mem_cons.mp hp with h | h
    · subst h; simp; linarith
    · have := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h
      have ha := hL a (List.mem_cons_self)
      split_ifs <;> linarith

theorem mass_le_total {X : Type} [DecidableEq X] (L : Particles X) (hL : ∀ p ∈ L, 0 ≤ p.2)
    (x : X) : mass L x ≤ total L := by
  induction L with
  | nil => simp [mass, total]
  | cons a L ih =>
    rw [mass_cons]
    have h1 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have ha := hL a (List.mem_cons_self)
    have : total (a :: L) = a.2 + total L := by simp [total]
    rw [this]
    split_ifs <;> linarith

theorem exists_pos {X : Type} (L : Particles X) (h : 0 < total L) : ∃ r ∈ L, 0 < r.2 := by
  induction L with
  | nil => simp [total] at h
  | cons a L ih =>
    have e1 : total (a :: L) = a.2 + total L := by simp [total]
    by_cases ha : 0 < a.2
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have : 0 < total L := by rw [e1] at h; linarith
      obtain ⟨r, hr, hr2⟩ := ih this
      exact ⟨r, List.mem_cons_of_mem _ hr, hr2⟩

theorem total_div {X : Type} (L : Particles X) (c : ℝ) :
    total (L.map fun p => (p.1, p.2 / c)) = total L / c := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    have e1 : total (a :: L) = a.2 + total L := by simp [total]
    have e2 : total ((a :: L).map fun p => (p.1, p.2 / c)) =
        a.2 / c + total (L.map fun p => (p.1, p.2 / c)) := by simp [total]
    rw [e1, e2, ih, add_div]

theorem mass_div {X : Type} [DecidableEq X] (L : Particles X) (c : ℝ) (x : X) :
    mass (L.map fun p => (p.1, p.2 / c)) x = mass L x / c := by
  induction L with
  | nil => simp [mass]
  | cons a L ih =>
    rw [List.map_cons, mass_cons, mass_cons, ih, add_div]
    split_ifs <;> simp

end OMA.W202b

open OMA.S_mo_64349 OMA.W202b in
theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro X _ P Q hP hQ
  have hR : ∀ r ∈ matchParticles P Q, 0 ≤ r.2 := by
    intro r hr
    simp only [matchParticles, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
    obtain ⟨p, hp, q, ⟨hq, _⟩, rfl⟩ := hr
    exact mul_nonneg (hP p hp) (hQ q hq)
  refine ⟨mass_match P Q, ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨r, hr, hpos⟩ := exists_pos _ h
    simp only [matchParticles, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
    obtain ⟨p, hp, q, ⟨hq, hqp⟩, rfl⟩ := hr
    have hqp' : q.1 = p.1 := by simpa using hqp
    have h1 := hP p hp
    have h2 := hQ q hq
    have hp2 : 0 < p.2 := by
      rcases h1.lt_or_eq with h1 | h1
      · exact h1
      · simp only at hpos; rw [← h1] at hpos; simp at hpos
    have hq2 : 0 < q.2 := by
      rcases h2.lt_or_eq with h2 | h2
      · exact h2
      · simp only at hpos; rw [← h2] at hpos; simp at hpos
    refine ⟨p.1, lt_of_lt_of_le hp2 (le_mass P hP p hp), ?_⟩
    rw [← hqp']
    exact lt_of_lt_of_le hq2 (le_mass Q hQ q hq)
  · rintro ⟨x, h1, h2⟩
    have := mass_le_total _ hR x
    rw [mass_match] at this
    nlinarith [mul_pos h1 h2]
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · unfold OMA.S_mo_64349.normalize
      rw [total_div, div_self h.ne']
    · unfold OMA.S_mo_64349.normalize
      rw [mass_div, mass_match]
