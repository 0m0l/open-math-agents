import OMAReductions.R_mo_404618_R1

-- Reduction mo-404618.R1.H2.R1 of step mo-404618.R1.H2
-- Credit: @heitorefernandes

namespace OMA.R_mo_404618_R1_H2_R1

open Function OMA.S_mo_404618

/-! Both hypotheses say the same thing for the two kinds of separation: an oscillating pair passes
through the half-turned start, a blank board with ant 1 one cell below ant 2's start, ant 2 one cell
below ant 1's start, both facing south. Simulation: this happens at exactly half the period for every
oscillating pair tried (15 separations, periods 28 to 4724). Given it, the period is 4 mod 8: the
half-turn about (p + q - (0,1))/2 commutes with `step`, so the period divides twice that time and not
the time itself, and the checkerboard class of ant 1, which runs through four classes with period 4,
fixes that time mod 4. -/

/-- Horizontal separation. -/
def H1 : Prop :=
  ∀ p q : Cell, Odd (p.1 - q.1).natAbs → p.2 = q.2 → (∃ T : ℕ, 0 < T ∧ Returns p q T) →
    ∃ m : ℕ, step^[m] (initial p q) =
      ⟨∅, ⟨(q.1, q.2 - 1), (0, -1)⟩, ⟨(p.1, p.2 - 1), (0, -1)⟩⟩

/-- Separation with a nonzero even vertical part. -/
def H2 : Prop :=
  ∀ p q : Cell, Odd (p.1 - q.1).natAbs → Even (p.2 - q.2).natAbs → p.2 ≠ q.2 →
    (∃ T : ℕ, 0 < T ∧ Returns p q T) →
    ∃ m : ℕ, step^[m] (initial p q) =
      ⟨∅, ⟨(q.1, q.2 - 1), (0, -1)⟩, ⟨(p.1, p.2 - 1), (0, -1)⟩⟩

lemma toggle_image (f : Cell → Cell) (hf : Injective f) (b : Finset Cell) (p : Cell) :
    (toggle b p).image f = toggle (b.image f) (f p) := by
  unfold toggle
  by_cases h : p ∈ b
  · rw [if_pos h, if_pos (Finset.mem_image_of_mem f h), Finset.image_erase hf]
  · rw [if_neg h, if_neg (fun h' => h (hf.mem_finset_image.1 h')), Finset.image_insert]

lemma moveAnt_rot (k : Cell) (b : Finset Cell) (a : Ant) :
    moveAnt (b.image (fun x => k - x)) ⟨k - a.position, -a.direction⟩ =
      ⟨k - (moveAnt b a).position, -(moveAnt b a).direction⟩ := by
  have hm : (k - a.position) ∈ b.image (fun x => k - x) ↔ a.position ∈ b :=
    (sub_right_injective : Injective fun x : Cell => k - x).mem_finset_image
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  obtain ⟨k1, k2⟩ := k
  simp only [Prod.mk_sub_mk, Prod.neg_mk] at hm ⊢
  by_cases h : (x, y) ∈ b
  · simp only [moveAnt, h, hm, if_true, Ant.mk.injEq, Prod.mk.injEq]
    simp [Prod.ext_iff]; omega
  · simp only [moveAnt, h, hm, if_false, Ant.mk.injEq, Prod.mk.injEq]
    simp [Prod.ext_iff]; omega

lemma step_rot (k : Cell) (s : Configuration) :
    step ⟨s.black.image (fun x => k - x), ⟨k - s.first.position, -s.first.direction⟩,
        ⟨k - s.second.position, -s.second.direction⟩⟩ =
      ⟨(step s).black.image (fun x => k - x), ⟨k - (step s).first.position, -(step s).first.direction⟩,
        ⟨k - (step s).second.position, -(step s).second.direction⟩⟩ := by
  simp only [step, toggle_image _ sub_right_injective, moveAnt_rot]

lemma ant_parity (o : Cell) (f : ℕ → Ant) (b : ℕ → Finset Cell) (h0 : f 0 = ⟨o, (0, 1)⟩)
    (hs : ∀ t, f (t + 1) = moveAnt (b t) (f t)) (t : ℕ) :
    (t % 2 = 0 → (f t).direction.1 = 0 ∧ ((f t).direction.2 = 1 ∨ (f t).direction.2 = -1)) ∧
    (t % 2 = 1 → (f t).direction.2 = 0 ∧ ((f t).direction.1 = 1 ∨ (f t).direction.1 = -1)) ∧
    ((f t).position.1 - o.1) % 2 = (((t + 1) / 2 : ℕ) : ℤ) % 2 ∧
    ((f t).position.2 - o.2) % 2 = ((t / 2 : ℕ) : ℤ) % 2 := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hs]
    generalize f t = a at ih ⊢
    obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
    by_cases hb : (x, y) ∈ b t
    · simp only [moveAnt, hb, if_true] at ih ⊢; omega
    · simp only [moveAnt, hb, if_false] at ih ⊢; omega

theorem main : H1 → H2 → OMA.R_mo_404618_R1.H2 := by
  intro h1 h2 p q hodd heven _ T hT
  obtain ⟨⟨hTpos, hTret⟩, hTmin⟩ := hT
  have hx : (q.1 - p.1) % 2 = 1 := by
    have := Int.natAbs_odd.1 hodd; rw [Int.odd_iff] at this; omega
  have hy : (q.2 - p.2) % 2 = 0 := by
    have := Int.natAbs_even.1 heven; rw [Int.even_iff] at this; omega
  set S0 := initial p q with hS0
  set k : Cell := (p.1 + q.1, p.2 + q.2 - 1) with hk
  let R : Configuration → Configuration := fun s =>
    ⟨s.black.image (fun x => k - x), ⟨k - s.first.position, -s.first.direction⟩,
      ⟨k - s.second.position, -s.second.direction⟩⟩
  have hcomm : Function.Commute step R := fun s => step_rot k s
  have hRR : ∀ s, R (R s) = s := by
    intro s
    have hf : ((fun x : Cell => k - x) ∘ (fun x => k - x)) = id := by funext x; simp
    obtain ⟨b, ⟨P1, d1⟩, ⟨P2, d2⟩⟩ := s
    simp [R, Finset.image_image, hf]
  have hRS0 : R S0 = ⟨∅, ⟨(q.1, q.2 - 1), (0, -1)⟩, ⟨(p.1, p.2 - 1), (0, -1)⟩⟩ := by
    simp [R, hS0, initial, hk, Prod.ext_iff]; omega
  have hret : ∃ T, 0 < T ∧ Returns p q T := ⟨T, hTpos, hTret⟩
  obtain ⟨m, hm⟩ : ∃ m, step^[m] S0 = R S0 := by
    rw [hRS0]
    by_cases hpq : p.2 = q.2
    · exact h1 p q hodd hpq hret
    · exact h2 p q hodd heven hpq hret
  have par := fun t => ant_parity p (fun t => (step^[t] S0).first) (fun t => (step^[t] S0).black)
    rfl (fun t => by rw [Function.iterate_succ_apply']; rfl) t
  have hretOf : ∀ t, step^[t] S0 = S0 → Returns p q t := by
    intro t ht
    unfold Returns
    simp only []
    rw [ht]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hT0 : step^[T] S0 = S0 := by
    obtain ⟨hb, hfs | hsw⟩ := hTret
    · generalize hX : step^[T] S0 = X at hb hfs ⊢
      obtain ⟨b', f', s'⟩ := X
      simp only at hb hfs
      rw [hb, hfs.1, hfs.2]
    · exfalso
      have h := par T
      rw [hsw.1] at h
      simp [hS0, initial] at h
      omega
  have hper : Function.IsPeriodicPt step T S0 := hT0
  have hr : step^[m % T] S0 = R S0 := by rw [← hm]; exact hper.iterate_mod_apply m
  set r := m % T with hrdef
  have hrT : r < T := Nat.mod_lt _ hTpos
  have h2r : step^[r + r] S0 = S0 := by
    rw [Function.iterate_add_apply, hr, (hcomm.iterate_left r) S0, hr, hRR]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, Function.iterate_zero, id, hRS0] at hr
    have := congrArg (fun s => s.first.position.1) hr
    simp [hS0, initial] at this
    omega
  have hle : T ≤ r + r := hTmin ⟨by omega, hretOf _ h2r⟩
  have hs : step^[r + r - T] S0 = S0 := by
    have e : r + r = (r + r - T) + T := by omega
    calc step^[r + r - T] S0 = step^[r + r - T] (step^[T] S0) := by rw [hT0]
      _ = step^[r + r - T + T] S0 := by rw [Function.iterate_add_apply]
      _ = step^[r + r] S0 := by rw [← e]
      _ = S0 := h2r
  have hTr : T = r + r := by
    by_contra hne
    have := hTmin ⟨by omega, hretOf _ hs⟩
    omega
  have h := par r
  rw [hr, hRS0] at h
  simp at h
  omega

end OMA.R_mo_404618_R1_H2_R1
