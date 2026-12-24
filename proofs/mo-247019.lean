import OMAStatements.S_mo_247019

/-!
An output-size example for teller's MathOverflow question 247019.
For each vector of n choices in {0,...,m} we split m between x and u.
The resulting monomial has a better partner with y = 1, but every proper
divisor has a singleton fiber. Consequently no tie-breaking strategy can
avoid any of these leading monomials. Conversely, every possible strict
improvement requires at least m units of x+u at each coordinate.
-/

-- Credit: @fallen-blossom

open OMA.S_mo_247019

private def start {n m : ℕ} (s : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun i => s i, fun _ => 0, fun i => m - s i, fun _ => 0, 0⟩

private theorem better {n m : ℕ} (s : Fin n → Fin (m + 1)) :
    ∃ h, SameFiber m (start s) h ∧ (start s).y < h.y := by
  refine ⟨⟨fun _ => 0, fun i => s i, fun _ => 0, fun i => m - s i, 1⟩, ?_, Nat.zero_lt_one⟩
  intro i
  have hs := (s i).isLt
  simp only [start, Nat.mul_zero, Nat.mul_one]
  omega

private theorem pointEq {n : ℕ} {p q : Point n} (hy : p.y = q.y)
    (he : ∀ i, p.x i = q.x i ∧ p.z i = q.z i ∧ p.u i = q.u i ∧ p.v i = q.v i) :
    p = q := by
  have hx : p.x = q.x := funext fun i => (he i).1
  have hz : p.z = q.z := funext fun i => (he i).2.1
  have hu : p.u = q.u := funext fun i => (he i).2.2.1
  have hv : p.v = q.v := funext fun i => (he i).2.2.2
  cases p
  cases q
  simp_all

private theorem forced {n m : ℕ} (s : Fin n → Fin (m + 1))
    (g h : Point n) (hd : Divides g (start s)) (hf : SameFiber m g h)
    (hne : g ≠ h) : g = start s := by
  have gy : g.y = 0 := Nat.eq_zero_of_le_zero hd.1
  have hy : 1 ≤ h.y := by
    by_contra h'
    have hy0 : h.y = 0 := by omega
    apply hne
    apply pointEq (gy.trans hy0.symm)
    intro i
    have hdi := hd.2 i
    have hfi := hf i
    simp only [gy, hy0, Nat.mul_zero] at hfi
    simp only [start] at hdi
    omega
  have hmul : m ≤ m * h.y := by simpa using Nat.mul_le_mul_left m hy
  apply pointEq gy
  intro i
  have hdi := hd.2 i
  have hfi := hf i
  have hs := (s i).isLt
  simp only [gy, Nat.mul_zero] at hfi
  simp only [start] at hdi ⊢
  omega

theorem OMA.solution : type_of% @OMA.S_mo_247019.main := by
  classical
  intro n m hn hm
  let T : Finset (Point n) := (Finset.univ : Finset (Fin n → Fin (m + 1))).image start
  have hcard : T.card = (m + 1)^n := by
    have hinj : Function.Injective (start (n := n) (m := m)) := by
      intro s t h
      funext i
      exact Fin.ext (congrArg (fun p : Point n => p.x i) h)
    unfold T
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have improve : ∀ g ∈ T, ∃ h, SameFiber m g h ∧ g.y < h.y := by
    intro g hg
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
    exact better s
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hf, hlt⟩ := better s
    obtain ⟨g, hg, hd⟩ := hG.2 _ _ hf hlt
    obtain ⟨h, hgh, hne⟩ := hG.1 _ hg
    rwa [← forced s g h hd hgh hne]
  · refine ⟨T, ⟨?_, ?_⟩, hcard, improve⟩
    · intro g hg
      obtain ⟨h, hf, hlt⟩ := improve g hg
      exact ⟨h, hf, fun e => hlt.ne (congrArg Point.y e)⟩
    intro p q hf hlt
    let s : Fin n → Fin (m + 1) :=
      fun i => ⟨min (p.x i) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨start s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, Nat.zero_le _, ?_⟩
    intro i
    have hmul := Nat.mul_le_mul_left m (show p.y + 1 ≤ q.y from hlt)
    rw [Nat.mul_succ] at hmul
    have hfi := (hf i).2.2
    simp only [start, s]
    omega
  · intro b c d
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ d
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hmin (i) : d j ≤ d i := hj i (Finset.mem_univ _)
    refine ⟨j, hmin, ?_⟩
    let k := d j / m
    have cut (p) (hp : Feasible m b c d p) : p.y ≤ k := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      rw [Nat.mul_comm]
      have h := (hp j).2.2
      omega
    have solve (hr : ∀ i, d i ≤ b i + c i + m * k) :
        Feasible m b c d (fill m b c d k) := by
      intro i
      have hlow : m * k ≤ d i := (Nat.mul_div_le (d j) m).trans (hmin i)
      have hhigh := hr i
      simp only [fill]
      omega
    refine ⟨cut, ⟨?_, fun hr => ⟨_, solve hr⟩⟩, fun hr => ⟨solve hr, rfl⟩⟩
    rintro ⟨p, hp⟩ i
    have hmul := Nat.mul_le_mul_left m (cut p hp)
    have hpi := hp i
    change d i ≤ b i + c i + m * k
    omega

